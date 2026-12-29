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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint32_t lean_string_utf8_get(lean_object*, lean_object*);
lean_object* lean_string_utf8_next(lean_object*, lean_object*);
lean_object* lean_string_utf8_prev(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_String_instInhabitedSlice;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
uint8_t lean_string_is_valid_pos(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
if (!lean_is_scalar(v___x_208_))
{
lean_object* v_val_210_; 
lean_dec(v_stopPos_197_);
lean_dec(v_startPos_196_);
v_val_210_ = lean_ctor_get(v___x_208_, 0);
lean_inc(v_val_210_);
lean_dec_ref_known(v___x_208_, 1);
return v_val_210_;
}
else
{
lean_object* v___x_209_; 
v___x_209_ = lean_nat_sub(v_stopPos_197_, v_startPos_196_);
lean_dec(v_startPos_196_);
lean_dec(v_stopPos_197_);
return v___x_209_;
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
if (!lean_is_scalar(v_a_394_))
{
lean_object* v_currPos_405_; lean_object* v_searcher_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_515_; 
v_currPos_405_ = lean_ctor_get(v_a_394_, 0);
v_searcher_406_ = lean_ctor_get(v_a_394_, 1);
v_isSharedCheck_515_ = !lean_is_exclusive(v_a_394_);
if (v_isSharedCheck_515_ == 0)
{
v___x_408_ = v_a_394_;
v_isShared_409_ = v_isSharedCheck_515_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_searcher_406_);
lean_inc(v_currPos_405_);
lean_dec(v_a_394_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_515_;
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
lean_object* v_needle_457_; lean_object* v_table_458_; lean_object* v_stackPos_459_; lean_object* v_needlePos_460_; lean_object* v___x_462_; uint8_t v_isShared_463_; uint8_t v_isSharedCheck_514_; 
v_needle_457_ = lean_ctor_get(v_searcher_406_, 0);
v_table_458_ = lean_ctor_get(v_searcher_406_, 1);
v_stackPos_459_ = lean_ctor_get(v_searcher_406_, 2);
v_needlePos_460_ = lean_ctor_get(v_searcher_406_, 3);
v_isSharedCheck_514_ = !lean_is_exclusive(v_searcher_406_);
if (v_isSharedCheck_514_ == 0)
{
v___x_462_ = v_searcher_406_;
v_isShared_463_ = v_isSharedCheck_514_;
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
v_isShared_463_ = v_isSharedCheck_514_;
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
uint8_t v___x_472_; 
lean_dec(v___x_468_);
lean_del_object(v___x_462_);
lean_dec(v_needlePos_460_);
lean_dec(v_stackPos_459_);
lean_dec_ref(v_table_458_);
lean_dec_ref(v_needle_457_);
v___x_472_ = lean_nat_dec_lt(v_basePos_467_, v___x_470_);
lean_dec(v___x_470_);
lean_dec(v_basePos_467_);
if (v___x_472_ == 0)
{
lean_del_object(v___x_408_);
goto v___jp_430_;
}
else
{
lean_object* v___x_473_; 
v___x_473_ = lean_box(3);
v_it_411_ = v___x_473_;
goto v___jp_410_;
}
}
else
{
lean_object* v___x_474_; uint8_t v_stackByte_475_; lean_object* v___x_476_; uint8_t v_patByte_477_; uint8_t v___x_478_; 
lean_dec(v___x_470_);
lean_dec(v_basePos_467_);
v___x_474_ = lean_nat_add(v___x_390_, v_stackPos_459_);
v_stackByte_475_ = lean_string_get_byte_fast(v___x_391_, v___x_474_);
v___x_476_ = lean_nat_add(v_startInclusive_465_, v_needlePos_460_);
v_patByte_477_ = lean_string_get_byte_fast(v_str_464_, v___x_476_);
v___x_478_ = lean_uint8_dec_eq(v_stackByte_475_, v_patByte_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; uint8_t v_decide_480_; 
lean_dec(v___x_468_);
v___x_479_ = lean_unsigned_to_nat(0u);
v_decide_480_ = lean_nat_dec_eq(v_needlePos_460_, v___x_479_);
if (v_decide_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v_newNeedlePos_483_; uint8_t v___x_484_; 
v___x_481_ = lean_unsigned_to_nat(1u);
v___x_482_ = lean_nat_sub(v_needlePos_460_, v___x_481_);
lean_dec(v_needlePos_460_);
v_newNeedlePos_483_ = lean_array_fget_borrowed(v_table_458_, v___x_482_);
lean_dec(v___x_482_);
v___x_484_ = lean_nat_dec_eq(v_newNeedlePos_483_, v___x_479_);
if (v___x_484_ == 0)
{
lean_object* v___x_486_; 
lean_inc(v_newNeedlePos_483_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v_newNeedlePos_483_);
v___x_486_ = v___x_462_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_487_; 
v_reuseFailAlloc_487_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_487_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_487_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_487_, 2, v_stackPos_459_);
lean_ctor_set(v_reuseFailAlloc_487_, 3, v_newNeedlePos_483_);
v___x_486_ = v_reuseFailAlloc_487_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
v_it_411_ = v___x_486_;
goto v___jp_410_;
}
}
else
{
lean_object* v_nextStackPos_488_; lean_object* v___x_490_; 
v_nextStackPos_488_ = l_String_Slice_posGE___redArg(v___x_392_, v_stackPos_459_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v___x_479_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_488_);
v___x_490_ = v___x_462_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_491_; 
v_reuseFailAlloc_491_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_491_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_491_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_491_, 2, v_nextStackPos_488_);
lean_ctor_set(v_reuseFailAlloc_491_, 3, v___x_479_);
v___x_490_ = v_reuseFailAlloc_491_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
v_it_411_ = v___x_490_;
goto v___jp_410_;
}
}
}
else
{
lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v_nextStackPos_494_; lean_object* v___x_496_; 
lean_dec(v_needlePos_460_);
v___x_492_ = lean_unsigned_to_nat(1u);
v___x_493_ = lean_nat_add(v_stackPos_459_, v___x_492_);
lean_dec(v_stackPos_459_);
v_nextStackPos_494_ = l_String_Slice_posGE___redArg(v___x_392_, v___x_493_);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v___x_479_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_494_);
v___x_496_ = v___x_462_;
goto v_reusejp_495_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_nextStackPos_494_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v___x_479_);
v___x_496_ = v_reuseFailAlloc_497_;
goto v_reusejp_495_;
}
v_reusejp_495_:
{
v_it_411_ = v___x_496_;
goto v___jp_410_;
}
}
}
else
{
lean_object* v___x_498_; lean_object* v_nextStackPos_499_; lean_object* v_nextNeedlePos_500_; uint8_t v_decide_501_; 
lean_del_object(v___x_408_);
v___x_498_ = lean_unsigned_to_nat(1u);
v_nextStackPos_499_ = lean_nat_add(v_stackPos_459_, v___x_498_);
lean_dec(v_stackPos_459_);
v_nextNeedlePos_500_ = lean_nat_add(v_needlePos_460_, v___x_498_);
lean_dec(v_needlePos_460_);
v_decide_501_ = lean_nat_dec_eq(v_nextNeedlePos_500_, v___x_468_);
lean_dec(v___x_468_);
if (v_decide_501_ == 0)
{
lean_object* v___x_503_; 
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v_nextNeedlePos_500_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_499_);
v___x_503_ = v___x_462_;
goto v_reusejp_502_;
}
else
{
lean_object* v_reuseFailAlloc_506_; 
v_reuseFailAlloc_506_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_506_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_506_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_506_, 2, v_nextStackPos_499_);
lean_ctor_set(v_reuseFailAlloc_506_, 3, v_nextNeedlePos_500_);
v___x_503_ = v_reuseFailAlloc_506_;
goto v_reusejp_502_;
}
v_reusejp_502_:
{
lean_object* v___x_504_; 
v___x_504_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_504_, 0, v_currPos_405_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
v_a_394_ = v___x_504_;
goto _start;
}
}
else
{
lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_512_; 
v___x_507_ = lean_nat_sub(v_nextStackPos_499_, v_nextNeedlePos_500_);
lean_dec(v_nextNeedlePos_500_);
v___x_508_ = l_String_Slice_pos_x21(v___x_392_, v___x_507_);
lean_dec(v___x_507_);
v___x_509_ = l_String_Slice_pos_x21(v___x_392_, v_nextStackPos_499_);
v___x_510_ = lean_unsigned_to_nat(0u);
if (v_isShared_463_ == 0)
{
lean_ctor_set(v___x_462_, 3, v___x_510_);
lean_ctor_set(v___x_462_, 2, v_nextStackPos_499_);
v___x_512_ = v___x_462_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_needle_457_);
lean_ctor_set(v_reuseFailAlloc_513_, 1, v_table_458_);
lean_ctor_set(v_reuseFailAlloc_513_, 2, v_nextStackPos_499_);
lean_ctor_set(v_reuseFailAlloc_513_, 3, v___x_510_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
v_it_417_ = v___x_512_;
v_startPos_418_ = v___x_508_;
v_endPos_419_ = v___x_509_;
goto v___jp_416_;
}
}
}
}
}
}
case 3:
{
lean_del_object(v___x_408_);
goto v___jp_430_;
}
default: LEAN_UNREACHABLE();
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
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg___boxed(lean_object* v___x_516_, lean_object* v___x_517_, lean_object* v___x_518_, lean_object* v___x_519_, lean_object* v_a_520_, lean_object* v_b_521_){
_start:
{
lean_object* v_res_522_; 
v_res_522_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(v___x_516_, v___x_517_, v___x_518_, v___x_519_, v_a_520_, v_b_521_);
lean_dec(v___x_519_);
lean_dec_ref(v___x_518_);
lean_dec(v___x_516_);
return v_res_522_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Substring_Raw_splitOn_spec__2(lean_object* v_a_523_, lean_object* v_a_524_){
_start:
{
if (!lean_is_scalar(v_a_523_))
{
lean_object* v_head_526_; lean_object* v_tail_527_; lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_545_; 
v_head_526_ = lean_ctor_get(v_a_523_, 0);
v_tail_527_ = lean_ctor_get(v_a_523_, 1);
v_isSharedCheck_545_ = !lean_is_exclusive(v_a_523_);
if (v_isSharedCheck_545_ == 0)
{
v___x_529_ = v_a_523_;
v_isShared_530_ = v_isSharedCheck_545_;
goto v_resetjp_528_;
}
else
{
lean_inc(v_tail_527_);
lean_inc(v_head_526_);
lean_dec(v_a_523_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_545_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v_str_531_; lean_object* v_startInclusive_532_; lean_object* v_endExclusive_533_; lean_object* v___x_535_; uint8_t v_isShared_536_; uint8_t v_isSharedCheck_544_; 
v_str_531_ = lean_ctor_get(v_head_526_, 0);
v_startInclusive_532_ = lean_ctor_get(v_head_526_, 1);
v_endExclusive_533_ = lean_ctor_get(v_head_526_, 2);
v_isSharedCheck_544_ = !lean_is_exclusive(v_head_526_);
if (v_isSharedCheck_544_ == 0)
{
v___x_535_ = v_head_526_;
v_isShared_536_ = v_isSharedCheck_544_;
goto v_resetjp_534_;
}
else
{
lean_inc(v_endExclusive_533_);
lean_inc(v_startInclusive_532_);
lean_inc(v_str_531_);
lean_dec(v_head_526_);
v___x_535_ = lean_box(0);
v_isShared_536_ = v_isSharedCheck_544_;
goto v_resetjp_534_;
}
v_resetjp_534_:
{
lean_object* v___x_538_; 
if (v_isShared_536_ == 0)
{
v___x_538_ = v___x_535_;
goto v_reusejp_537_;
}
else
{
lean_object* v_reuseFailAlloc_543_; 
v_reuseFailAlloc_543_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_543_, 0, v_str_531_);
lean_ctor_set(v_reuseFailAlloc_543_, 1, v_startInclusive_532_);
lean_ctor_set(v_reuseFailAlloc_543_, 2, v_endExclusive_533_);
v___x_538_ = v_reuseFailAlloc_543_;
goto v_reusejp_537_;
}
v_reusejp_537_:
{
lean_object* v___x_540_; 
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 1, v_a_524_);
lean_ctor_set(v___x_529_, 0, v___x_538_);
v___x_540_ = v___x_529_;
goto v_reusejp_539_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v___x_538_);
lean_ctor_set(v_reuseFailAlloc_542_, 1, v_a_524_);
v___x_540_ = v_reuseFailAlloc_542_;
goto v_reusejp_539_;
}
v_reusejp_539_:
{
v_a_523_ = v_tail_527_;
v_a_524_ = v___x_540_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_525_; 
v___x_525_ = l_List_reverse___redArg(v_a_524_);
return v___x_525_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_splitOn(lean_object* v_s_548_, lean_object* v_sep_549_){
_start:
{
lean_object* v___x_553_; uint8_t v___x_554_; 
v___x_553_ = ((lean_object*)(l_Substring_Raw_extract___closed__0));
v___x_554_ = lean_string_dec_eq(v_sep_549_, v___x_553_);
if (v___x_554_ == 0)
{
lean_object* v_str_555_; lean_object* v_startPos_556_; lean_object* v_stopPos_557_; uint8_t v___x_558_; 
v_str_555_ = lean_ctor_get(v_s_548_, 0);
v_startPos_556_ = lean_ctor_get(v_s_548_, 1);
v_stopPos_557_ = lean_ctor_get(v_s_548_, 2);
v___x_558_ = lean_string_is_valid_pos(v_str_555_, v_startPos_556_);
if (v___x_558_ == 0)
{
lean_dec_ref(v_sep_549_);
goto v___jp_550_;
}
else
{
uint8_t v___x_559_; 
v___x_559_ = lean_string_is_valid_pos(v_str_555_, v_stopPos_557_);
if (v___x_559_ == 0)
{
lean_dec_ref(v_sep_549_);
goto v___jp_550_;
}
else
{
uint8_t v___x_560_; 
v___x_560_ = lean_nat_dec_le(v_startPos_556_, v_stopPos_557_);
if (v___x_560_ == 0)
{
lean_dec_ref(v_sep_549_);
goto v___jp_550_;
}
else
{
lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_573_; 
lean_inc(v_stopPos_557_);
lean_inc(v_startPos_556_);
lean_inc_ref(v_str_555_);
v_isSharedCheck_573_ = !lean_is_exclusive(v_s_548_);
if (v_isSharedCheck_573_ == 0)
{
lean_object* v_unused_574_; lean_object* v_unused_575_; lean_object* v_unused_576_; 
v_unused_574_ = lean_ctor_get(v_s_548_, 2);
lean_dec(v_unused_574_);
v_unused_575_ = lean_ctor_get(v_s_548_, 1);
lean_dec(v_unused_575_);
v_unused_576_ = lean_ctor_get(v_s_548_, 0);
lean_dec(v_unused_576_);
v___x_562_ = v_s_548_;
v_isShared_563_ = v_isSharedCheck_573_;
goto v_resetjp_561_;
}
else
{
lean_dec(v_s_548_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_573_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_565_; 
lean_inc(v_stopPos_557_);
lean_inc(v_startPos_556_);
lean_inc_ref(v_str_555_);
if (v_isShared_563_ == 0)
{
v___x_565_ = v___x_562_;
goto v_reusejp_564_;
}
else
{
lean_object* v_reuseFailAlloc_572_; 
v_reuseFailAlloc_572_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_572_, 0, v_str_555_);
lean_ctor_set(v_reuseFailAlloc_572_, 1, v_startPos_556_);
lean_ctor_set(v_reuseFailAlloc_572_, 2, v_stopPos_557_);
v___x_565_ = v_reuseFailAlloc_572_;
goto v_reusejp_564_;
}
v_reusejp_564_:
{
lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; 
v___x_566_ = l_String_Slice_splitToSubslice___at___00Substring_Raw_splitOn_spec__0___redArg(v_sep_549_);
v___x_567_ = ((lean_object*)(l_Substring_Raw_splitOn___closed__0));
v___x_568_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(v_startPos_556_, v_str_555_, v___x_565_, v_stopPos_557_, v___x_566_, v___x_567_);
lean_dec(v_stopPos_557_);
lean_dec_ref(v___x_565_);
lean_dec(v_startPos_556_);
v___x_569_ = lean_array_to_list(v___x_568_);
v___x_570_ = lean_box(0);
v___x_571_ = l_List_mapTR_loop___at___00Substring_Raw_splitOn_spec__2(v___x_569_, v___x_570_);
return v___x_571_;
}
}
}
}
}
}
else
{
lean_object* v___x_577_; lean_object* v___x_578_; 
lean_dec_ref(v_sep_549_);
v___x_577_ = lean_box(0);
v___x_578_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_578_, 0, v_s_548_);
lean_ctor_set(v___x_578_, 1, v___x_577_);
return v___x_578_;
}
v___jp_550_:
{
lean_object* v___x_551_; lean_object* v___x_552_; 
v___x_551_ = lean_box(0);
v___x_552_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_552_, 0, v_s_548_);
lean_ctor_set(v___x_552_, 1, v___x_551_);
return v___x_552_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1(lean_object* v___x_579_, lean_object* v___x_580_, lean_object* v_sep_581_, lean_object* v___x_582_, lean_object* v___x_583_, lean_object* v_inst_584_, lean_object* v_R_585_, lean_object* v_a_586_, lean_object* v_b_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___redArg(v___x_579_, v___x_580_, v___x_582_, v___x_583_, v_a_586_, v_b_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1___boxed(lean_object* v___x_589_, lean_object* v___x_590_, lean_object* v_sep_591_, lean_object* v___x_592_, lean_object* v___x_593_, lean_object* v_inst_594_, lean_object* v_R_595_, lean_object* v_a_596_, lean_object* v_b_597_){
_start:
{
lean_object* v_res_598_; 
v_res_598_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Substring_Raw_splitOn_spec__1(v___x_589_, v___x_590_, v_sep_591_, v___x_592_, v___x_593_, v_inst_594_, v_R_595_, v_a_596_, v_b_597_);
lean_dec(v___x_593_);
lean_dec_ref(v___x_592_);
lean_dec_ref(v_sep_591_);
lean_dec(v___x_589_);
return v_res_598_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg___lam__0(lean_object* v___y_599_, lean_object* v_f_600_, lean_object* v_it_601_, lean_object* v_acc_602_, lean_object* v_hP_603_, lean_object* v_recur_604_){
_start:
{
lean_object* v_str_605_; lean_object* v_startInclusive_606_; lean_object* v_endExclusive_607_; lean_object* v___x_608_; uint8_t v_decide_609_; 
v_str_605_ = lean_ctor_get(v___y_599_, 0);
v_startInclusive_606_ = lean_ctor_get(v___y_599_, 1);
v_endExclusive_607_ = lean_ctor_get(v___y_599_, 2);
v___x_608_ = lean_nat_sub(v_endExclusive_607_, v_startInclusive_606_);
v_decide_609_ = lean_nat_dec_eq(v_it_601_, v___x_608_);
lean_dec(v___x_608_);
if (v_decide_609_ == 0)
{
lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; uint32_t v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_610_ = lean_nat_add(v_startInclusive_606_, v_it_601_);
v___x_611_ = lean_string_utf8_next_fast(v_str_605_, v___x_610_);
v___x_612_ = lean_nat_sub(v___x_611_, v_startInclusive_606_);
v___x_613_ = lean_string_utf8_get_fast(v_str_605_, v___x_610_);
lean_dec(v___x_610_);
v___x_614_ = lean_box_uint32(v___x_613_);
v___x_615_ = lean_apply_2(v_f_600_, v_acc_602_, v___x_614_);
v___x_616_ = lean_apply_4(v_recur_604_, v___x_612_, v___x_615_, lean_box(0), lean_box(0));
return v___x_616_;
}
else
{
lean_dec(v_recur_604_);
lean_dec(v_f_600_);
return v_acc_602_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg___lam__0___boxed(lean_object* v___y_617_, lean_object* v_f_618_, lean_object* v_it_619_, lean_object* v_acc_620_, lean_object* v_hP_621_, lean_object* v_recur_622_){
_start:
{
lean_object* v_res_623_; 
v_res_623_ = l_Substring_Raw_foldl___redArg___lam__0(v___y_617_, v_f_618_, v_it_619_, v_acc_620_, v_hP_621_, v_recur_622_);
lean_dec(v_it_619_);
lean_dec_ref(v___y_617_);
return v_res_623_;
}
}
static lean_object* _init_l_Substring_Raw_foldl___redArg___closed__3(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_627_ = ((lean_object*)(l_Substring_Raw_foldl___redArg___closed__2));
v___x_628_ = lean_unsigned_to_nat(14u);
v___x_629_ = lean_unsigned_to_nat(22u);
v___x_630_ = ((lean_object*)(l_Substring_Raw_foldl___redArg___closed__1));
v___x_631_ = ((lean_object*)(l_Substring_Raw_foldl___redArg___closed__0));
v___x_632_ = l_mkPanicMessageWithDecl(v___x_631_, v___x_630_, v___x_629_, v___x_628_, v___x_627_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl___redArg(lean_object* v_f_633_, lean_object* v_init_634_, lean_object* v_s_635_){
_start:
{
lean_object* v___y_637_; lean_object* v_str_641_; lean_object* v_startPos_642_; lean_object* v_stopPos_643_; lean_object* v___x_645_; uint8_t v_isShared_646_; uint8_t v_isSharedCheck_657_; 
v_str_641_ = lean_ctor_get(v_s_635_, 0);
v_startPos_642_ = lean_ctor_get(v_s_635_, 1);
v_stopPos_643_ = lean_ctor_get(v_s_635_, 2);
v_isSharedCheck_657_ = !lean_is_exclusive(v_s_635_);
if (v_isSharedCheck_657_ == 0)
{
v___x_645_ = v_s_635_;
v_isShared_646_ = v_isSharedCheck_657_;
goto v_resetjp_644_;
}
else
{
lean_inc(v_stopPos_643_);
lean_inc(v_startPos_642_);
lean_inc(v_str_641_);
lean_dec(v_s_635_);
v___x_645_ = lean_box(0);
v_isShared_646_ = v_isSharedCheck_657_;
goto v_resetjp_644_;
}
v___jp_636_:
{
lean_object* v___f_638_; lean_object* v___x_639_; lean_object* v___x_640_; 
v___f_638_ = lean_alloc_closure((void*)(l_Substring_Raw_foldl___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_638_, 0, v___y_637_);
lean_closure_set(v___f_638_, 1, v_f_633_);
v___x_639_ = lean_unsigned_to_nat(0u);
v___x_640_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_638_, v___x_639_, v_init_634_, lean_box(0));
return v___x_640_;
}
v_resetjp_644_:
{
lean_object* v___x_647_; uint8_t v___x_651_; 
v___x_647_ = l_String_instInhabitedSlice;
v___x_651_ = lean_string_is_valid_pos(v_str_641_, v_startPos_642_);
if (v___x_651_ == 0)
{
lean_del_object(v___x_645_);
lean_dec(v_stopPos_643_);
lean_dec(v_startPos_642_);
lean_dec_ref(v_str_641_);
goto v___jp_648_;
}
else
{
uint8_t v___x_652_; 
v___x_652_ = lean_string_is_valid_pos(v_str_641_, v_stopPos_643_);
if (v___x_652_ == 0)
{
lean_del_object(v___x_645_);
lean_dec(v_stopPos_643_);
lean_dec(v_startPos_642_);
lean_dec_ref(v_str_641_);
goto v___jp_648_;
}
else
{
uint8_t v___x_653_; 
v___x_653_ = lean_nat_dec_le(v_startPos_642_, v_stopPos_643_);
if (v___x_653_ == 0)
{
lean_del_object(v___x_645_);
lean_dec(v_stopPos_643_);
lean_dec(v_startPos_642_);
lean_dec_ref(v_str_641_);
goto v___jp_648_;
}
else
{
lean_object* v___x_655_; 
if (v_isShared_646_ == 0)
{
v___x_655_ = v___x_645_;
goto v_reusejp_654_;
}
else
{
lean_object* v_reuseFailAlloc_656_; 
v_reuseFailAlloc_656_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_656_, 0, v_str_641_);
lean_ctor_set(v_reuseFailAlloc_656_, 1, v_startPos_642_);
lean_ctor_set(v_reuseFailAlloc_656_, 2, v_stopPos_643_);
v___x_655_ = v_reuseFailAlloc_656_;
goto v_reusejp_654_;
}
v_reusejp_654_:
{
v___y_637_ = v___x_655_;
goto v___jp_636_;
}
}
}
}
v___jp_648_:
{
lean_object* v___x_649_; lean_object* v___x_650_; 
v___x_649_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_650_ = l_panic___redArg(v___x_647_, v___x_649_);
v___y_637_ = v___x_650_;
goto v___jp_636_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldl(lean_object* v_00_u03b1_658_, lean_object* v_f_659_, lean_object* v_init_660_, lean_object* v_s_661_){
_start:
{
lean_object* v___y_663_; lean_object* v_str_667_; lean_object* v_startPos_668_; lean_object* v_stopPos_669_; lean_object* v___x_671_; uint8_t v_isShared_672_; uint8_t v_isSharedCheck_683_; 
v_str_667_ = lean_ctor_get(v_s_661_, 0);
v_startPos_668_ = lean_ctor_get(v_s_661_, 1);
v_stopPos_669_ = lean_ctor_get(v_s_661_, 2);
v_isSharedCheck_683_ = !lean_is_exclusive(v_s_661_);
if (v_isSharedCheck_683_ == 0)
{
v___x_671_ = v_s_661_;
v_isShared_672_ = v_isSharedCheck_683_;
goto v_resetjp_670_;
}
else
{
lean_inc(v_stopPos_669_);
lean_inc(v_startPos_668_);
lean_inc(v_str_667_);
lean_dec(v_s_661_);
v___x_671_ = lean_box(0);
v_isShared_672_ = v_isSharedCheck_683_;
goto v_resetjp_670_;
}
v___jp_662_:
{
lean_object* v___f_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v___f_664_ = lean_alloc_closure((void*)(l_Substring_Raw_foldl___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_664_, 0, v___y_663_);
lean_closure_set(v___f_664_, 1, v_f_659_);
v___x_665_ = lean_unsigned_to_nat(0u);
v___x_666_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_664_, v___x_665_, v_init_660_, lean_box(0));
return v___x_666_;
}
v_resetjp_670_:
{
lean_object* v___x_673_; uint8_t v___x_677_; 
v___x_673_ = l_String_instInhabitedSlice;
v___x_677_ = lean_string_is_valid_pos(v_str_667_, v_startPos_668_);
if (v___x_677_ == 0)
{
lean_del_object(v___x_671_);
lean_dec(v_stopPos_669_);
lean_dec(v_startPos_668_);
lean_dec_ref(v_str_667_);
goto v___jp_674_;
}
else
{
uint8_t v___x_678_; 
v___x_678_ = lean_string_is_valid_pos(v_str_667_, v_stopPos_669_);
if (v___x_678_ == 0)
{
lean_del_object(v___x_671_);
lean_dec(v_stopPos_669_);
lean_dec(v_startPos_668_);
lean_dec_ref(v_str_667_);
goto v___jp_674_;
}
else
{
uint8_t v___x_679_; 
v___x_679_ = lean_nat_dec_le(v_startPos_668_, v_stopPos_669_);
if (v___x_679_ == 0)
{
lean_del_object(v___x_671_);
lean_dec(v_stopPos_669_);
lean_dec(v_startPos_668_);
lean_dec_ref(v_str_667_);
goto v___jp_674_;
}
else
{
lean_object* v___x_681_; 
if (v_isShared_672_ == 0)
{
v___x_681_ = v___x_671_;
goto v_reusejp_680_;
}
else
{
lean_object* v_reuseFailAlloc_682_; 
v_reuseFailAlloc_682_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_682_, 0, v_str_667_);
lean_ctor_set(v_reuseFailAlloc_682_, 1, v_startPos_668_);
lean_ctor_set(v_reuseFailAlloc_682_, 2, v_stopPos_669_);
v___x_681_ = v_reuseFailAlloc_682_;
goto v_reusejp_680_;
}
v_reusejp_680_:
{
v___y_663_ = v___x_681_;
goto v___jp_662_;
}
}
}
}
v___jp_674_:
{
lean_object* v___x_675_; lean_object* v___x_676_; 
v___x_675_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_676_ = l_panic___redArg(v___x_673_, v___x_675_);
v___y_663_ = v___x_676_;
goto v___jp_662_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg___lam__0(lean_object* v___y_684_, lean_object* v_f_685_, lean_object* v_it_686_, lean_object* v_acc_687_, lean_object* v_hP_688_, lean_object* v_recur_689_){
_start:
{
lean_object* v___x_690_; uint8_t v_decide_691_; 
v___x_690_ = lean_unsigned_to_nat(0u);
v_decide_691_ = lean_nat_dec_eq(v_it_686_, v___x_690_);
if (v_decide_691_ == 0)
{
lean_object* v_str_692_; lean_object* v_startInclusive_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v_prevPos_696_; lean_object* v___x_697_; uint32_t v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; lean_object* v___x_701_; 
v_str_692_ = lean_ctor_get(v___y_684_, 0);
v_startInclusive_693_ = lean_ctor_get(v___y_684_, 1);
v___x_694_ = lean_unsigned_to_nat(1u);
v___x_695_ = lean_nat_sub(v_it_686_, v___x_694_);
v_prevPos_696_ = l_String_Slice_posLE(v___y_684_, v___x_695_);
v___x_697_ = lean_nat_add(v_startInclusive_693_, v_prevPos_696_);
v___x_698_ = lean_string_utf8_get_fast(v_str_692_, v___x_697_);
lean_dec(v___x_697_);
v___x_699_ = lean_box_uint32(v___x_698_);
v___x_700_ = lean_apply_2(v_f_685_, v___x_699_, v_acc_687_);
v___x_701_ = lean_apply_4(v_recur_689_, v_prevPos_696_, v___x_700_, lean_box(0), lean_box(0));
return v___x_701_;
}
else
{
lean_dec(v_recur_689_);
lean_dec(v_f_685_);
return v_acc_687_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg___lam__0___boxed(lean_object* v___y_702_, lean_object* v_f_703_, lean_object* v_it_704_, lean_object* v_acc_705_, lean_object* v_hP_706_, lean_object* v_recur_707_){
_start:
{
lean_object* v_res_708_; 
v_res_708_ = l_Substring_Raw_foldr___redArg___lam__0(v___y_702_, v_f_703_, v_it_704_, v_acc_705_, v_hP_706_, v_recur_707_);
lean_dec(v_it_704_);
lean_dec_ref(v___y_702_);
return v_res_708_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr___redArg(lean_object* v_f_709_, lean_object* v_init_710_, lean_object* v_s_711_){
_start:
{
lean_object* v___y_713_; lean_object* v_str_717_; lean_object* v_startPos_718_; lean_object* v_stopPos_719_; lean_object* v___x_721_; uint8_t v_isShared_722_; uint8_t v_isSharedCheck_733_; 
v_str_717_ = lean_ctor_get(v_s_711_, 0);
v_startPos_718_ = lean_ctor_get(v_s_711_, 1);
v_stopPos_719_ = lean_ctor_get(v_s_711_, 2);
v_isSharedCheck_733_ = !lean_is_exclusive(v_s_711_);
if (v_isSharedCheck_733_ == 0)
{
v___x_721_ = v_s_711_;
v_isShared_722_ = v_isSharedCheck_733_;
goto v_resetjp_720_;
}
else
{
lean_inc(v_stopPos_719_);
lean_inc(v_startPos_718_);
lean_inc(v_str_717_);
lean_dec(v_s_711_);
v___x_721_ = lean_box(0);
v_isShared_722_ = v_isSharedCheck_733_;
goto v_resetjp_720_;
}
v___jp_712_:
{
lean_object* v___f_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
lean_inc_ref(v___y_713_);
v___f_714_ = lean_alloc_closure((void*)(l_Substring_Raw_foldr___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_714_, 0, v___y_713_);
lean_closure_set(v___f_714_, 1, v_f_709_);
v___x_715_ = l_String_Slice_revPositions(v___y_713_);
lean_dec_ref(v___y_713_);
v___x_716_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_714_, v___x_715_, v_init_710_, lean_box(0));
return v___x_716_;
}
v_resetjp_720_:
{
lean_object* v___x_723_; uint8_t v___x_727_; 
v___x_723_ = l_String_instInhabitedSlice;
v___x_727_ = lean_string_is_valid_pos(v_str_717_, v_startPos_718_);
if (v___x_727_ == 0)
{
lean_del_object(v___x_721_);
lean_dec(v_stopPos_719_);
lean_dec(v_startPos_718_);
lean_dec_ref(v_str_717_);
goto v___jp_724_;
}
else
{
uint8_t v___x_728_; 
v___x_728_ = lean_string_is_valid_pos(v_str_717_, v_stopPos_719_);
if (v___x_728_ == 0)
{
lean_del_object(v___x_721_);
lean_dec(v_stopPos_719_);
lean_dec(v_startPos_718_);
lean_dec_ref(v_str_717_);
goto v___jp_724_;
}
else
{
uint8_t v___x_729_; 
v___x_729_ = lean_nat_dec_le(v_startPos_718_, v_stopPos_719_);
if (v___x_729_ == 0)
{
lean_del_object(v___x_721_);
lean_dec(v_stopPos_719_);
lean_dec(v_startPos_718_);
lean_dec_ref(v_str_717_);
goto v___jp_724_;
}
else
{
lean_object* v___x_731_; 
if (v_isShared_722_ == 0)
{
v___x_731_ = v___x_721_;
goto v_reusejp_730_;
}
else
{
lean_object* v_reuseFailAlloc_732_; 
v_reuseFailAlloc_732_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_732_, 0, v_str_717_);
lean_ctor_set(v_reuseFailAlloc_732_, 1, v_startPos_718_);
lean_ctor_set(v_reuseFailAlloc_732_, 2, v_stopPos_719_);
v___x_731_ = v_reuseFailAlloc_732_;
goto v_reusejp_730_;
}
v_reusejp_730_:
{
v___y_713_ = v___x_731_;
goto v___jp_712_;
}
}
}
}
v___jp_724_:
{
lean_object* v___x_725_; lean_object* v___x_726_; 
v___x_725_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_726_ = l_panic___redArg(v___x_723_, v___x_725_);
v___y_713_ = v___x_726_;
goto v___jp_712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_foldr(lean_object* v_00_u03b1_734_, lean_object* v_f_735_, lean_object* v_init_736_, lean_object* v_s_737_){
_start:
{
lean_object* v___y_739_; lean_object* v_str_743_; lean_object* v_startPos_744_; lean_object* v_stopPos_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_759_; 
v_str_743_ = lean_ctor_get(v_s_737_, 0);
v_startPos_744_ = lean_ctor_get(v_s_737_, 1);
v_stopPos_745_ = lean_ctor_get(v_s_737_, 2);
v_isSharedCheck_759_ = !lean_is_exclusive(v_s_737_);
if (v_isSharedCheck_759_ == 0)
{
v___x_747_ = v_s_737_;
v_isShared_748_ = v_isSharedCheck_759_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_stopPos_745_);
lean_inc(v_startPos_744_);
lean_inc(v_str_743_);
lean_dec(v_s_737_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_759_;
goto v_resetjp_746_;
}
v___jp_738_:
{
lean_object* v___f_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
lean_inc_ref(v___y_739_);
v___f_740_ = lean_alloc_closure((void*)(l_Substring_Raw_foldr___redArg___lam__0___boxed), 6, 2);
lean_closure_set(v___f_740_, 0, v___y_739_);
lean_closure_set(v___f_740_, 1, v_f_735_);
v___x_741_ = l_String_Slice_revPositions(v___y_739_);
lean_dec_ref(v___y_739_);
v___x_742_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_740_, v___x_741_, v_init_736_, lean_box(0));
return v___x_742_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; uint8_t v___x_753_; 
v___x_749_ = l_String_instInhabitedSlice;
v___x_753_ = lean_string_is_valid_pos(v_str_743_, v_startPos_744_);
if (v___x_753_ == 0)
{
lean_del_object(v___x_747_);
lean_dec(v_stopPos_745_);
lean_dec(v_startPos_744_);
lean_dec_ref(v_str_743_);
goto v___jp_750_;
}
else
{
uint8_t v___x_754_; 
v___x_754_ = lean_string_is_valid_pos(v_str_743_, v_stopPos_745_);
if (v___x_754_ == 0)
{
lean_del_object(v___x_747_);
lean_dec(v_stopPos_745_);
lean_dec(v_startPos_744_);
lean_dec_ref(v_str_743_);
goto v___jp_750_;
}
else
{
uint8_t v___x_755_; 
v___x_755_ = lean_nat_dec_le(v_startPos_744_, v_stopPos_745_);
if (v___x_755_ == 0)
{
lean_del_object(v___x_747_);
lean_dec(v_stopPos_745_);
lean_dec(v_startPos_744_);
lean_dec_ref(v_str_743_);
goto v___jp_750_;
}
else
{
lean_object* v___x_757_; 
if (v_isShared_748_ == 0)
{
v___x_757_ = v___x_747_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_str_743_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_startPos_744_);
lean_ctor_set(v_reuseFailAlloc_758_, 2, v_stopPos_745_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
v___y_739_ = v___x_757_;
goto v___jp_738_;
}
}
}
}
v___jp_750_:
{
lean_object* v___x_751_; lean_object* v___x_752_; 
v___x_751_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_752_ = l_panic___redArg(v___x_749_, v___x_751_);
v___y_739_ = v___x_752_;
goto v___jp_738_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_any___lam__0(lean_object* v___x_760_, lean_object* v_s_761_, lean_object* v___y_762_, lean_object* v___y_763_, lean_object* v___y_764_, lean_object* v___y_765_, lean_object* v___y_766_, lean_object* v___y_767_){
_start:
{
lean_object* v___x_768_; 
v___x_768_ = l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_instIteratorLoopIdSearchStep___redArg___lam__2(v_s_761_, v___x_760_, v___y_762_, lean_box(0), lean_box(0), v___y_765_, v___y_766_, v___y_767_);
return v___x_768_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_any(lean_object* v_s_769_, lean_object* v_p_770_){
_start:
{
lean_object* v___x_771_; lean_object* v_str_772_; lean_object* v_startPos_773_; lean_object* v_stopPos_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_792_; 
lean_inc_ref(v_p_770_);
v___x_771_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v_p_770_);
v_str_772_ = lean_ctor_get(v_s_769_, 0);
v_startPos_773_ = lean_ctor_get(v_s_769_, 1);
v_stopPos_774_ = lean_ctor_get(v_s_769_, 2);
v_isSharedCheck_792_ = !lean_is_exclusive(v_s_769_);
if (v_isSharedCheck_792_ == 0)
{
v___x_776_ = v_s_769_;
v_isShared_777_ = v_isSharedCheck_792_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_stopPos_774_);
lean_inc(v_startPos_773_);
lean_inc(v_str_772_);
lean_dec(v_s_769_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_792_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v___x_778_; lean_object* v___f_779_; lean_object* v___x_780_; uint8_t v___x_785_; 
v___x_778_ = l_String_instInhabitedSlice;
v___f_779_ = lean_alloc_closure((void*)(l_Substring_Raw_any___lam__0), 8, 1);
lean_closure_set(v___f_779_, 0, v___x_771_);
v___x_780_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed), 3, 2);
lean_closure_set(v___x_780_, 0, lean_box(0));
lean_closure_set(v___x_780_, 1, v_p_770_);
v___x_785_ = lean_string_is_valid_pos(v_str_772_, v_startPos_773_);
if (v___x_785_ == 0)
{
lean_del_object(v___x_776_);
lean_dec(v_stopPos_774_);
lean_dec(v_startPos_773_);
lean_dec_ref(v_str_772_);
goto v___jp_781_;
}
else
{
uint8_t v___x_786_; 
v___x_786_ = lean_string_is_valid_pos(v_str_772_, v_stopPos_774_);
if (v___x_786_ == 0)
{
lean_del_object(v___x_776_);
lean_dec(v_stopPos_774_);
lean_dec(v_startPos_773_);
lean_dec_ref(v_str_772_);
goto v___jp_781_;
}
else
{
uint8_t v___x_787_; 
v___x_787_ = lean_nat_dec_le(v_startPos_773_, v_stopPos_774_);
if (v___x_787_ == 0)
{
lean_del_object(v___x_776_);
lean_dec(v_stopPos_774_);
lean_dec(v_startPos_773_);
lean_dec_ref(v_str_772_);
goto v___jp_781_;
}
else
{
lean_object* v___x_789_; 
if (v_isShared_777_ == 0)
{
v___x_789_ = v___x_776_;
goto v_reusejp_788_;
}
else
{
lean_object* v_reuseFailAlloc_791_; 
v_reuseFailAlloc_791_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_791_, 0, v_str_772_);
lean_ctor_set(v_reuseFailAlloc_791_, 1, v_startPos_773_);
lean_ctor_set(v_reuseFailAlloc_791_, 2, v_stopPos_774_);
v___x_789_ = v_reuseFailAlloc_791_;
goto v_reusejp_788_;
}
v_reusejp_788_:
{
uint8_t v___x_790_; 
v___x_790_ = l_String_Slice_contains___redArg(v___f_779_, v___x_789_, v___x_780_);
return v___x_790_;
}
}
}
}
v___jp_781_:
{
lean_object* v___x_782_; lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_782_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_783_ = l_panic___redArg(v___x_778_, v___x_782_);
v___x_784_ = l_String_Slice_contains___redArg(v___f_779_, v___x_783_, v___x_780_);
return v___x_784_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_any___boxed(lean_object* v_s_793_, lean_object* v_p_794_){
_start:
{
uint8_t v_res_795_; lean_object* v_r_796_; 
v_res_795_ = l_Substring_Raw_any(v_s_793_, v_p_794_);
v_r_796_ = lean_box(v_res_795_);
return v_r_796_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_all(lean_object* v_s_797_, lean_object* v_p_798_){
_start:
{
lean_object* v___y_800_; lean_object* v_startInclusive_801_; lean_object* v_endExclusive_802_; lean_object* v_str_808_; lean_object* v_startPos_809_; lean_object* v_stopPos_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_826_; 
v_str_808_ = lean_ctor_get(v_s_797_, 0);
v_startPos_809_ = lean_ctor_get(v_s_797_, 1);
v_stopPos_810_ = lean_ctor_get(v_s_797_, 2);
v_isSharedCheck_826_ = !lean_is_exclusive(v_s_797_);
if (v_isSharedCheck_826_ == 0)
{
v___x_812_ = v_s_797_;
v_isShared_813_ = v_isSharedCheck_826_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_stopPos_810_);
lean_inc(v_startPos_809_);
lean_inc(v_str_808_);
lean_dec(v_s_797_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_826_;
goto v_resetjp_811_;
}
v___jp_799_:
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; uint8_t v_decide_807_; 
v___x_803_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v_p_798_);
v___x_804_ = lean_unsigned_to_nat(0u);
v___x_805_ = l_String_Slice_Pos_skipWhile___redArg(v___y_800_, v___x_804_, v___x_803_);
lean_dec_ref(v___y_800_);
v___x_806_ = lean_nat_sub(v_endExclusive_802_, v_startInclusive_801_);
lean_dec(v_startInclusive_801_);
lean_dec(v_endExclusive_802_);
v_decide_807_ = lean_nat_dec_eq(v___x_805_, v___x_806_);
lean_dec(v___x_806_);
lean_dec(v___x_805_);
return v_decide_807_;
}
v_resetjp_811_:
{
lean_object* v___x_814_; uint8_t v___x_820_; 
v___x_814_ = l_String_instInhabitedSlice;
v___x_820_ = lean_string_is_valid_pos(v_str_808_, v_startPos_809_);
if (v___x_820_ == 0)
{
lean_del_object(v___x_812_);
lean_dec(v_stopPos_810_);
lean_dec(v_startPos_809_);
lean_dec_ref(v_str_808_);
goto v___jp_815_;
}
else
{
uint8_t v___x_821_; 
v___x_821_ = lean_string_is_valid_pos(v_str_808_, v_stopPos_810_);
if (v___x_821_ == 0)
{
lean_del_object(v___x_812_);
lean_dec(v_stopPos_810_);
lean_dec(v_startPos_809_);
lean_dec_ref(v_str_808_);
goto v___jp_815_;
}
else
{
uint8_t v___x_822_; 
v___x_822_ = lean_nat_dec_le(v_startPos_809_, v_stopPos_810_);
if (v___x_822_ == 0)
{
lean_del_object(v___x_812_);
lean_dec(v_stopPos_810_);
lean_dec(v_startPos_809_);
lean_dec_ref(v_str_808_);
goto v___jp_815_;
}
else
{
lean_object* v___x_824_; 
lean_inc(v_stopPos_810_);
lean_inc(v_startPos_809_);
if (v_isShared_813_ == 0)
{
v___x_824_ = v___x_812_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v_str_808_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_startPos_809_);
lean_ctor_set(v_reuseFailAlloc_825_, 2, v_stopPos_810_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
v___y_800_ = v___x_824_;
v_startInclusive_801_ = v_startPos_809_;
v_endExclusive_802_ = v_stopPos_810_;
goto v___jp_799_;
}
}
}
}
v___jp_815_:
{
lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v_startInclusive_818_; lean_object* v_endExclusive_819_; 
v___x_816_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_817_ = l_panic___redArg(v___x_814_, v___x_816_);
v_startInclusive_818_ = lean_ctor_get(v___x_817_, 1);
lean_inc(v_startInclusive_818_);
v_endExclusive_819_ = lean_ctor_get(v___x_817_, 2);
lean_inc(v_endExclusive_819_);
v___y_800_ = v___x_817_;
v_startInclusive_801_ = v_startInclusive_818_;
v_endExclusive_802_ = v_endExclusive_819_;
goto v___jp_799_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_all___boxed(lean_object* v_s_827_, lean_object* v_p_828_){
_start:
{
uint8_t v_res_829_; lean_object* v_r_830_; 
v_res_829_ = l_Substring_Raw_all(v_s_827_, v_p_828_);
v_r_830_ = lean_box(v_res_829_);
return v_r_830_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(lean_object* v_msg_831_){
_start:
{
lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_832_ = l_String_instInhabitedSlice;
v___x_833_ = lean_panic_fn_borrowed(v___x_832_, v_msg_831_);
return v___x_833_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(lean_object* v_p_834_, lean_object* v_s_835_, lean_object* v_pos_836_){
_start:
{
lean_object* v_str_837_; lean_object* v_startInclusive_838_; lean_object* v_endExclusive_839_; lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___x_842_; uint8_t v_decide_843_; 
v_str_837_ = lean_ctor_get(v_s_835_, 0);
v_startInclusive_838_ = lean_ctor_get(v_s_835_, 1);
v_endExclusive_839_ = lean_ctor_get(v_s_835_, 2);
v___x_840_ = lean_nat_add(v_startInclusive_838_, v_pos_836_);
v___x_841_ = lean_unsigned_to_nat(0u);
v___x_842_ = lean_nat_sub(v_endExclusive_839_, v___x_840_);
v_decide_843_ = lean_nat_dec_eq(v___x_841_, v___x_842_);
lean_dec(v___x_842_);
if (v_decide_843_ == 0)
{
uint32_t v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; 
v___x_844_ = lean_string_utf8_get_fast(v_str_837_, v___x_840_);
v___x_845_ = lean_box_uint32(v___x_844_);
lean_inc_ref(v_p_834_);
v___x_846_ = lean_apply_1(v_p_834_, v___x_845_);
v___x_847_ = lean_unbox(v___x_846_);
if (v___x_847_ == 0)
{
lean_dec(v___x_840_);
lean_dec_ref(v_p_834_);
return v_pos_836_;
}
else
{
lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; uint8_t v___x_851_; 
v___x_848_ = lean_string_utf8_next_fast(v_str_837_, v___x_840_);
v___x_849_ = lean_nat_sub(v___x_848_, v___x_840_);
lean_dec(v___x_840_);
v___x_850_ = lean_nat_add(v_pos_836_, v___x_849_);
lean_dec(v___x_849_);
v___x_851_ = lean_nat_dec_lt(v_pos_836_, v___x_850_);
if (v___x_851_ == 0)
{
lean_dec(v___x_850_);
lean_dec_ref(v_p_834_);
return v_pos_836_;
}
else
{
lean_dec(v_pos_836_);
v_pos_836_ = v___x_850_;
goto _start;
}
}
}
else
{
lean_dec(v___x_840_);
lean_dec_ref(v_p_834_);
return v_pos_836_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0___boxed(lean_object* v_p_853_, lean_object* v_s_854_, lean_object* v_pos_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(v_p_853_, v_s_854_, v_pos_855_);
lean_dec_ref(v_s_854_);
return v_res_856_;
}
}
LEAN_EXPORT uint8_t lean_substring_all(lean_object* v_s_857_, lean_object* v_p_858_){
_start:
{
lean_object* v___y_860_; lean_object* v_startInclusive_861_; lean_object* v_endExclusive_862_; lean_object* v_str_872_; lean_object* v_startPos_873_; lean_object* v_stopPos_874_; lean_object* v___x_876_; uint8_t v_isShared_877_; uint8_t v_isSharedCheck_884_; 
v_str_872_ = lean_ctor_get(v_s_857_, 0);
v_startPos_873_ = lean_ctor_get(v_s_857_, 1);
v_stopPos_874_ = lean_ctor_get(v_s_857_, 2);
v_isSharedCheck_884_ = !lean_is_exclusive(v_s_857_);
if (v_isSharedCheck_884_ == 0)
{
v___x_876_ = v_s_857_;
v_isShared_877_ = v_isSharedCheck_884_;
goto v_resetjp_875_;
}
else
{
lean_inc(v_stopPos_874_);
lean_inc(v_startPos_873_);
lean_inc(v_str_872_);
lean_dec(v_s_857_);
v___x_876_ = lean_box(0);
v_isShared_877_ = v_isSharedCheck_884_;
goto v_resetjp_875_;
}
v___jp_859_:
{
lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; uint8_t v_decide_866_; 
v___x_863_ = lean_unsigned_to_nat(0u);
v___x_864_ = l_String_Slice_Pos_skipWhile___at___00Substring_Raw_Internal_allImpl_spec__0(v_p_858_, v___y_860_, v___x_863_);
lean_dec_ref(v___y_860_);
v___x_865_ = lean_nat_sub(v_endExclusive_862_, v_startInclusive_861_);
lean_dec(v_startInclusive_861_);
lean_dec(v_endExclusive_862_);
v_decide_866_ = lean_nat_dec_eq(v___x_864_, v___x_865_);
lean_dec(v___x_865_);
lean_dec(v___x_864_);
return v_decide_866_;
}
v___jp_867_:
{
lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v_startInclusive_870_; lean_object* v_endExclusive_871_; 
v___x_868_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_869_ = l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(v___x_868_);
v_startInclusive_870_ = lean_ctor_get(v___x_869_, 1);
lean_inc(v_startInclusive_870_);
v_endExclusive_871_ = lean_ctor_get(v___x_869_, 2);
lean_inc(v_endExclusive_871_);
v___y_860_ = v___x_869_;
v_startInclusive_861_ = v_startInclusive_870_;
v_endExclusive_862_ = v_endExclusive_871_;
goto v___jp_859_;
}
v_resetjp_875_:
{
uint8_t v___x_878_; 
v___x_878_ = lean_string_is_valid_pos(v_str_872_, v_startPos_873_);
if (v___x_878_ == 0)
{
lean_del_object(v___x_876_);
lean_dec(v_stopPos_874_);
lean_dec(v_startPos_873_);
lean_dec_ref(v_str_872_);
goto v___jp_867_;
}
else
{
uint8_t v___x_879_; 
v___x_879_ = lean_string_is_valid_pos(v_str_872_, v_stopPos_874_);
if (v___x_879_ == 0)
{
lean_del_object(v___x_876_);
lean_dec(v_stopPos_874_);
lean_dec(v_startPos_873_);
lean_dec_ref(v_str_872_);
goto v___jp_867_;
}
else
{
uint8_t v___x_880_; 
v___x_880_ = lean_nat_dec_le(v_startPos_873_, v_stopPos_874_);
if (v___x_880_ == 0)
{
lean_del_object(v___x_876_);
lean_dec(v_stopPos_874_);
lean_dec(v_startPos_873_);
lean_dec_ref(v_str_872_);
goto v___jp_867_;
}
else
{
lean_object* v___x_882_; 
lean_inc(v_stopPos_874_);
lean_inc(v_startPos_873_);
if (v_isShared_877_ == 0)
{
v___x_882_ = v___x_876_;
goto v_reusejp_881_;
}
else
{
lean_object* v_reuseFailAlloc_883_; 
v_reuseFailAlloc_883_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_883_, 0, v_str_872_);
lean_ctor_set(v_reuseFailAlloc_883_, 1, v_startPos_873_);
lean_ctor_set(v_reuseFailAlloc_883_, 2, v_stopPos_874_);
v___x_882_ = v_reuseFailAlloc_883_;
goto v_reusejp_881_;
}
v_reusejp_881_:
{
v___y_860_ = v___x_882_;
v_startInclusive_861_ = v_startPos_873_;
v_endExclusive_862_ = v_stopPos_874_;
goto v___jp_859_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_allImpl___boxed(lean_object* v_s_885_, lean_object* v_p_886_){
_start:
{
uint8_t v_res_887_; lean_object* v_r_888_; 
v_res_887_ = lean_substring_all(v_s_885_, v_p_886_);
v_r_888_ = lean_box(v_res_887_);
return v_r_888_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_contains___lam__0(uint32_t v_c_889_, uint32_t v_a_890_){
_start:
{
uint8_t v___x_891_; 
v___x_891_ = lean_uint32_dec_eq(v_a_890_, v_c_889_);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_contains___lam__0___boxed(lean_object* v_c_892_, lean_object* v_a_893_){
_start:
{
uint32_t v_c_boxed_894_; uint32_t v_a_boxed_895_; uint8_t v_res_896_; lean_object* v_r_897_; 
v_c_boxed_894_ = lean_unbox_uint32(v_c_892_);
lean_dec(v_c_892_);
v_a_boxed_895_ = lean_unbox_uint32(v_a_893_);
lean_dec(v_a_893_);
v_res_896_ = l_Substring_Raw_contains___lam__0(v_c_boxed_894_, v_a_boxed_895_);
v_r_897_ = lean_box(v_res_896_);
return v_r_897_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_contains(lean_object* v_s_898_, uint32_t v_c_899_){
_start:
{
lean_object* v___x_900_; lean_object* v___f_901_; lean_object* v___x_902_; lean_object* v_str_903_; lean_object* v_startPos_904_; lean_object* v_stopPos_905_; lean_object* v___x_907_; uint8_t v_isShared_908_; uint8_t v_isSharedCheck_923_; 
v___x_900_ = lean_box_uint32(v_c_899_);
v___f_901_ = lean_alloc_closure((void*)(l_Substring_Raw_contains___lam__0___boxed), 2, 1);
lean_closure_set(v___f_901_, 0, v___x_900_);
lean_inc_ref(v___f_901_);
v___x_902_ = l_String_Slice_Pattern_CharPred_instForwardPatternForallCharBool(v___f_901_);
v_str_903_ = lean_ctor_get(v_s_898_, 0);
v_startPos_904_ = lean_ctor_get(v_s_898_, 1);
v_stopPos_905_ = lean_ctor_get(v_s_898_, 2);
v_isSharedCheck_923_ = !lean_is_exclusive(v_s_898_);
if (v_isSharedCheck_923_ == 0)
{
v___x_907_ = v_s_898_;
v_isShared_908_ = v_isSharedCheck_923_;
goto v_resetjp_906_;
}
else
{
lean_inc(v_stopPos_905_);
lean_inc(v_startPos_904_);
lean_inc(v_str_903_);
lean_dec(v_s_898_);
v___x_907_ = lean_box(0);
v_isShared_908_ = v_isSharedCheck_923_;
goto v_resetjp_906_;
}
v_resetjp_906_:
{
lean_object* v___x_909_; lean_object* v___f_910_; lean_object* v___x_911_; uint8_t v___x_916_; 
v___x_909_ = l_String_instInhabitedSlice;
v___f_910_ = lean_alloc_closure((void*)(l_Substring_Raw_any___lam__0), 8, 1);
lean_closure_set(v___f_910_, 0, v___x_902_);
v___x_911_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ToForwardSearcher_DefaultForwardSearcher_iter___boxed), 3, 2);
lean_closure_set(v___x_911_, 0, lean_box(0));
lean_closure_set(v___x_911_, 1, v___f_901_);
v___x_916_ = lean_string_is_valid_pos(v_str_903_, v_startPos_904_);
if (v___x_916_ == 0)
{
lean_del_object(v___x_907_);
lean_dec(v_stopPos_905_);
lean_dec(v_startPos_904_);
lean_dec_ref(v_str_903_);
goto v___jp_912_;
}
else
{
uint8_t v___x_917_; 
v___x_917_ = lean_string_is_valid_pos(v_str_903_, v_stopPos_905_);
if (v___x_917_ == 0)
{
lean_del_object(v___x_907_);
lean_dec(v_stopPos_905_);
lean_dec(v_startPos_904_);
lean_dec_ref(v_str_903_);
goto v___jp_912_;
}
else
{
uint8_t v___x_918_; 
v___x_918_ = lean_nat_dec_le(v_startPos_904_, v_stopPos_905_);
if (v___x_918_ == 0)
{
lean_del_object(v___x_907_);
lean_dec(v_stopPos_905_);
lean_dec(v_startPos_904_);
lean_dec_ref(v_str_903_);
goto v___jp_912_;
}
else
{
lean_object* v___x_920_; 
if (v_isShared_908_ == 0)
{
v___x_920_ = v___x_907_;
goto v_reusejp_919_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v_str_903_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v_startPos_904_);
lean_ctor_set(v_reuseFailAlloc_922_, 2, v_stopPos_905_);
v___x_920_ = v_reuseFailAlloc_922_;
goto v_reusejp_919_;
}
v_reusejp_919_:
{
uint8_t v___x_921_; 
v___x_921_ = l_String_Slice_contains___redArg(v___f_910_, v___x_920_, v___x_911_);
return v___x_921_;
}
}
}
}
v___jp_912_:
{
lean_object* v___x_913_; lean_object* v___x_914_; uint8_t v___x_915_; 
v___x_913_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_914_ = l_panic___redArg(v___x_909_, v___x_913_);
v___x_915_ = l_String_Slice_contains___redArg(v___f_910_, v___x_914_, v___x_911_);
return v___x_915_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_contains___boxed(lean_object* v_s_924_, lean_object* v_c_925_){
_start:
{
uint32_t v_c_boxed_926_; uint8_t v_res_927_; lean_object* v_r_928_; 
v_c_boxed_926_ = lean_unbox_uint32(v_c_925_);
lean_dec(v_c_925_);
v_res_927_ = l_Substring_Raw_contains(v_s_924_, v_c_boxed_926_);
v_r_928_ = lean_box(v_res_927_);
return v_r_928_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux(lean_object* v_s_929_, lean_object* v_stopPos_930_, lean_object* v_p_931_, lean_object* v_i_932_){
_start:
{
uint8_t v___x_933_; 
v___x_933_ = lean_nat_dec_lt(v_i_932_, v_stopPos_930_);
if (v___x_933_ == 0)
{
lean_dec_ref(v_p_931_);
return v_i_932_;
}
else
{
uint32_t v___x_934_; lean_object* v___x_935_; lean_object* v___x_936_; uint8_t v___x_937_; 
v___x_934_ = lean_string_utf8_get(v_s_929_, v_i_932_);
v___x_935_ = lean_box_uint32(v___x_934_);
lean_inc_ref(v_p_931_);
v___x_936_ = lean_apply_1(v_p_931_, v___x_935_);
v___x_937_ = lean_unbox(v___x_936_);
if (v___x_937_ == 0)
{
lean_dec_ref(v_p_931_);
return v_i_932_;
}
else
{
lean_object* v___x_938_; 
v___x_938_ = lean_string_utf8_next(v_s_929_, v_i_932_);
lean_dec(v_i_932_);
v_i_932_ = v___x_938_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___boxed(lean_object* v_s_940_, lean_object* v_stopPos_941_, lean_object* v_p_942_, lean_object* v_i_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_Substring_Raw_takeWhileAux(v_s_940_, v_stopPos_941_, v_p_942_, v_i_943_);
lean_dec(v_stopPos_941_);
lean_dec_ref(v_s_940_);
return v_res_944_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhile(lean_object* v_x_945_, lean_object* v_x_946_){
_start:
{
lean_object* v_str_947_; lean_object* v_startPos_948_; lean_object* v_stopPos_949_; lean_object* v___x_951_; uint8_t v_isShared_952_; uint8_t v_isSharedCheck_957_; 
v_str_947_ = lean_ctor_get(v_x_945_, 0);
v_startPos_948_ = lean_ctor_get(v_x_945_, 1);
v_stopPos_949_ = lean_ctor_get(v_x_945_, 2);
v_isSharedCheck_957_ = !lean_is_exclusive(v_x_945_);
if (v_isSharedCheck_957_ == 0)
{
v___x_951_ = v_x_945_;
v_isShared_952_ = v_isSharedCheck_957_;
goto v_resetjp_950_;
}
else
{
lean_inc(v_stopPos_949_);
lean_inc(v_startPos_948_);
lean_inc(v_str_947_);
lean_dec(v_x_945_);
v___x_951_ = lean_box(0);
v_isShared_952_ = v_isSharedCheck_957_;
goto v_resetjp_950_;
}
v_resetjp_950_:
{
lean_object* v_e_953_; lean_object* v___x_955_; 
lean_inc(v_startPos_948_);
v_e_953_ = l_Substring_Raw_takeWhileAux(v_str_947_, v_stopPos_949_, v_x_946_, v_startPos_948_);
lean_dec(v_stopPos_949_);
if (v_isShared_952_ == 0)
{
lean_ctor_set(v___x_951_, 2, v_e_953_);
v___x_955_ = v___x_951_;
goto v_reusejp_954_;
}
else
{
lean_object* v_reuseFailAlloc_956_; 
v_reuseFailAlloc_956_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_956_, 0, v_str_947_);
lean_ctor_set(v_reuseFailAlloc_956_, 1, v_startPos_948_);
lean_ctor_set(v_reuseFailAlloc_956_, 2, v_e_953_);
v___x_955_ = v_reuseFailAlloc_956_;
goto v_reusejp_954_;
}
v_reusejp_954_:
{
return v___x_955_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(lean_object* v_a_958_, lean_object* v_s_959_, lean_object* v_stopPos_960_, lean_object* v_i_961_){
_start:
{
uint8_t v___x_962_; 
v___x_962_ = lean_nat_dec_lt(v_i_961_, v_stopPos_960_);
if (v___x_962_ == 0)
{
lean_dec_ref(v_a_958_);
return v_i_961_;
}
else
{
uint32_t v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; 
v___x_963_ = lean_string_utf8_get(v_s_959_, v_i_961_);
v___x_964_ = lean_box_uint32(v___x_963_);
lean_inc_ref(v_a_958_);
v___x_965_ = lean_apply_1(v_a_958_, v___x_964_);
v___x_966_ = lean_unbox(v___x_965_);
if (v___x_966_ == 0)
{
lean_dec_ref(v_a_958_);
return v_i_961_;
}
else
{
lean_object* v___x_967_; 
v___x_967_ = lean_string_utf8_next(v_s_959_, v_i_961_);
lean_dec(v_i_961_);
v_i_961_ = v___x_967_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0___boxed(lean_object* v_a_969_, lean_object* v_s_970_, lean_object* v_stopPos_971_, lean_object* v_i_972_){
_start:
{
lean_object* v_res_973_; 
v_res_973_ = l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(v_a_969_, v_s_970_, v_stopPos_971_, v_i_972_);
lean_dec(v_stopPos_971_);
lean_dec_ref(v_s_970_);
return v_res_973_;
}
}
LEAN_EXPORT lean_object* lean_substring_takewhile(lean_object* v_a_974_, lean_object* v_a_975_){
_start:
{
lean_object* v_str_976_; lean_object* v_startPos_977_; lean_object* v_stopPos_978_; lean_object* v___x_980_; uint8_t v_isShared_981_; uint8_t v_isSharedCheck_986_; 
v_str_976_ = lean_ctor_get(v_a_974_, 0);
v_startPos_977_ = lean_ctor_get(v_a_974_, 1);
v_stopPos_978_ = lean_ctor_get(v_a_974_, 2);
v_isSharedCheck_986_ = !lean_is_exclusive(v_a_974_);
if (v_isSharedCheck_986_ == 0)
{
v___x_980_ = v_a_974_;
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
else
{
lean_inc(v_stopPos_978_);
lean_inc(v_startPos_977_);
lean_inc(v_str_976_);
lean_dec(v_a_974_);
v___x_980_ = lean_box(0);
v_isShared_981_ = v_isSharedCheck_986_;
goto v_resetjp_979_;
}
v_resetjp_979_:
{
lean_object* v_e_982_; lean_object* v___x_984_; 
lean_inc(v_startPos_977_);
v_e_982_ = l_Substring_Raw_takeWhileAux___at___00Substring_Raw_Internal_takeWhileImpl_spec__0(v_a_975_, v_str_976_, v_stopPos_978_, v_startPos_977_);
lean_dec(v_stopPos_978_);
if (v_isShared_981_ == 0)
{
lean_ctor_set(v___x_980_, 2, v_e_982_);
v___x_984_ = v___x_980_;
goto v_reusejp_983_;
}
else
{
lean_object* v_reuseFailAlloc_985_; 
v_reuseFailAlloc_985_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_985_, 0, v_str_976_);
lean_ctor_set(v_reuseFailAlloc_985_, 1, v_startPos_977_);
lean_ctor_set(v_reuseFailAlloc_985_, 2, v_e_982_);
v___x_984_ = v_reuseFailAlloc_985_;
goto v_reusejp_983_;
}
v_reusejp_983_:
{
return v___x_984_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropWhile(lean_object* v_x_987_, lean_object* v_x_988_){
_start:
{
lean_object* v_str_989_; lean_object* v_startPos_990_; lean_object* v_stopPos_991_; lean_object* v___x_993_; uint8_t v_isShared_994_; uint8_t v_isSharedCheck_999_; 
v_str_989_ = lean_ctor_get(v_x_987_, 0);
v_startPos_990_ = lean_ctor_get(v_x_987_, 1);
v_stopPos_991_ = lean_ctor_get(v_x_987_, 2);
v_isSharedCheck_999_ = !lean_is_exclusive(v_x_987_);
if (v_isSharedCheck_999_ == 0)
{
v___x_993_ = v_x_987_;
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
else
{
lean_inc(v_stopPos_991_);
lean_inc(v_startPos_990_);
lean_inc(v_str_989_);
lean_dec(v_x_987_);
v___x_993_ = lean_box(0);
v_isShared_994_ = v_isSharedCheck_999_;
goto v_resetjp_992_;
}
v_resetjp_992_:
{
lean_object* v_b_995_; lean_object* v___x_997_; 
v_b_995_ = l_Substring_Raw_takeWhileAux(v_str_989_, v_stopPos_991_, v_x_988_, v_startPos_990_);
if (v_isShared_994_ == 0)
{
lean_ctor_set(v___x_993_, 1, v_b_995_);
v___x_997_ = v___x_993_;
goto v_reusejp_996_;
}
else
{
lean_object* v_reuseFailAlloc_998_; 
v_reuseFailAlloc_998_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_998_, 0, v_str_989_);
lean_ctor_set(v_reuseFailAlloc_998_, 1, v_b_995_);
lean_ctor_set(v_reuseFailAlloc_998_, 2, v_stopPos_991_);
v___x_997_ = v_reuseFailAlloc_998_;
goto v_reusejp_996_;
}
v_reusejp_996_:
{
return v___x_997_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux(lean_object* v_s_1000_, lean_object* v_begPos_1001_, lean_object* v_p_1002_, lean_object* v_i_1003_){
_start:
{
uint8_t v___x_1004_; 
v___x_1004_ = lean_nat_dec_lt(v_begPos_1001_, v_i_1003_);
if (v___x_1004_ == 0)
{
lean_dec_ref(v_p_1002_);
return v_i_1003_;
}
else
{
lean_object* v_i_x27_1005_; uint32_t v_c_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; uint8_t v___x_1009_; 
v_i_x27_1005_ = lean_string_utf8_prev(v_s_1000_, v_i_1003_);
v_c_1006_ = lean_string_utf8_get(v_s_1000_, v_i_x27_1005_);
v___x_1007_ = lean_box_uint32(v_c_1006_);
lean_inc_ref(v_p_1002_);
v___x_1008_ = lean_apply_1(v_p_1002_, v___x_1007_);
v___x_1009_ = lean_unbox(v___x_1008_);
if (v___x_1009_ == 0)
{
lean_dec(v_i_x27_1005_);
lean_dec_ref(v_p_1002_);
return v_i_1003_;
}
else
{
lean_dec(v_i_1003_);
v_i_1003_ = v_i_x27_1005_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhileAux___boxed(lean_object* v_s_1011_, lean_object* v_begPos_1012_, lean_object* v_p_1013_, lean_object* v_i_1014_){
_start:
{
lean_object* v_res_1015_; 
v_res_1015_ = l_Substring_Raw_takeRightWhileAux(v_s_1011_, v_begPos_1012_, v_p_1013_, v_i_1014_);
lean_dec(v_begPos_1012_);
lean_dec_ref(v_s_1011_);
return v_res_1015_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_takeRightWhile(lean_object* v_x_1016_, lean_object* v_x_1017_){
_start:
{
lean_object* v_str_1018_; lean_object* v_startPos_1019_; lean_object* v_stopPos_1020_; lean_object* v___x_1022_; uint8_t v_isShared_1023_; uint8_t v_isSharedCheck_1028_; 
v_str_1018_ = lean_ctor_get(v_x_1016_, 0);
v_startPos_1019_ = lean_ctor_get(v_x_1016_, 1);
v_stopPos_1020_ = lean_ctor_get(v_x_1016_, 2);
v_isSharedCheck_1028_ = !lean_is_exclusive(v_x_1016_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1022_ = v_x_1016_;
v_isShared_1023_ = v_isSharedCheck_1028_;
goto v_resetjp_1021_;
}
else
{
lean_inc(v_stopPos_1020_);
lean_inc(v_startPos_1019_);
lean_inc(v_str_1018_);
lean_dec(v_x_1016_);
v___x_1022_ = lean_box(0);
v_isShared_1023_ = v_isSharedCheck_1028_;
goto v_resetjp_1021_;
}
v_resetjp_1021_:
{
lean_object* v_b_1024_; lean_object* v___x_1026_; 
lean_inc(v_stopPos_1020_);
v_b_1024_ = l_Substring_Raw_takeRightWhileAux(v_str_1018_, v_startPos_1019_, v_x_1017_, v_stopPos_1020_);
lean_dec(v_startPos_1019_);
if (v_isShared_1023_ == 0)
{
lean_ctor_set(v___x_1022_, 1, v_b_1024_);
v___x_1026_ = v___x_1022_;
goto v_reusejp_1025_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v_str_1018_);
lean_ctor_set(v_reuseFailAlloc_1027_, 1, v_b_1024_);
lean_ctor_set(v_reuseFailAlloc_1027_, 2, v_stopPos_1020_);
v___x_1026_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1025_;
}
v_reusejp_1025_:
{
return v___x_1026_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropRightWhile(lean_object* v_x_1029_, lean_object* v_x_1030_){
_start:
{
lean_object* v_str_1031_; lean_object* v_startPos_1032_; lean_object* v_stopPos_1033_; lean_object* v___x_1035_; uint8_t v_isShared_1036_; uint8_t v_isSharedCheck_1041_; 
v_str_1031_ = lean_ctor_get(v_x_1029_, 0);
v_startPos_1032_ = lean_ctor_get(v_x_1029_, 1);
v_stopPos_1033_ = lean_ctor_get(v_x_1029_, 2);
v_isSharedCheck_1041_ = !lean_is_exclusive(v_x_1029_);
if (v_isSharedCheck_1041_ == 0)
{
v___x_1035_ = v_x_1029_;
v_isShared_1036_ = v_isSharedCheck_1041_;
goto v_resetjp_1034_;
}
else
{
lean_inc(v_stopPos_1033_);
lean_inc(v_startPos_1032_);
lean_inc(v_str_1031_);
lean_dec(v_x_1029_);
v___x_1035_ = lean_box(0);
v_isShared_1036_ = v_isSharedCheck_1041_;
goto v_resetjp_1034_;
}
v_resetjp_1034_:
{
lean_object* v_e_1037_; lean_object* v___x_1039_; 
v_e_1037_ = l_Substring_Raw_takeRightWhileAux(v_str_1031_, v_startPos_1032_, v_x_1030_, v_stopPos_1033_);
if (v_isShared_1036_ == 0)
{
lean_ctor_set(v___x_1035_, 2, v_e_1037_);
v___x_1039_ = v___x_1035_;
goto v_reusejp_1038_;
}
else
{
lean_object* v_reuseFailAlloc_1040_; 
v_reuseFailAlloc_1040_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1040_, 0, v_str_1031_);
lean_ctor_set(v_reuseFailAlloc_1040_, 1, v_startPos_1032_);
lean_ctor_set(v_reuseFailAlloc_1040_, 2, v_e_1037_);
v___x_1039_ = v_reuseFailAlloc_1040_;
goto v_reusejp_1038_;
}
v_reusejp_1038_:
{
return v___x_1039_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_trimLeft(lean_object* v_s_1043_){
_start:
{
lean_object* v_str_1044_; lean_object* v_startPos_1045_; lean_object* v_stopPos_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1055_; 
v_str_1044_ = lean_ctor_get(v_s_1043_, 0);
v_startPos_1045_ = lean_ctor_get(v_s_1043_, 1);
v_stopPos_1046_ = lean_ctor_get(v_s_1043_, 2);
v_isSharedCheck_1055_ = !lean_is_exclusive(v_s_1043_);
if (v_isSharedCheck_1055_ == 0)
{
v___x_1048_ = v_s_1043_;
v_isShared_1049_ = v_isSharedCheck_1055_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_stopPos_1046_);
lean_inc(v_startPos_1045_);
lean_inc(v_str_1044_);
lean_dec(v_s_1043_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1055_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1050_; lean_object* v_b_1051_; lean_object* v___x_1053_; 
v___x_1050_ = ((lean_object*)(l_Substring_Raw_trimLeft___closed__0));
v_b_1051_ = l_Substring_Raw_takeWhileAux(v_str_1044_, v_stopPos_1046_, v___x_1050_, v_startPos_1045_);
if (v_isShared_1049_ == 0)
{
lean_ctor_set(v___x_1048_, 1, v_b_1051_);
v___x_1053_ = v___x_1048_;
goto v_reusejp_1052_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v_str_1044_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v_b_1051_);
lean_ctor_set(v_reuseFailAlloc_1054_, 2, v_stopPos_1046_);
v___x_1053_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1052_;
}
v_reusejp_1052_:
{
return v___x_1053_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_trimRight(lean_object* v_s_1056_){
_start:
{
lean_object* v_str_1057_; lean_object* v_startPos_1058_; lean_object* v_stopPos_1059_; lean_object* v___x_1061_; uint8_t v_isShared_1062_; uint8_t v_isSharedCheck_1068_; 
v_str_1057_ = lean_ctor_get(v_s_1056_, 0);
v_startPos_1058_ = lean_ctor_get(v_s_1056_, 1);
v_stopPos_1059_ = lean_ctor_get(v_s_1056_, 2);
v_isSharedCheck_1068_ = !lean_is_exclusive(v_s_1056_);
if (v_isSharedCheck_1068_ == 0)
{
v___x_1061_ = v_s_1056_;
v_isShared_1062_ = v_isSharedCheck_1068_;
goto v_resetjp_1060_;
}
else
{
lean_inc(v_stopPos_1059_);
lean_inc(v_startPos_1058_);
lean_inc(v_str_1057_);
lean_dec(v_s_1056_);
v___x_1061_ = lean_box(0);
v_isShared_1062_ = v_isSharedCheck_1068_;
goto v_resetjp_1060_;
}
v_resetjp_1060_:
{
lean_object* v___x_1063_; lean_object* v_e_1064_; lean_object* v___x_1066_; 
v___x_1063_ = ((lean_object*)(l_Substring_Raw_trimLeft___closed__0));
v_e_1064_ = l_Substring_Raw_takeRightWhileAux(v_str_1057_, v_startPos_1058_, v___x_1063_, v_stopPos_1059_);
if (v_isShared_1062_ == 0)
{
lean_ctor_set(v___x_1061_, 2, v_e_1064_);
v___x_1066_ = v___x_1061_;
goto v_reusejp_1065_;
}
else
{
lean_object* v_reuseFailAlloc_1067_; 
v_reuseFailAlloc_1067_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1067_, 0, v_str_1057_);
lean_ctor_set(v_reuseFailAlloc_1067_, 1, v_startPos_1058_);
lean_ctor_set(v_reuseFailAlloc_1067_, 2, v_e_1064_);
v___x_1066_ = v_reuseFailAlloc_1067_;
goto v_reusejp_1065_;
}
v_reusejp_1065_:
{
return v___x_1066_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_trim(lean_object* v_x_1069_){
_start:
{
lean_object* v_str_1070_; lean_object* v_startPos_1071_; lean_object* v_stopPos_1072_; lean_object* v___x_1074_; uint8_t v_isShared_1075_; uint8_t v_isSharedCheck_1082_; 
v_str_1070_ = lean_ctor_get(v_x_1069_, 0);
v_startPos_1071_ = lean_ctor_get(v_x_1069_, 1);
v_stopPos_1072_ = lean_ctor_get(v_x_1069_, 2);
v_isSharedCheck_1082_ = !lean_is_exclusive(v_x_1069_);
if (v_isSharedCheck_1082_ == 0)
{
v___x_1074_ = v_x_1069_;
v_isShared_1075_ = v_isSharedCheck_1082_;
goto v_resetjp_1073_;
}
else
{
lean_inc(v_stopPos_1072_);
lean_inc(v_startPos_1071_);
lean_inc(v_str_1070_);
lean_dec(v_x_1069_);
v___x_1074_ = lean_box(0);
v_isShared_1075_ = v_isSharedCheck_1082_;
goto v_resetjp_1073_;
}
v_resetjp_1073_:
{
lean_object* v___x_1076_; lean_object* v_b_1077_; lean_object* v_e_1078_; lean_object* v___x_1080_; 
v___x_1076_ = ((lean_object*)(l_Substring_Raw_trimLeft___closed__0));
v_b_1077_ = l_Substring_Raw_takeWhileAux(v_str_1070_, v_stopPos_1072_, v___x_1076_, v_startPos_1071_);
v_e_1078_ = l_Substring_Raw_takeRightWhileAux(v_str_1070_, v_b_1077_, v___x_1076_, v_stopPos_1072_);
if (v_isShared_1075_ == 0)
{
lean_ctor_set(v___x_1074_, 2, v_e_1078_);
lean_ctor_set(v___x_1074_, 1, v_b_1077_);
v___x_1080_ = v___x_1074_;
goto v_reusejp_1079_;
}
else
{
lean_object* v_reuseFailAlloc_1081_; 
v_reuseFailAlloc_1081_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1081_, 0, v_str_1070_);
lean_ctor_set(v_reuseFailAlloc_1081_, 1, v_b_1077_);
lean_ctor_set(v_reuseFailAlloc_1081_, 2, v_e_1078_);
v___x_1080_ = v_reuseFailAlloc_1081_;
goto v_reusejp_1079_;
}
v_reusejp_1079_:
{
return v___x_1080_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___lam__0(lean_object* v___y_1083_, uint8_t v___x_1084_, uint8_t v___x_1085_, lean_object* v_it_1086_, lean_object* v_acc_1087_, lean_object* v_hP_1088_, lean_object* v_recur_1089_){
_start:
{
lean_object* v_str_1090_; lean_object* v_startInclusive_1091_; lean_object* v_endExclusive_1092_; lean_object* v___x_1093_; uint8_t v_decide_1094_; 
v_str_1090_ = lean_ctor_get(v___y_1083_, 0);
v_startInclusive_1091_ = lean_ctor_get(v___y_1083_, 1);
v_endExclusive_1092_ = lean_ctor_get(v___y_1083_, 2);
v___x_1093_ = lean_nat_sub(v_endExclusive_1092_, v_startInclusive_1091_);
v_decide_1094_ = lean_nat_dec_eq(v_it_1086_, v___x_1093_);
lean_dec(v___x_1093_);
if (v_decide_1094_ == 0)
{
lean_object* v_snd_1095_; lean_object* v_snd_1096_; lean_object* v_fst_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1157_; 
v_snd_1095_ = lean_ctor_get(v_acc_1087_, 1);
lean_inc(v_snd_1095_);
v_snd_1096_ = lean_ctor_get(v_snd_1095_, 1);
lean_inc(v_snd_1096_);
v_fst_1097_ = lean_ctor_get(v_acc_1087_, 0);
v_isSharedCheck_1157_ = !lean_is_exclusive(v_acc_1087_);
if (v_isSharedCheck_1157_ == 0)
{
lean_object* v_unused_1158_; 
v_unused_1158_ = lean_ctor_get(v_acc_1087_, 1);
lean_dec(v_unused_1158_);
v___x_1099_ = v_acc_1087_;
v_isShared_1100_ = v_isSharedCheck_1157_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_fst_1097_);
lean_dec(v_acc_1087_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1157_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v_fst_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1155_; 
v_fst_1101_ = lean_ctor_get(v_snd_1095_, 0);
v_isSharedCheck_1155_ = !lean_is_exclusive(v_snd_1095_);
if (v_isSharedCheck_1155_ == 0)
{
lean_object* v_unused_1156_; 
v_unused_1156_ = lean_ctor_get(v_snd_1095_, 1);
lean_dec(v_unused_1156_);
v___x_1103_ = v_snd_1095_;
v_isShared_1104_ = v_isSharedCheck_1155_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_fst_1101_);
lean_dec(v_snd_1095_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1155_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v_snd_1105_; lean_object* v___x_1107_; uint8_t v_isShared_1108_; uint8_t v_isSharedCheck_1153_; 
v_snd_1105_ = lean_ctor_get(v_snd_1096_, 1);
v_isSharedCheck_1153_ = !lean_is_exclusive(v_snd_1096_);
if (v_isSharedCheck_1153_ == 0)
{
lean_object* v_unused_1154_; 
v_unused_1154_ = lean_ctor_get(v_snd_1096_, 0);
lean_dec(v_unused_1154_);
v___x_1107_ = v_snd_1096_;
v_isShared_1108_ = v_isSharedCheck_1153_;
goto v_resetjp_1106_;
}
else
{
lean_inc(v_snd_1105_);
lean_dec(v_snd_1096_);
v___x_1107_ = lean_box(0);
v_isShared_1108_ = v_isSharedCheck_1153_;
goto v_resetjp_1106_;
}
v_resetjp_1106_:
{
lean_object* v___x_1109_; uint32_t v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; uint8_t v___y_1114_; uint8_t v___y_1115_; uint8_t v___y_1133_; uint8_t v___y_1134_; uint8_t v___y_1139_; uint8_t v___y_1140_; uint8_t v___y_1145_; uint32_t v___x_1149_; uint8_t v___x_1150_; 
v___x_1109_ = lean_nat_add(v_startInclusive_1091_, v_it_1086_);
v___x_1110_ = lean_string_utf8_get_fast(v_str_1090_, v___x_1109_);
v___x_1111_ = lean_string_utf8_next_fast(v_str_1090_, v___x_1109_);
lean_dec(v___x_1109_);
v___x_1112_ = lean_nat_sub(v___x_1111_, v_startInclusive_1091_);
v___x_1149_ = 48;
v___x_1150_ = lean_uint32_dec_le(v___x_1149_, v___x_1110_);
if (v___x_1150_ == 0)
{
v___y_1145_ = v___x_1150_;
goto v___jp_1144_;
}
else
{
uint32_t v___x_1151_; uint8_t v___x_1152_; 
v___x_1151_ = 57;
v___x_1152_ = lean_uint32_dec_le(v___x_1110_, v___x_1151_);
v___y_1145_ = v___x_1152_;
goto v___jp_1144_;
}
v___jp_1113_:
{
uint32_t v___x_1116_; uint8_t v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1121_; 
v___x_1116_ = 95;
v___x_1117_ = lean_uint32_dec_eq(v___x_1110_, v___x_1116_);
v___x_1118_ = lean_box(v___y_1114_);
v___x_1119_ = lean_box(v___y_1115_);
if (v_isShared_1108_ == 0)
{
lean_ctor_set(v___x_1107_, 1, v___x_1119_);
lean_ctor_set(v___x_1107_, 0, v___x_1118_);
v___x_1121_ = v___x_1107_;
goto v_reusejp_1120_;
}
else
{
lean_object* v_reuseFailAlloc_1131_; 
v_reuseFailAlloc_1131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1131_, 0, v___x_1118_);
lean_ctor_set(v_reuseFailAlloc_1131_, 1, v___x_1119_);
v___x_1121_ = v_reuseFailAlloc_1131_;
goto v_reusejp_1120_;
}
v_reusejp_1120_:
{
lean_object* v___x_1122_; lean_object* v___x_1124_; 
v___x_1122_ = lean_box(v___x_1117_);
if (v_isShared_1104_ == 0)
{
lean_ctor_set(v___x_1103_, 1, v___x_1121_);
lean_ctor_set(v___x_1103_, 0, v___x_1122_);
v___x_1124_ = v___x_1103_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1130_; 
v_reuseFailAlloc_1130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1130_, 0, v___x_1122_);
lean_ctor_set(v_reuseFailAlloc_1130_, 1, v___x_1121_);
v___x_1124_ = v_reuseFailAlloc_1130_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
lean_object* v___x_1125_; lean_object* v___x_1127_; 
v___x_1125_ = lean_box(v___x_1084_);
if (v_isShared_1100_ == 0)
{
lean_ctor_set(v___x_1099_, 1, v___x_1124_);
lean_ctor_set(v___x_1099_, 0, v___x_1125_);
v___x_1127_ = v___x_1099_;
goto v_reusejp_1126_;
}
else
{
lean_object* v_reuseFailAlloc_1129_; 
v_reuseFailAlloc_1129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1129_, 0, v___x_1125_);
lean_ctor_set(v_reuseFailAlloc_1129_, 1, v___x_1124_);
v___x_1127_ = v_reuseFailAlloc_1129_;
goto v_reusejp_1126_;
}
v_reusejp_1126_:
{
lean_object* v___x_1128_; 
v___x_1128_ = lean_apply_4(v_recur_1089_, v___x_1112_, v___x_1127_, lean_box(0), lean_box(0));
return v___x_1128_;
}
}
}
}
v___jp_1132_:
{
uint8_t v___x_1135_; 
v___x_1135_ = lean_unbox(v_fst_1101_);
lean_dec(v_fst_1101_);
if (v___x_1135_ == 0)
{
v___y_1114_ = v___y_1133_;
v___y_1115_ = v___y_1134_;
goto v___jp_1113_;
}
else
{
uint32_t v___x_1136_; uint8_t v___x_1137_; 
v___x_1136_ = 95;
v___x_1137_ = lean_uint32_dec_eq(v___x_1110_, v___x_1136_);
if (v___x_1137_ == 0)
{
v___y_1114_ = v___y_1133_;
v___y_1115_ = v___y_1134_;
goto v___jp_1113_;
}
else
{
v___y_1114_ = v___y_1133_;
v___y_1115_ = v___x_1084_;
goto v___jp_1113_;
}
}
}
v___jp_1138_:
{
uint8_t v___x_1141_; 
v___x_1141_ = lean_unbox(v_fst_1097_);
lean_dec(v_fst_1097_);
if (v___x_1141_ == 0)
{
v___y_1133_ = v___y_1139_;
v___y_1134_ = v___y_1140_;
goto v___jp_1132_;
}
else
{
uint32_t v___x_1142_; uint8_t v___x_1143_; 
v___x_1142_ = 95;
v___x_1143_ = lean_uint32_dec_eq(v___x_1110_, v___x_1142_);
if (v___x_1143_ == 0)
{
v___y_1133_ = v___y_1139_;
v___y_1134_ = v___y_1140_;
goto v___jp_1132_;
}
else
{
lean_dec(v_fst_1101_);
v___y_1114_ = v___y_1139_;
v___y_1115_ = v___x_1084_;
goto v___jp_1113_;
}
}
}
v___jp_1144_:
{
uint8_t v___x_1146_; 
v___x_1146_ = lean_unbox(v_snd_1105_);
lean_dec(v_snd_1105_);
if (v___x_1146_ == 0)
{
lean_dec(v_fst_1101_);
lean_dec(v_fst_1097_);
v___y_1114_ = v___y_1145_;
v___y_1115_ = v___x_1084_;
goto v___jp_1113_;
}
else
{
if (v___y_1145_ == 0)
{
uint32_t v___x_1147_; uint8_t v___x_1148_; 
v___x_1147_ = 95;
v___x_1148_ = lean_uint32_dec_eq(v___x_1110_, v___x_1147_);
if (v___x_1148_ == 0)
{
lean_dec(v_fst_1101_);
lean_dec(v_fst_1097_);
v___y_1114_ = v___y_1145_;
v___y_1115_ = v___x_1084_;
goto v___jp_1113_;
}
else
{
v___y_1139_ = v___y_1145_;
v___y_1140_ = v___x_1148_;
goto v___jp_1138_;
}
}
else
{
v___y_1139_ = v___y_1145_;
v___y_1140_ = v___x_1085_;
goto v___jp_1138_;
}
}
}
}
}
}
}
else
{
lean_dec_ref(v_recur_1089_);
return v_acc_1087_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___lam__0___boxed(lean_object* v___y_1159_, lean_object* v___x_1160_, lean_object* v___x_1161_, lean_object* v_it_1162_, lean_object* v_acc_1163_, lean_object* v_hP_1164_, lean_object* v_recur_1165_){
_start:
{
uint8_t v___x_790__boxed_1166_; uint8_t v___x_791__boxed_1167_; lean_object* v_res_1168_; 
v___x_790__boxed_1166_ = lean_unbox(v___x_1160_);
v___x_791__boxed_1167_ = lean_unbox(v___x_1161_);
v_res_1168_ = l_Substring_Raw_isNat___lam__0(v___y_1159_, v___x_790__boxed_1166_, v___x_791__boxed_1167_, v_it_1162_, v_acc_1163_, v_hP_1164_, v_recur_1165_);
lean_dec(v_it_1162_);
lean_dec_ref(v___y_1159_);
return v_res_1168_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_isNat(lean_object* v_s_1169_){
_start:
{
lean_object* v_str_1170_; lean_object* v_startPos_1171_; lean_object* v_stopPos_1172_; lean_object* v___x_1174_; uint8_t v_isShared_1175_; uint8_t v_isSharedCheck_1210_; 
v_str_1170_ = lean_ctor_get(v_s_1169_, 0);
v_startPos_1171_ = lean_ctor_get(v_s_1169_, 1);
v_stopPos_1172_ = lean_ctor_get(v_s_1169_, 2);
v_isSharedCheck_1210_ = !lean_is_exclusive(v_s_1169_);
if (v_isSharedCheck_1210_ == 0)
{
v___x_1174_ = v_s_1169_;
v_isShared_1175_ = v_isSharedCheck_1210_;
goto v_resetjp_1173_;
}
else
{
lean_inc(v_stopPos_1172_);
lean_inc(v_startPos_1171_);
lean_inc(v_str_1170_);
lean_dec(v_s_1169_);
v___x_1174_ = lean_box(0);
v_isShared_1175_ = v_isSharedCheck_1210_;
goto v_resetjp_1173_;
}
v_resetjp_1173_:
{
lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1176_ = lean_nat_sub(v_stopPos_1172_, v_startPos_1171_);
v___x_1177_ = lean_unsigned_to_nat(0u);
v___x_1178_ = lean_nat_dec_eq(v___x_1176_, v___x_1177_);
lean_dec(v___x_1176_);
if (v___x_1178_ == 0)
{
uint8_t v___x_1179_; lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v___x_1183_; lean_object* v___x_1184_; lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___y_1188_; lean_object* v___x_1199_; uint8_t v___x_1203_; 
v___x_1179_ = 1;
v___x_1180_ = lean_box(v___x_1178_);
v___x_1181_ = lean_box(v___x_1179_);
v___x_1182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1182_, 0, v___x_1180_);
lean_ctor_set(v___x_1182_, 1, v___x_1181_);
v___x_1183_ = lean_box(v___x_1178_);
v___x_1184_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1184_, 0, v___x_1183_);
lean_ctor_set(v___x_1184_, 1, v___x_1182_);
v___x_1185_ = lean_box(v___x_1179_);
v___x_1186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1186_, 0, v___x_1185_);
lean_ctor_set(v___x_1186_, 1, v___x_1184_);
v___x_1199_ = l_String_instInhabitedSlice;
v___x_1203_ = lean_string_is_valid_pos(v_str_1170_, v_startPos_1171_);
if (v___x_1203_ == 0)
{
lean_del_object(v___x_1174_);
lean_dec(v_stopPos_1172_);
lean_dec(v_startPos_1171_);
lean_dec_ref(v_str_1170_);
goto v___jp_1200_;
}
else
{
uint8_t v___x_1204_; 
v___x_1204_ = lean_string_is_valid_pos(v_str_1170_, v_stopPos_1172_);
if (v___x_1204_ == 0)
{
lean_del_object(v___x_1174_);
lean_dec(v_stopPos_1172_);
lean_dec(v_startPos_1171_);
lean_dec_ref(v_str_1170_);
goto v___jp_1200_;
}
else
{
uint8_t v___x_1205_; 
v___x_1205_ = lean_nat_dec_le(v_startPos_1171_, v_stopPos_1172_);
if (v___x_1205_ == 0)
{
lean_del_object(v___x_1174_);
lean_dec(v_stopPos_1172_);
lean_dec(v_startPos_1171_);
lean_dec_ref(v_str_1170_);
goto v___jp_1200_;
}
else
{
lean_object* v___x_1207_; 
if (v_isShared_1175_ == 0)
{
v___x_1207_ = v___x_1174_;
goto v_reusejp_1206_;
}
else
{
lean_object* v_reuseFailAlloc_1208_; 
v_reuseFailAlloc_1208_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1208_, 0, v_str_1170_);
lean_ctor_set(v_reuseFailAlloc_1208_, 1, v_startPos_1171_);
lean_ctor_set(v_reuseFailAlloc_1208_, 2, v_stopPos_1172_);
v___x_1207_ = v_reuseFailAlloc_1208_;
goto v_reusejp_1206_;
}
v_reusejp_1206_:
{
v___y_1188_ = v___x_1207_;
goto v___jp_1187_;
}
}
}
}
v___jp_1187_:
{
lean_object* v___x_1189_; lean_object* v___x_1190_; lean_object* v___f_1191_; lean_object* v___x_1192_; lean_object* v_snd_1193_; lean_object* v_snd_1194_; lean_object* v_snd_1195_; uint8_t v___x_1196_; 
v___x_1189_ = lean_box(v___x_1178_);
v___x_1190_ = lean_box(v___x_1179_);
v___f_1191_ = lean_alloc_closure((void*)(l_Substring_Raw_isNat___lam__0___boxed), 7, 3);
lean_closure_set(v___f_1191_, 0, v___y_1188_);
lean_closure_set(v___f_1191_, 1, v___x_1189_);
lean_closure_set(v___f_1191_, 2, v___x_1190_);
v___x_1192_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_1191_, v___x_1177_, v___x_1186_, lean_box(0));
v_snd_1193_ = lean_ctor_get(v___x_1192_, 1);
lean_inc(v_snd_1193_);
lean_dec(v___x_1192_);
v_snd_1194_ = lean_ctor_get(v_snd_1193_, 1);
lean_inc(v_snd_1194_);
lean_dec(v_snd_1193_);
v_snd_1195_ = lean_ctor_get(v_snd_1194_, 1);
v___x_1196_ = lean_unbox(v_snd_1195_);
if (v___x_1196_ == 0)
{
lean_dec(v_snd_1194_);
return v___x_1178_;
}
else
{
lean_object* v_fst_1197_; uint8_t v___x_1198_; 
v_fst_1197_ = lean_ctor_get(v_snd_1194_, 0);
lean_inc(v_fst_1197_);
lean_dec(v_snd_1194_);
v___x_1198_ = lean_unbox(v_fst_1197_);
lean_dec(v_fst_1197_);
return v___x_1198_;
}
}
v___jp_1200_:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; 
v___x_1201_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_1202_ = l_panic___redArg(v___x_1199_, v___x_1201_);
v___y_1188_ = v___x_1202_;
goto v___jp_1187_;
}
}
else
{
uint8_t v___x_1209_; 
lean_del_object(v___x_1174_);
lean_dec(v_stopPos_1172_);
lean_dec(v_startPos_1171_);
lean_dec_ref(v_str_1170_);
v___x_1209_ = 0;
return v___x_1209_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_isNat___boxed(lean_object* v_s_1211_){
_start:
{
uint8_t v_res_1212_; lean_object* v_r_1213_; 
v_res_1212_ = l_Substring_Raw_isNat(v_s_1211_);
v_r_1213_ = lean_box(v_res_1212_);
return v_r_1213_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(lean_object* v___y_1214_, lean_object* v_a_1215_, lean_object* v_b_1216_){
_start:
{
lean_object* v_str_1217_; lean_object* v_startInclusive_1218_; lean_object* v_endExclusive_1219_; lean_object* v___x_1220_; uint8_t v_decide_1221_; 
v_str_1217_ = lean_ctor_get(v___y_1214_, 0);
v_startInclusive_1218_ = lean_ctor_get(v___y_1214_, 1);
v_endExclusive_1219_ = lean_ctor_get(v___y_1214_, 2);
v___x_1220_ = lean_nat_sub(v_endExclusive_1219_, v_startInclusive_1218_);
v_decide_1221_ = lean_nat_dec_eq(v_a_1215_, v___x_1220_);
lean_dec(v___x_1220_);
if (v_decide_1221_ == 0)
{
lean_object* v___x_1222_; uint32_t v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; uint32_t v___x_1226_; uint8_t v___x_1227_; 
v___x_1222_ = lean_nat_add(v_startInclusive_1218_, v_a_1215_);
lean_dec(v_a_1215_);
v___x_1223_ = lean_string_utf8_get_fast(v_str_1217_, v___x_1222_);
v___x_1224_ = lean_string_utf8_next_fast(v_str_1217_, v___x_1222_);
lean_dec(v___x_1222_);
v___x_1225_ = lean_nat_sub(v___x_1224_, v_startInclusive_1218_);
v___x_1226_ = 95;
v___x_1227_ = lean_uint32_dec_eq(v___x_1223_, v___x_1226_);
if (v___x_1227_ == 0)
{
lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; 
v___x_1228_ = lean_unsigned_to_nat(10u);
v___x_1229_ = lean_nat_mul(v_b_1216_, v___x_1228_);
lean_dec(v_b_1216_);
v___x_1230_ = lean_uint32_to_nat(v___x_1223_);
v___x_1231_ = lean_unsigned_to_nat(48u);
v___x_1232_ = lean_nat_sub(v___x_1230_, v___x_1231_);
lean_dec(v___x_1230_);
v___x_1233_ = lean_nat_add(v___x_1229_, v___x_1232_);
lean_dec(v___x_1232_);
lean_dec(v___x_1229_);
v_a_1215_ = v___x_1225_;
v_b_1216_ = v___x_1233_;
goto _start;
}
else
{
v_a_1215_ = v___x_1225_;
goto _start;
}
}
else
{
lean_dec(v_a_1215_);
return v_b_1216_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg___boxed(lean_object* v___y_1236_, lean_object* v_a_1237_, lean_object* v_b_1238_){
_start:
{
lean_object* v_res_1239_; 
v_res_1239_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(v___y_1236_, v_a_1237_, v_b_1238_);
lean_dec_ref(v___y_1236_);
return v_res_1239_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(lean_object* v___x_1240_, lean_object* v___y_1241_, lean_object* v_a_1242_, lean_object* v_b_1243_){
_start:
{
lean_object* v_str_1244_; lean_object* v_startInclusive_1245_; lean_object* v_endExclusive_1246_; lean_object* v___x_1247_; uint8_t v_decide_1248_; 
v_str_1244_ = lean_ctor_get(v___y_1241_, 0);
v_startInclusive_1245_ = lean_ctor_get(v___y_1241_, 1);
v_endExclusive_1246_ = lean_ctor_get(v___y_1241_, 2);
v___x_1247_ = lean_nat_sub(v_endExclusive_1246_, v_startInclusive_1245_);
v_decide_1248_ = lean_nat_dec_eq(v_a_1242_, v___x_1247_);
lean_dec(v___x_1247_);
if (v_decide_1248_ == 0)
{
lean_object* v_snd_1249_; lean_object* v_snd_1250_; lean_object* v_fst_1251_; lean_object* v___x_1253_; uint8_t v_isShared_1254_; uint8_t v_isSharedCheck_1314_; 
v_snd_1249_ = lean_ctor_get(v_b_1243_, 1);
lean_inc(v_snd_1249_);
v_snd_1250_ = lean_ctor_get(v_snd_1249_, 1);
lean_inc(v_snd_1250_);
v_fst_1251_ = lean_ctor_get(v_b_1243_, 0);
v_isSharedCheck_1314_ = !lean_is_exclusive(v_b_1243_);
if (v_isSharedCheck_1314_ == 0)
{
lean_object* v_unused_1315_; 
v_unused_1315_ = lean_ctor_get(v_b_1243_, 1);
lean_dec(v_unused_1315_);
v___x_1253_ = v_b_1243_;
v_isShared_1254_ = v_isSharedCheck_1314_;
goto v_resetjp_1252_;
}
else
{
lean_inc(v_fst_1251_);
lean_dec(v_b_1243_);
v___x_1253_ = lean_box(0);
v_isShared_1254_ = v_isSharedCheck_1314_;
goto v_resetjp_1252_;
}
v_resetjp_1252_:
{
lean_object* v_fst_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1312_; 
v_fst_1255_ = lean_ctor_get(v_snd_1249_, 0);
v_isSharedCheck_1312_ = !lean_is_exclusive(v_snd_1249_);
if (v_isSharedCheck_1312_ == 0)
{
lean_object* v_unused_1313_; 
v_unused_1313_ = lean_ctor_get(v_snd_1249_, 1);
lean_dec(v_unused_1313_);
v___x_1257_ = v_snd_1249_;
v_isShared_1258_ = v_isSharedCheck_1312_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_fst_1255_);
lean_dec(v_snd_1249_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1312_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v_snd_1259_; lean_object* v___x_1261_; uint8_t v_isShared_1262_; uint8_t v_isSharedCheck_1310_; 
v_snd_1259_ = lean_ctor_get(v_snd_1250_, 1);
v_isSharedCheck_1310_ = !lean_is_exclusive(v_snd_1250_);
if (v_isSharedCheck_1310_ == 0)
{
lean_object* v_unused_1311_; 
v_unused_1311_ = lean_ctor_get(v_snd_1250_, 0);
lean_dec(v_unused_1311_);
v___x_1261_ = v_snd_1250_;
v_isShared_1262_ = v_isSharedCheck_1310_;
goto v_resetjp_1260_;
}
else
{
lean_inc(v_snd_1259_);
lean_dec(v_snd_1250_);
v___x_1261_ = lean_box(0);
v_isShared_1262_ = v_isSharedCheck_1310_;
goto v_resetjp_1260_;
}
v_resetjp_1260_:
{
lean_object* v___x_1263_; uint8_t v___x_1264_; uint8_t v___x_1265_; lean_object* v___x_1266_; uint32_t v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; uint8_t v___y_1271_; uint8_t v___y_1272_; uint8_t v___y_1290_; uint8_t v___y_1291_; uint8_t v___y_1296_; uint8_t v___y_1297_; uint8_t v___y_1302_; uint32_t v___x_1306_; uint8_t v___x_1307_; 
v___x_1263_ = lean_unsigned_to_nat(0u);
v___x_1264_ = lean_nat_dec_eq(v___x_1240_, v___x_1263_);
v___x_1265_ = 1;
v___x_1266_ = lean_nat_add(v_startInclusive_1245_, v_a_1242_);
lean_dec(v_a_1242_);
v___x_1267_ = lean_string_utf8_get_fast(v_str_1244_, v___x_1266_);
v___x_1268_ = lean_string_utf8_next_fast(v_str_1244_, v___x_1266_);
lean_dec(v___x_1266_);
v___x_1269_ = lean_nat_sub(v___x_1268_, v_startInclusive_1245_);
v___x_1306_ = 48;
v___x_1307_ = lean_uint32_dec_le(v___x_1306_, v___x_1267_);
if (v___x_1307_ == 0)
{
v___y_1302_ = v___x_1307_;
goto v___jp_1301_;
}
else
{
uint32_t v___x_1308_; uint8_t v___x_1309_; 
v___x_1308_ = 57;
v___x_1309_ = lean_uint32_dec_le(v___x_1267_, v___x_1308_);
v___y_1302_ = v___x_1309_;
goto v___jp_1301_;
}
v___jp_1270_:
{
uint32_t v___x_1273_; uint8_t v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; lean_object* v___x_1278_; 
v___x_1273_ = 95;
v___x_1274_ = lean_uint32_dec_eq(v___x_1267_, v___x_1273_);
v___x_1275_ = lean_box(v___y_1271_);
v___x_1276_ = lean_box(v___y_1272_);
if (v_isShared_1262_ == 0)
{
lean_ctor_set(v___x_1261_, 1, v___x_1276_);
lean_ctor_set(v___x_1261_, 0, v___x_1275_);
v___x_1278_ = v___x_1261_;
goto v_reusejp_1277_;
}
else
{
lean_object* v_reuseFailAlloc_1288_; 
v_reuseFailAlloc_1288_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1288_, 0, v___x_1275_);
lean_ctor_set(v_reuseFailAlloc_1288_, 1, v___x_1276_);
v___x_1278_ = v_reuseFailAlloc_1288_;
goto v_reusejp_1277_;
}
v_reusejp_1277_:
{
lean_object* v___x_1279_; lean_object* v___x_1281_; 
v___x_1279_ = lean_box(v___x_1274_);
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v___x_1278_);
lean_ctor_set(v___x_1257_, 0, v___x_1279_);
v___x_1281_ = v___x_1257_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1287_; 
v_reuseFailAlloc_1287_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1287_, 0, v___x_1279_);
lean_ctor_set(v_reuseFailAlloc_1287_, 1, v___x_1278_);
v___x_1281_ = v_reuseFailAlloc_1287_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
lean_object* v___x_1282_; lean_object* v___x_1284_; 
v___x_1282_ = lean_box(v___x_1264_);
if (v_isShared_1254_ == 0)
{
lean_ctor_set(v___x_1253_, 1, v___x_1281_);
lean_ctor_set(v___x_1253_, 0, v___x_1282_);
v___x_1284_ = v___x_1253_;
goto v_reusejp_1283_;
}
else
{
lean_object* v_reuseFailAlloc_1286_; 
v_reuseFailAlloc_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1286_, 0, v___x_1282_);
lean_ctor_set(v_reuseFailAlloc_1286_, 1, v___x_1281_);
v___x_1284_ = v_reuseFailAlloc_1286_;
goto v_reusejp_1283_;
}
v_reusejp_1283_:
{
v_a_1242_ = v___x_1269_;
v_b_1243_ = v___x_1284_;
goto _start;
}
}
}
}
v___jp_1289_:
{
uint8_t v___x_1292_; 
v___x_1292_ = lean_unbox(v_fst_1255_);
lean_dec(v_fst_1255_);
if (v___x_1292_ == 0)
{
v___y_1271_ = v___y_1290_;
v___y_1272_ = v___y_1291_;
goto v___jp_1270_;
}
else
{
uint32_t v___x_1293_; uint8_t v___x_1294_; 
v___x_1293_ = 95;
v___x_1294_ = lean_uint32_dec_eq(v___x_1267_, v___x_1293_);
if (v___x_1294_ == 0)
{
v___y_1271_ = v___y_1290_;
v___y_1272_ = v___y_1291_;
goto v___jp_1270_;
}
else
{
v___y_1271_ = v___y_1290_;
v___y_1272_ = v___x_1264_;
goto v___jp_1270_;
}
}
}
v___jp_1295_:
{
uint8_t v___x_1298_; 
v___x_1298_ = lean_unbox(v_fst_1251_);
lean_dec(v_fst_1251_);
if (v___x_1298_ == 0)
{
v___y_1290_ = v___y_1296_;
v___y_1291_ = v___y_1297_;
goto v___jp_1289_;
}
else
{
uint32_t v___x_1299_; uint8_t v___x_1300_; 
v___x_1299_ = 95;
v___x_1300_ = lean_uint32_dec_eq(v___x_1267_, v___x_1299_);
if (v___x_1300_ == 0)
{
v___y_1290_ = v___y_1296_;
v___y_1291_ = v___y_1297_;
goto v___jp_1289_;
}
else
{
lean_dec(v_fst_1255_);
v___y_1271_ = v___y_1296_;
v___y_1272_ = v___x_1264_;
goto v___jp_1270_;
}
}
}
v___jp_1301_:
{
uint8_t v___x_1303_; 
v___x_1303_ = lean_unbox(v_snd_1259_);
lean_dec(v_snd_1259_);
if (v___x_1303_ == 0)
{
lean_dec(v_fst_1255_);
lean_dec(v_fst_1251_);
v___y_1271_ = v___y_1302_;
v___y_1272_ = v___x_1264_;
goto v___jp_1270_;
}
else
{
if (v___y_1302_ == 0)
{
uint32_t v___x_1304_; uint8_t v___x_1305_; 
v___x_1304_ = 95;
v___x_1305_ = lean_uint32_dec_eq(v___x_1267_, v___x_1304_);
if (v___x_1305_ == 0)
{
lean_dec(v_fst_1255_);
lean_dec(v_fst_1251_);
v___y_1271_ = v___y_1302_;
v___y_1272_ = v___x_1264_;
goto v___jp_1270_;
}
else
{
v___y_1296_ = v___y_1302_;
v___y_1297_ = v___x_1305_;
goto v___jp_1295_;
}
}
else
{
v___y_1296_ = v___y_1302_;
v___y_1297_ = v___x_1265_;
goto v___jp_1295_;
}
}
}
}
}
}
}
else
{
lean_dec(v_a_1242_);
return v_b_1243_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg___boxed(lean_object* v___x_1316_, lean_object* v___y_1317_, lean_object* v_a_1318_, lean_object* v_b_1319_){
_start:
{
lean_object* v_res_1320_; 
v_res_1320_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(v___x_1316_, v___y_1317_, v_a_1318_, v_b_1319_);
lean_dec_ref(v___y_1317_);
lean_dec(v___x_1316_);
return v_res_1320_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_toNat_x3f(lean_object* v_s_1321_){
_start:
{
lean_object* v_str_1322_; lean_object* v_startPos_1323_; lean_object* v_stopPos_1324_; lean_object* v___x_1326_; uint8_t v_isShared_1327_; uint8_t v_isSharedCheck_1371_; 
v_str_1322_ = lean_ctor_get(v_s_1321_, 0);
v_startPos_1323_ = lean_ctor_get(v_s_1321_, 1);
v_stopPos_1324_ = lean_ctor_get(v_s_1321_, 2);
v_isSharedCheck_1371_ = !lean_is_exclusive(v_s_1321_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1326_ = v_s_1321_;
v_isShared_1327_ = v_isSharedCheck_1371_;
goto v_resetjp_1325_;
}
else
{
lean_inc(v_stopPos_1324_);
lean_inc(v_startPos_1323_);
lean_inc(v_str_1322_);
lean_dec(v_s_1321_);
v___x_1326_ = lean_box(0);
v_isShared_1327_ = v_isSharedCheck_1371_;
goto v_resetjp_1325_;
}
v_resetjp_1325_:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___y_1331_; uint8_t v___x_1337_; 
v___x_1328_ = lean_nat_sub(v_stopPos_1324_, v_startPos_1323_);
v___x_1329_ = lean_unsigned_to_nat(0u);
v___x_1337_ = lean_nat_dec_eq(v___x_1328_, v___x_1329_);
if (v___x_1337_ == 0)
{
uint8_t v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___y_1347_; uint8_t v___x_1366_; 
v___x_1338_ = 1;
v___x_1339_ = lean_box(v___x_1337_);
v___x_1340_ = lean_box(v___x_1338_);
v___x_1341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1341_, 0, v___x_1339_);
lean_ctor_set(v___x_1341_, 1, v___x_1340_);
v___x_1342_ = lean_box(v___x_1337_);
v___x_1343_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1343_, 0, v___x_1342_);
lean_ctor_set(v___x_1343_, 1, v___x_1341_);
v___x_1344_ = lean_box(v___x_1338_);
v___x_1345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1345_, 0, v___x_1344_);
lean_ctor_set(v___x_1345_, 1, v___x_1343_);
v___x_1366_ = lean_string_is_valid_pos(v_str_1322_, v_startPos_1323_);
if (v___x_1366_ == 0)
{
goto v___jp_1363_;
}
else
{
uint8_t v___x_1367_; 
v___x_1367_ = lean_string_is_valid_pos(v_str_1322_, v_stopPos_1324_);
if (v___x_1367_ == 0)
{
goto v___jp_1363_;
}
else
{
uint8_t v___x_1368_; 
v___x_1368_ = lean_nat_dec_le(v_startPos_1323_, v_stopPos_1324_);
if (v___x_1368_ == 0)
{
goto v___jp_1363_;
}
else
{
lean_object* v___x_1369_; 
lean_inc(v_stopPos_1324_);
lean_inc(v_startPos_1323_);
lean_inc_ref(v_str_1322_);
v___x_1369_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1369_, 0, v_str_1322_);
lean_ctor_set(v___x_1369_, 1, v_startPos_1323_);
lean_ctor_set(v___x_1369_, 2, v_stopPos_1324_);
v___y_1347_ = v___x_1369_;
goto v___jp_1346_;
}
}
}
v___jp_1346_:
{
lean_object* v___x_1348_; lean_object* v_snd_1349_; lean_object* v_snd_1350_; lean_object* v_snd_1351_; uint8_t v___x_1352_; 
v___x_1348_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(v___x_1328_, v___y_1347_, v___x_1329_, v___x_1345_);
lean_dec_ref(v___y_1347_);
lean_dec(v___x_1328_);
v_snd_1349_ = lean_ctor_get(v___x_1348_, 1);
lean_inc(v_snd_1349_);
lean_dec_ref(v___x_1348_);
v_snd_1350_ = lean_ctor_get(v_snd_1349_, 1);
lean_inc(v_snd_1350_);
lean_dec(v_snd_1349_);
v_snd_1351_ = lean_ctor_get(v_snd_1350_, 1);
v___x_1352_ = lean_unbox(v_snd_1351_);
if (v___x_1352_ == 0)
{
lean_object* v___x_1353_; 
lean_dec(v_snd_1350_);
lean_del_object(v___x_1326_);
lean_dec(v_stopPos_1324_);
lean_dec(v_startPos_1323_);
lean_dec_ref(v_str_1322_);
v___x_1353_ = lean_box(0);
return v___x_1353_;
}
else
{
lean_object* v_fst_1354_; uint8_t v___x_1355_; 
v_fst_1354_ = lean_ctor_get(v_snd_1350_, 0);
lean_inc(v_fst_1354_);
lean_dec(v_snd_1350_);
v___x_1355_ = lean_unbox(v_fst_1354_);
lean_dec(v_fst_1354_);
if (v___x_1355_ == 0)
{
lean_object* v___x_1356_; 
lean_del_object(v___x_1326_);
lean_dec(v_stopPos_1324_);
lean_dec(v_startPos_1323_);
lean_dec_ref(v_str_1322_);
v___x_1356_ = lean_box(0);
return v___x_1356_;
}
else
{
uint8_t v___x_1357_; 
v___x_1357_ = lean_string_is_valid_pos(v_str_1322_, v_startPos_1323_);
if (v___x_1357_ == 0)
{
lean_del_object(v___x_1326_);
lean_dec(v_stopPos_1324_);
lean_dec(v_startPos_1323_);
lean_dec_ref(v_str_1322_);
goto v___jp_1334_;
}
else
{
uint8_t v___x_1358_; 
v___x_1358_ = lean_string_is_valid_pos(v_str_1322_, v_stopPos_1324_);
if (v___x_1358_ == 0)
{
lean_del_object(v___x_1326_);
lean_dec(v_stopPos_1324_);
lean_dec(v_startPos_1323_);
lean_dec_ref(v_str_1322_);
goto v___jp_1334_;
}
else
{
uint8_t v___x_1359_; 
v___x_1359_ = lean_nat_dec_le(v_startPos_1323_, v_stopPos_1324_);
if (v___x_1359_ == 0)
{
lean_del_object(v___x_1326_);
lean_dec(v_stopPos_1324_);
lean_dec(v_startPos_1323_);
lean_dec_ref(v_str_1322_);
goto v___jp_1334_;
}
else
{
lean_object* v___x_1361_; 
if (v_isShared_1327_ == 0)
{
v___x_1361_ = v___x_1326_;
goto v_reusejp_1360_;
}
else
{
lean_object* v_reuseFailAlloc_1362_; 
v_reuseFailAlloc_1362_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1362_, 0, v_str_1322_);
lean_ctor_set(v_reuseFailAlloc_1362_, 1, v_startPos_1323_);
lean_ctor_set(v_reuseFailAlloc_1362_, 2, v_stopPos_1324_);
v___x_1361_ = v_reuseFailAlloc_1362_;
goto v_reusejp_1360_;
}
v_reusejp_1360_:
{
v___y_1331_ = v___x_1361_;
goto v___jp_1330_;
}
}
}
}
}
}
}
v___jp_1363_:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; 
v___x_1364_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_1365_ = l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(v___x_1364_);
v___y_1347_ = v___x_1365_;
goto v___jp_1346_;
}
}
else
{
lean_object* v___x_1370_; 
lean_dec(v___x_1328_);
lean_del_object(v___x_1326_);
lean_dec(v_stopPos_1324_);
lean_dec(v_startPos_1323_);
lean_dec_ref(v_str_1322_);
v___x_1370_ = lean_box(0);
return v___x_1370_;
}
v___jp_1330_:
{
lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1332_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(v___y_1331_, v___x_1329_, v___x_1329_);
lean_dec_ref(v___y_1331_);
v___x_1333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1333_, 0, v___x_1332_);
return v___x_1333_;
}
v___jp_1334_:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = lean_obj_once(&l_Substring_Raw_foldl___redArg___closed__3, &l_Substring_Raw_foldl___redArg___closed__3_once, _init_l_Substring_Raw_foldl___redArg___closed__3);
v___x_1336_ = l_panic___at___00Substring_Raw_Internal_allImpl_spec__1(v___x_1335_);
v___y_1331_ = v___x_1336_;
goto v___jp_1330_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0(lean_object* v___x_1372_, lean_object* v___y_1373_, lean_object* v_inst_1374_, lean_object* v_R_1375_, lean_object* v_a_1376_, lean_object* v_b_1377_, lean_object* v_c_1378_){
_start:
{
lean_object* v___x_1379_; 
v___x_1379_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___redArg(v___x_1372_, v___y_1373_, v_a_1376_, v_b_1377_);
return v___x_1379_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0___boxed(lean_object* v___x_1380_, lean_object* v___y_1381_, lean_object* v_inst_1382_, lean_object* v_R_1383_, lean_object* v_a_1384_, lean_object* v_b_1385_, lean_object* v_c_1386_){
_start:
{
lean_object* v_res_1387_; 
v_res_1387_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__0(v___x_1380_, v___y_1381_, v_inst_1382_, v_R_1383_, v_a_1384_, v_b_1385_, v_c_1386_);
lean_dec_ref(v___y_1381_);
lean_dec(v___x_1380_);
return v_res_1387_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1(lean_object* v___y_1388_, lean_object* v_inst_1389_, lean_object* v_R_1390_, lean_object* v_a_1391_, lean_object* v_b_1392_, lean_object* v_c_1393_){
_start:
{
lean_object* v___x_1394_; 
v___x_1394_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___redArg(v___y_1388_, v_a_1391_, v_b_1392_);
return v___x_1394_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1___boxed(lean_object* v___y_1395_, lean_object* v_inst_1396_, lean_object* v_R_1397_, lean_object* v_a_1398_, lean_object* v_b_1399_, lean_object* v_c_1400_){
_start:
{
lean_object* v_res_1401_; 
v_res_1401_ = l_WellFounded_opaqueFix_u2083___at___00Substring_Raw_toNat_x3f_spec__1(v___y_1395_, v_inst_1396_, v_R_1397_, v_a_1398_, v_b_1399_, v_c_1400_);
lean_dec_ref(v___y_1395_);
return v_res_1401_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_repair(lean_object* v_x_1402_){
_start:
{
lean_object* v_str_1403_; lean_object* v_startPos_1404_; lean_object* v_stopPos_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1421_; 
v_str_1403_ = lean_ctor_get(v_x_1402_, 0);
v_startPos_1404_ = lean_ctor_get(v_x_1402_, 1);
v_stopPos_1405_ = lean_ctor_get(v_x_1402_, 2);
v_isSharedCheck_1421_ = !lean_is_exclusive(v_x_1402_);
if (v_isSharedCheck_1421_ == 0)
{
v___x_1407_ = v_x_1402_;
v_isShared_1408_ = v_isSharedCheck_1421_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_stopPos_1405_);
lean_inc(v_startPos_1404_);
lean_inc(v_str_1403_);
lean_dec(v_x_1402_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1421_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___y_1410_; uint8_t v___x_1419_; 
v___x_1419_ = lean_string_is_valid_pos(v_str_1403_, v_startPos_1404_);
if (v___x_1419_ == 0)
{
lean_object* v___x_1420_; 
lean_dec(v_startPos_1404_);
v___x_1420_ = lean_string_utf8_byte_size(v_str_1403_);
v___y_1410_ = v___x_1420_;
goto v___jp_1409_;
}
else
{
v___y_1410_ = v_startPos_1404_;
goto v___jp_1409_;
}
v___jp_1409_:
{
uint8_t v___x_1411_; 
v___x_1411_ = lean_string_is_valid_pos(v_str_1403_, v_stopPos_1405_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; lean_object* v___x_1414_; 
lean_dec(v_stopPos_1405_);
v___x_1412_ = lean_string_utf8_byte_size(v_str_1403_);
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 2, v___x_1412_);
lean_ctor_set(v___x_1407_, 1, v___y_1410_);
v___x_1414_ = v___x_1407_;
goto v_reusejp_1413_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v_str_1403_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v___y_1410_);
lean_ctor_set(v_reuseFailAlloc_1415_, 2, v___x_1412_);
v___x_1414_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1413_;
}
v_reusejp_1413_:
{
return v___x_1414_;
}
}
else
{
lean_object* v___x_1417_; 
if (v_isShared_1408_ == 0)
{
lean_ctor_set(v___x_1407_, 1, v___y_1410_);
v___x_1417_ = v___x_1407_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_str_1403_);
lean_ctor_set(v_reuseFailAlloc_1418_, 1, v___y_1410_);
lean_ctor_set(v_reuseFailAlloc_1418_, 2, v_stopPos_1405_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
}
}
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_beq(lean_object* v_ss1_1422_, lean_object* v_ss2_1423_){
_start:
{
lean_object* v_ss1_1424_; lean_object* v_str_1425_; lean_object* v_startPos_1426_; lean_object* v_stopPos_1427_; lean_object* v_ss2_1428_; lean_object* v_str_1429_; lean_object* v_startPos_1430_; lean_object* v_stopPos_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; uint8_t v___x_1434_; 
v_ss1_1424_ = l_Substring_Raw_repair(v_ss1_1422_);
v_str_1425_ = lean_ctor_get(v_ss1_1424_, 0);
lean_inc_ref(v_str_1425_);
v_startPos_1426_ = lean_ctor_get(v_ss1_1424_, 1);
lean_inc(v_startPos_1426_);
v_stopPos_1427_ = lean_ctor_get(v_ss1_1424_, 2);
lean_inc(v_stopPos_1427_);
lean_dec_ref(v_ss1_1424_);
v_ss2_1428_ = l_Substring_Raw_repair(v_ss2_1423_);
v_str_1429_ = lean_ctor_get(v_ss2_1428_, 0);
lean_inc_ref(v_str_1429_);
v_startPos_1430_ = lean_ctor_get(v_ss2_1428_, 1);
lean_inc(v_startPos_1430_);
v_stopPos_1431_ = lean_ctor_get(v_ss2_1428_, 2);
lean_inc(v_stopPos_1431_);
lean_dec_ref(v_ss2_1428_);
v___x_1432_ = lean_nat_sub(v_stopPos_1427_, v_startPos_1426_);
lean_dec(v_stopPos_1427_);
v___x_1433_ = lean_nat_sub(v_stopPos_1431_, v_startPos_1430_);
lean_dec(v_stopPos_1431_);
v___x_1434_ = lean_nat_dec_eq(v___x_1432_, v___x_1433_);
lean_dec(v___x_1433_);
if (v___x_1434_ == 0)
{
lean_dec(v___x_1432_);
lean_dec(v_startPos_1430_);
lean_dec_ref(v_str_1429_);
lean_dec(v_startPos_1426_);
lean_dec_ref(v_str_1425_);
return v___x_1434_;
}
else
{
uint8_t v___x_1435_; 
v___x_1435_ = l_String_Pos_Raw_substrEq(v_str_1425_, v_startPos_1426_, v_str_1429_, v_startPos_1430_, v___x_1432_);
lean_dec(v___x_1432_);
lean_dec_ref(v_str_1429_);
lean_dec_ref(v_str_1425_);
return v___x_1435_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_beq___boxed(lean_object* v_ss1_1436_, lean_object* v_ss2_1437_){
_start:
{
uint8_t v_res_1438_; lean_object* v_r_1439_; 
v_res_1438_ = l_Substring_Raw_beq(v_ss1_1436_, v_ss2_1437_);
v_r_1439_ = lean_box(v_res_1438_);
return v_r_1439_;
}
}
LEAN_EXPORT uint8_t lean_substring_beq(lean_object* v_ss1_1440_, lean_object* v_ss2_1441_){
_start:
{
uint8_t v___x_1442_; 
v___x_1442_ = l_Substring_Raw_beq(v_ss1_1440_, v_ss2_1441_);
return v___x_1442_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_Internal_beqImpl___boxed(lean_object* v_ss1_1443_, lean_object* v_ss2_1444_){
_start:
{
uint8_t v_res_1445_; lean_object* v_r_1446_; 
v_res_1445_ = lean_substring_beq(v_ss1_1443_, v_ss2_1444_);
v_r_1446_ = lean_box(v_res_1445_);
return v_r_1446_;
}
}
LEAN_EXPORT uint8_t l_Substring_Raw_sameAs(lean_object* v_ss1_1449_, lean_object* v_ss2_1450_){
_start:
{
lean_object* v_startPos_1451_; lean_object* v_startPos_1452_; uint8_t v_decide_1453_; 
v_startPos_1451_ = lean_ctor_get(v_ss1_1449_, 1);
v_startPos_1452_ = lean_ctor_get(v_ss2_1450_, 1);
v_decide_1453_ = lean_nat_dec_eq(v_startPos_1451_, v_startPos_1452_);
if (v_decide_1453_ == 0)
{
lean_dec_ref(v_ss2_1450_);
lean_dec_ref(v_ss1_1449_);
return v_decide_1453_;
}
else
{
uint8_t v___x_1454_; 
v___x_1454_ = l_Substring_Raw_beq(v_ss1_1449_, v_ss2_1450_);
return v___x_1454_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_sameAs___boxed(lean_object* v_ss1_1455_, lean_object* v_ss2_1456_){
_start:
{
uint8_t v_res_1457_; lean_object* v_r_1458_; 
v_res_1457_ = l_Substring_Raw_sameAs(v_ss1_1455_, v_ss2_1456_);
v_r_1458_ = lean_box(v_res_1457_);
return v_r_1458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(lean_object* v_s_1459_, lean_object* v_t_1460_, lean_object* v_spos_1461_, lean_object* v_tpos_1462_){
_start:
{
lean_object* v_str_1463_; lean_object* v_stopPos_1464_; uint8_t v___x_1465_; 
v_str_1463_ = lean_ctor_get(v_s_1459_, 0);
v_stopPos_1464_ = lean_ctor_get(v_s_1459_, 2);
v___x_1465_ = lean_nat_dec_lt(v_spos_1461_, v_stopPos_1464_);
if (v___x_1465_ == 0)
{
lean_dec(v_tpos_1462_);
return v_spos_1461_;
}
else
{
lean_object* v_str_1466_; lean_object* v_stopPos_1467_; uint8_t v___x_1468_; 
v_str_1466_ = lean_ctor_get(v_t_1460_, 0);
v_stopPos_1467_ = lean_ctor_get(v_t_1460_, 2);
v___x_1468_ = lean_nat_dec_lt(v_tpos_1462_, v_stopPos_1467_);
if (v___x_1468_ == 0)
{
lean_dec(v_tpos_1462_);
return v_spos_1461_;
}
else
{
uint32_t v___x_1469_; uint32_t v___x_1470_; uint8_t v___x_1471_; 
v___x_1469_ = lean_string_utf8_get(v_str_1463_, v_spos_1461_);
v___x_1470_ = lean_string_utf8_get(v_str_1466_, v_tpos_1462_);
v___x_1471_ = lean_uint32_dec_eq(v___x_1469_, v___x_1470_);
if (v___x_1471_ == 0)
{
lean_dec(v_tpos_1462_);
return v_spos_1461_;
}
else
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = lean_string_utf8_next(v_str_1463_, v_spos_1461_);
lean_dec(v_spos_1461_);
v___x_1473_ = lean_string_utf8_next(v_str_1466_, v_tpos_1462_);
lean_dec(v_tpos_1462_);
v_spos_1461_ = v___x_1472_;
v_tpos_1462_ = v___x_1473_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop___boxed(lean_object* v_s_1475_, lean_object* v_t_1476_, lean_object* v_spos_1477_, lean_object* v_tpos_1478_){
_start:
{
lean_object* v_res_1479_; 
v_res_1479_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(v_s_1475_, v_t_1476_, v_spos_1477_, v_tpos_1478_);
lean_dec_ref(v_t_1476_);
lean_dec_ref(v_s_1475_);
return v_res_1479_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_commonPrefix(lean_object* v_s_1480_, lean_object* v_t_1481_){
_start:
{
lean_object* v_str_1482_; lean_object* v_startPos_1483_; lean_object* v_startPos_1484_; lean_object* v___x_1485_; lean_object* v___x_1487_; uint8_t v_isShared_1488_; uint8_t v_isSharedCheck_1492_; 
v_str_1482_ = lean_ctor_get(v_s_1480_, 0);
lean_inc_ref(v_str_1482_);
v_startPos_1483_ = lean_ctor_get(v_s_1480_, 1);
lean_inc_n(v_startPos_1483_, 2);
v_startPos_1484_ = lean_ctor_get(v_t_1481_, 1);
lean_inc(v_startPos_1484_);
v___x_1485_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonPrefix_loop(v_s_1480_, v_t_1481_, v_startPos_1483_, v_startPos_1484_);
lean_dec_ref(v_s_1480_);
v_isSharedCheck_1492_ = !lean_is_exclusive(v_t_1481_);
if (v_isSharedCheck_1492_ == 0)
{
lean_object* v_unused_1493_; lean_object* v_unused_1494_; lean_object* v_unused_1495_; 
v_unused_1493_ = lean_ctor_get(v_t_1481_, 2);
lean_dec(v_unused_1493_);
v_unused_1494_ = lean_ctor_get(v_t_1481_, 1);
lean_dec(v_unused_1494_);
v_unused_1495_ = lean_ctor_get(v_t_1481_, 0);
lean_dec(v_unused_1495_);
v___x_1487_ = v_t_1481_;
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
else
{
lean_dec(v_t_1481_);
v___x_1487_ = lean_box(0);
v_isShared_1488_ = v_isSharedCheck_1492_;
goto v_resetjp_1486_;
}
v_resetjp_1486_:
{
lean_object* v___x_1490_; 
if (v_isShared_1488_ == 0)
{
lean_ctor_set(v___x_1487_, 2, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v_startPos_1483_);
lean_ctor_set(v___x_1487_, 0, v_str_1482_);
v___x_1490_ = v___x_1487_;
goto v_reusejp_1489_;
}
else
{
lean_object* v_reuseFailAlloc_1491_; 
v_reuseFailAlloc_1491_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1491_, 0, v_str_1482_);
lean_ctor_set(v_reuseFailAlloc_1491_, 1, v_startPos_1483_);
lean_ctor_set(v_reuseFailAlloc_1491_, 2, v___x_1485_);
v___x_1490_ = v_reuseFailAlloc_1491_;
goto v_reusejp_1489_;
}
v_reusejp_1489_:
{
return v___x_1490_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(lean_object* v_s_1496_, lean_object* v_t_1497_, lean_object* v_spos_1498_, lean_object* v_tpos_1499_){
_start:
{
lean_object* v_str_1500_; lean_object* v_startPos_1501_; uint8_t v___x_1502_; 
v_str_1500_ = lean_ctor_get(v_s_1496_, 0);
v_startPos_1501_ = lean_ctor_get(v_s_1496_, 1);
v___x_1502_ = lean_nat_dec_lt(v_startPos_1501_, v_spos_1498_);
if (v___x_1502_ == 0)
{
lean_dec(v_tpos_1499_);
return v_spos_1498_;
}
else
{
lean_object* v_str_1503_; lean_object* v_startPos_1504_; uint8_t v___x_1505_; 
v_str_1503_ = lean_ctor_get(v_t_1497_, 0);
v_startPos_1504_ = lean_ctor_get(v_t_1497_, 1);
v___x_1505_ = lean_nat_dec_lt(v_startPos_1504_, v_tpos_1499_);
if (v___x_1505_ == 0)
{
lean_dec(v_tpos_1499_);
return v_spos_1498_;
}
else
{
lean_object* v_spos_x27_1506_; lean_object* v_tpos_x27_1507_; uint32_t v___x_1508_; uint32_t v___x_1509_; uint8_t v___x_1510_; 
v_spos_x27_1506_ = lean_string_utf8_prev(v_str_1500_, v_spos_1498_);
v_tpos_x27_1507_ = lean_string_utf8_prev(v_str_1503_, v_tpos_1499_);
lean_dec(v_tpos_1499_);
v___x_1508_ = lean_string_utf8_get(v_str_1500_, v_spos_x27_1506_);
v___x_1509_ = lean_string_utf8_get(v_str_1503_, v_tpos_x27_1507_);
v___x_1510_ = lean_uint32_dec_eq(v___x_1508_, v___x_1509_);
if (v___x_1510_ == 0)
{
lean_dec(v_tpos_x27_1507_);
lean_dec(v_spos_x27_1506_);
return v_spos_1498_;
}
else
{
lean_dec(v_spos_1498_);
v_spos_1498_ = v_spos_x27_1506_;
v_tpos_1499_ = v_tpos_x27_1507_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop___boxed(lean_object* v_s_1512_, lean_object* v_t_1513_, lean_object* v_spos_1514_, lean_object* v_tpos_1515_){
_start:
{
lean_object* v_res_1516_; 
v_res_1516_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(v_s_1512_, v_t_1513_, v_spos_1514_, v_tpos_1515_);
lean_dec_ref(v_t_1513_);
lean_dec_ref(v_s_1512_);
return v_res_1516_;
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_commonSuffix(lean_object* v_s_1517_, lean_object* v_t_1518_){
_start:
{
lean_object* v_str_1519_; lean_object* v_stopPos_1520_; lean_object* v_stopPos_1521_; lean_object* v___x_1522_; lean_object* v___x_1524_; uint8_t v_isShared_1525_; uint8_t v_isSharedCheck_1529_; 
v_str_1519_ = lean_ctor_get(v_s_1517_, 0);
lean_inc_ref(v_str_1519_);
v_stopPos_1520_ = lean_ctor_get(v_s_1517_, 2);
lean_inc_n(v_stopPos_1520_, 2);
v_stopPos_1521_ = lean_ctor_get(v_t_1518_, 2);
lean_inc(v_stopPos_1521_);
v___x_1522_ = l___private_Init_Data_String_Substring_0__Substring_Raw_commonSuffix_loop(v_s_1517_, v_t_1518_, v_stopPos_1520_, v_stopPos_1521_);
lean_dec_ref(v_s_1517_);
v_isSharedCheck_1529_ = !lean_is_exclusive(v_t_1518_);
if (v_isSharedCheck_1529_ == 0)
{
lean_object* v_unused_1530_; lean_object* v_unused_1531_; lean_object* v_unused_1532_; 
v_unused_1530_ = lean_ctor_get(v_t_1518_, 2);
lean_dec(v_unused_1530_);
v_unused_1531_ = lean_ctor_get(v_t_1518_, 1);
lean_dec(v_unused_1531_);
v_unused_1532_ = lean_ctor_get(v_t_1518_, 0);
lean_dec(v_unused_1532_);
v___x_1524_ = v_t_1518_;
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
else
{
lean_dec(v_t_1518_);
v___x_1524_ = lean_box(0);
v_isShared_1525_ = v_isSharedCheck_1529_;
goto v_resetjp_1523_;
}
v_resetjp_1523_:
{
lean_object* v___x_1527_; 
if (v_isShared_1525_ == 0)
{
lean_ctor_set(v___x_1524_, 2, v_stopPos_1520_);
lean_ctor_set(v___x_1524_, 1, v___x_1522_);
lean_ctor_set(v___x_1524_, 0, v_str_1519_);
v___x_1527_ = v___x_1524_;
goto v_reusejp_1526_;
}
else
{
lean_object* v_reuseFailAlloc_1528_; 
v_reuseFailAlloc_1528_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1528_, 0, v_str_1519_);
lean_ctor_set(v_reuseFailAlloc_1528_, 1, v___x_1522_);
lean_ctor_set(v_reuseFailAlloc_1528_, 2, v_stopPos_1520_);
v___x_1527_ = v_reuseFailAlloc_1528_;
goto v_reusejp_1526_;
}
v_reusejp_1526_:
{
return v___x_1527_;
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropPrefix_x3f(lean_object* v_s_1533_, lean_object* v_pre_1534_){
_start:
{
lean_object* v_t_1535_; lean_object* v_startPos_1536_; lean_object* v_stopPos_1537_; lean_object* v_startPos_1538_; lean_object* v_stopPos_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; uint8_t v___x_1542_; 
lean_inc_ref(v_pre_1534_);
lean_inc_ref(v_s_1533_);
v_t_1535_ = l_Substring_Raw_commonPrefix(v_s_1533_, v_pre_1534_);
v_startPos_1536_ = lean_ctor_get(v_t_1535_, 1);
lean_inc(v_startPos_1536_);
v_stopPos_1537_ = lean_ctor_get(v_t_1535_, 2);
lean_inc(v_stopPos_1537_);
lean_dec_ref(v_t_1535_);
v_startPos_1538_ = lean_ctor_get(v_pre_1534_, 1);
lean_inc(v_startPos_1538_);
v_stopPos_1539_ = lean_ctor_get(v_pre_1534_, 2);
lean_inc(v_stopPos_1539_);
lean_dec_ref(v_pre_1534_);
v___x_1540_ = lean_nat_sub(v_stopPos_1537_, v_startPos_1536_);
lean_dec(v_startPos_1536_);
v___x_1541_ = lean_nat_sub(v_stopPos_1539_, v_startPos_1538_);
lean_dec(v_startPos_1538_);
lean_dec(v_stopPos_1539_);
v___x_1542_ = lean_nat_dec_eq(v___x_1540_, v___x_1541_);
lean_dec(v___x_1541_);
lean_dec(v___x_1540_);
if (v___x_1542_ == 0)
{
lean_object* v___x_1543_; 
lean_dec(v_stopPos_1537_);
lean_dec_ref(v_s_1533_);
v___x_1543_ = lean_box(0);
return v___x_1543_;
}
else
{
lean_object* v_str_1544_; lean_object* v_stopPos_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1553_; 
v_str_1544_ = lean_ctor_get(v_s_1533_, 0);
v_stopPos_1545_ = lean_ctor_get(v_s_1533_, 2);
v_isSharedCheck_1553_ = !lean_is_exclusive(v_s_1533_);
if (v_isSharedCheck_1553_ == 0)
{
lean_object* v_unused_1554_; 
v_unused_1554_ = lean_ctor_get(v_s_1533_, 1);
lean_dec(v_unused_1554_);
v___x_1547_ = v_s_1533_;
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_stopPos_1545_);
lean_inc(v_str_1544_);
lean_dec(v_s_1533_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1553_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1550_; 
if (v_isShared_1548_ == 0)
{
lean_ctor_set(v___x_1547_, 1, v_stopPos_1537_);
v___x_1550_ = v___x_1547_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_str_1544_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_stopPos_1537_);
lean_ctor_set(v_reuseFailAlloc_1552_, 2, v_stopPos_1545_);
v___x_1550_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
lean_object* v___x_1551_; 
v___x_1551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1551_, 0, v___x_1550_);
return v___x_1551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_Raw_dropSuffix_x3f(lean_object* v_s_1555_, lean_object* v_suff_1556_){
_start:
{
lean_object* v_t_1557_; lean_object* v_startPos_1558_; lean_object* v_stopPos_1559_; lean_object* v_startPos_1560_; lean_object* v_stopPos_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; uint8_t v___x_1564_; 
lean_inc_ref(v_suff_1556_);
lean_inc_ref(v_s_1555_);
v_t_1557_ = l_Substring_Raw_commonSuffix(v_s_1555_, v_suff_1556_);
v_startPos_1558_ = lean_ctor_get(v_t_1557_, 1);
lean_inc(v_startPos_1558_);
v_stopPos_1559_ = lean_ctor_get(v_t_1557_, 2);
lean_inc(v_stopPos_1559_);
lean_dec_ref(v_t_1557_);
v_startPos_1560_ = lean_ctor_get(v_suff_1556_, 1);
lean_inc(v_startPos_1560_);
v_stopPos_1561_ = lean_ctor_get(v_suff_1556_, 2);
lean_inc(v_stopPos_1561_);
lean_dec_ref(v_suff_1556_);
v___x_1562_ = lean_nat_sub(v_stopPos_1559_, v_startPos_1558_);
lean_dec(v_stopPos_1559_);
v___x_1563_ = lean_nat_sub(v_stopPos_1561_, v_startPos_1560_);
lean_dec(v_startPos_1560_);
lean_dec(v_stopPos_1561_);
v___x_1564_ = lean_nat_dec_eq(v___x_1562_, v___x_1563_);
lean_dec(v___x_1563_);
lean_dec(v___x_1562_);
if (v___x_1564_ == 0)
{
lean_object* v___x_1565_; 
lean_dec(v_startPos_1558_);
lean_dec_ref(v_s_1555_);
v___x_1565_ = lean_box(0);
return v___x_1565_;
}
else
{
lean_object* v_str_1566_; lean_object* v_startPos_1567_; lean_object* v___x_1569_; uint8_t v_isShared_1570_; uint8_t v_isSharedCheck_1575_; 
v_str_1566_ = lean_ctor_get(v_s_1555_, 0);
v_startPos_1567_ = lean_ctor_get(v_s_1555_, 1);
v_isSharedCheck_1575_ = !lean_is_exclusive(v_s_1555_);
if (v_isSharedCheck_1575_ == 0)
{
lean_object* v_unused_1576_; 
v_unused_1576_ = lean_ctor_get(v_s_1555_, 2);
lean_dec(v_unused_1576_);
v___x_1569_ = v_s_1555_;
v_isShared_1570_ = v_isSharedCheck_1575_;
goto v_resetjp_1568_;
}
else
{
lean_inc(v_startPos_1567_);
lean_inc(v_str_1566_);
lean_dec(v_s_1555_);
v___x_1569_ = lean_box(0);
v_isShared_1570_ = v_isSharedCheck_1575_;
goto v_resetjp_1568_;
}
v_resetjp_1568_:
{
lean_object* v___x_1572_; 
if (v_isShared_1570_ == 0)
{
lean_ctor_set(v___x_1569_, 2, v_startPos_1558_);
v___x_1572_ = v___x_1569_;
goto v_reusejp_1571_;
}
else
{
lean_object* v_reuseFailAlloc_1574_; 
v_reuseFailAlloc_1574_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1574_, 0, v_str_1566_);
lean_ctor_set(v_reuseFailAlloc_1574_, 1, v_startPos_1567_);
lean_ctor_set(v_reuseFailAlloc_1574_, 2, v_startPos_1558_);
v___x_1572_ = v_reuseFailAlloc_1574_;
goto v_reusejp_1571_;
}
v_reusejp_1571_:
{
lean_object* v___x_1573_; 
v___x_1573_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1573_, 0, v___x_1572_);
return v___x_1573_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Substring_bsize(lean_object* v_a_1577_){
_start:
{
lean_object* v_startPos_1578_; lean_object* v_stopPos_1579_; lean_object* v___x_1580_; 
v_startPos_1578_ = lean_ctor_get(v_a_1577_, 1);
v_stopPos_1579_ = lean_ctor_get(v_a_1577_, 2);
v___x_1580_ = lean_nat_sub(v_stopPos_1579_, v_startPos_1578_);
return v___x_1580_;
}
}
LEAN_EXPORT lean_object* l_Substring_bsize___boxed(lean_object* v_a_1581_){
_start:
{
lean_object* v_res_1582_; 
v_res_1582_ = l_Substring_bsize(v_a_1581_);
lean_dec_ref(v_a_1581_);
return v_res_1582_;
}
}
LEAN_EXPORT lean_object* l_Substring_toString(lean_object* v_a_1583_){
_start:
{
lean_object* v_str_1584_; lean_object* v_startPos_1585_; lean_object* v_stopPos_1586_; lean_object* v___x_1587_; 
v_str_1584_ = lean_ctor_get(v_a_1583_, 0);
v_startPos_1585_ = lean_ctor_get(v_a_1583_, 1);
v_stopPos_1586_ = lean_ctor_get(v_a_1583_, 2);
v___x_1587_ = lean_string_utf8_extract(v_str_1584_, v_startPos_1585_, v_stopPos_1586_);
return v___x_1587_;
}
}
LEAN_EXPORT lean_object* l_Substring_toString___boxed(lean_object* v_a_1588_){
_start:
{
lean_object* v_res_1589_; 
v_res_1589_ = l_Substring_toString(v_a_1588_);
lean_dec_ref(v_a_1588_);
return v_res_1589_;
}
}
LEAN_EXPORT uint8_t l_Substring_isEmpty(lean_object* v_ss_1590_){
_start:
{
lean_object* v_startPos_1591_; lean_object* v_stopPos_1592_; lean_object* v___x_1593_; lean_object* v___x_1594_; uint8_t v___x_1595_; 
v_startPos_1591_ = lean_ctor_get(v_ss_1590_, 1);
v_stopPos_1592_ = lean_ctor_get(v_ss_1590_, 2);
v___x_1593_ = lean_nat_sub(v_stopPos_1592_, v_startPos_1591_);
v___x_1594_ = lean_unsigned_to_nat(0u);
v___x_1595_ = lean_nat_dec_eq(v___x_1593_, v___x_1594_);
lean_dec(v___x_1593_);
return v___x_1595_;
}
}
LEAN_EXPORT lean_object* l_Substring_isEmpty___boxed(lean_object* v_ss_1596_){
_start:
{
uint8_t v_res_1597_; lean_object* v_r_1598_; 
v_res_1597_ = l_Substring_isEmpty(v_ss_1596_);
lean_dec_ref(v_ss_1596_);
v_r_1598_ = lean_box(v_res_1597_);
return v_r_1598_;
}
}
LEAN_EXPORT lean_object* l_Substring_next(lean_object* v_a_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v_str_1601_; lean_object* v_startPos_1602_; lean_object* v_stopPos_1603_; lean_object* v_absP_1604_; uint8_t v_decide_1605_; 
v_str_1601_ = lean_ctor_get(v_a_1599_, 0);
v_startPos_1602_ = lean_ctor_get(v_a_1599_, 1);
v_stopPos_1603_ = lean_ctor_get(v_a_1599_, 2);
v_absP_1604_ = lean_nat_add(v_startPos_1602_, v_a_1600_);
v_decide_1605_ = lean_nat_dec_eq(v_absP_1604_, v_stopPos_1603_);
if (v_decide_1605_ == 0)
{
lean_object* v___x_1606_; lean_object* v___x_1607_; 
v___x_1606_ = lean_string_utf8_next(v_str_1601_, v_absP_1604_);
lean_dec(v_absP_1604_);
v___x_1607_ = lean_nat_sub(v___x_1606_, v_startPos_1602_);
lean_dec(v___x_1606_);
return v___x_1607_;
}
else
{
lean_dec(v_absP_1604_);
lean_inc(v_a_1600_);
return v_a_1600_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_next___boxed(lean_object* v_a_1608_, lean_object* v_a_1609_){
_start:
{
lean_object* v_res_1610_; 
v_res_1610_ = l_Substring_next(v_a_1608_, v_a_1609_);
lean_dec(v_a_1609_);
lean_dec_ref(v_a_1608_);
return v_res_1610_;
}
}
LEAN_EXPORT lean_object* l_Substring_prev(lean_object* v_a_1611_, lean_object* v_a_1612_){
_start:
{
lean_object* v_str_1613_; lean_object* v_startPos_1614_; lean_object* v_absP_1615_; uint8_t v_decide_1616_; 
v_str_1613_ = lean_ctor_get(v_a_1611_, 0);
v_startPos_1614_ = lean_ctor_get(v_a_1611_, 1);
v_absP_1615_ = lean_nat_add(v_startPos_1614_, v_a_1612_);
v_decide_1616_ = lean_nat_dec_eq(v_absP_1615_, v_startPos_1614_);
if (v_decide_1616_ == 0)
{
lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1617_ = lean_string_utf8_prev(v_str_1613_, v_absP_1615_);
lean_dec(v_absP_1615_);
v___x_1618_ = lean_nat_sub(v___x_1617_, v_startPos_1614_);
lean_dec(v___x_1617_);
return v___x_1618_;
}
else
{
lean_dec(v_absP_1615_);
lean_inc(v_a_1612_);
return v_a_1612_;
}
}
}
LEAN_EXPORT lean_object* l_Substring_prev___boxed(lean_object* v_a_1619_, lean_object* v_a_1620_){
_start:
{
lean_object* v_res_1621_; 
v_res_1621_ = l_Substring_prev(v_a_1619_, v_a_1620_);
lean_dec(v_a_1620_);
lean_dec_ref(v_a_1619_);
return v_res_1621_;
}
}
LEAN_EXPORT uint8_t l_Substring_atEnd(lean_object* v_a_1622_, lean_object* v_a_1623_){
_start:
{
lean_object* v_startPos_1624_; lean_object* v_stopPos_1625_; lean_object* v___x_1626_; uint8_t v_decide_1627_; 
v_startPos_1624_ = lean_ctor_get(v_a_1622_, 1);
v_stopPos_1625_ = lean_ctor_get(v_a_1622_, 2);
v___x_1626_ = lean_nat_add(v_startPos_1624_, v_a_1623_);
v_decide_1627_ = lean_nat_dec_eq(v___x_1626_, v_stopPos_1625_);
lean_dec(v___x_1626_);
return v_decide_1627_;
}
}
LEAN_EXPORT lean_object* l_Substring_atEnd___boxed(lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
uint8_t v_res_1630_; lean_object* v_r_1631_; 
v_res_1630_ = l_Substring_atEnd(v_a_1628_, v_a_1629_);
lean_dec(v_a_1629_);
lean_dec_ref(v_a_1628_);
v_r_1631_ = lean_box(v_res_1630_);
return v_r_1631_;
}
}
LEAN_EXPORT uint8_t l_Substring_beq(lean_object* v_ss1_1632_, lean_object* v_ss2_1633_){
_start:
{
uint8_t v___x_1634_; 
v___x_1634_ = l_Substring_Raw_beq(v_ss1_1632_, v_ss2_1633_);
return v___x_1634_;
}
}
LEAN_EXPORT lean_object* l_Substring_beq___boxed(lean_object* v_ss1_1635_, lean_object* v_ss2_1636_){
_start:
{
uint8_t v_res_1637_; lean_object* v_r_1638_; 
v_res_1637_ = l_Substring_beq(v_ss1_1635_, v_ss2_1636_);
v_r_1638_ = lean_box(v_res_1637_);
return v_r_1638_;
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
