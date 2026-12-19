// Lean compiler output
// Module: Init.Data.String.Pattern.String
// Imports: public import Init.Data.String.Pattern.Basic public import Init.Data.String.Pattern.Memcmp public import Init.Data.Vector.Basic public import Init.Data.String.FindPos import Init.Data.String.Termination import Init.Data.String.Lemmas.FindPos import Init.ByCases import Init.Data.Array.Lemmas import Init.Data.Option.Lemmas import Init.Omega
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_Slice_posGE___redArg(lean_object*, lean_object*);
lean_object* l_WellFounded_opaqueFix_u2083___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* l_String_Slice_Pos_remainingBytes(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_String_Slice_Pattern_ForwardSliceSearcher_buildTable___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable___closed__0 = (const lean_object*)&l_String_Slice_Pattern_ForwardSliceSearcher_buildTable___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___closed__0 = (const lean_object*)&l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg();
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___redArg();
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_iter___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_iter(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__Option_LT_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__Option_LT_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg();
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___boxed(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher(lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1(lean_object*);
LEAN_EXPORT uint8_t l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg(lean_object* v_pat_1_, uint8_t v_patByte_2_, lean_object* v_table_3_, lean_object* v_guess_4_){
_start:
{
lean_object* v_str_5_; lean_object* v_startInclusive_6_; lean_object* v___x_7_; uint8_t v___x_8_; uint8_t v___x_9_; 
v_str_5_ = lean_ctor_get(v_pat_1_, 0);
v_startInclusive_6_ = lean_ctor_get(v_pat_1_, 1);
v___x_7_ = lean_nat_add(v_startInclusive_6_, v_guess_4_);
v___x_8_ = lean_string_get_byte_fast(v_str_5_, v___x_7_);
v___x_9_ = lean_uint8_dec_eq(v___x_8_, v_patByte_2_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = lean_unsigned_to_nat(0u);
v___x_11_ = lean_nat_dec_eq(v_guess_4_, v___x_10_);
if (v___x_11_ == 0)
{
lean_object* v___x_12_; lean_object* v___x_13_; lean_object* v___x_14_; 
v___x_12_ = lean_unsigned_to_nat(1u);
v___x_13_ = lean_nat_sub(v_guess_4_, v___x_12_);
v___x_14_ = lean_array_fget_borrowed(v_table_3_, v___x_13_);
lean_dec(v___x_13_);
v_guess_4_ = v___x_14_;
goto _start;
}
else
{
return v___x_10_;
}
}
else
{
lean_object* v___x_16_; lean_object* v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(1u);
v___x_17_ = lean_nat_add(v_guess_4_, v___x_16_);
return v___x_17_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg___boxed(lean_object* v_pat_18_, lean_object* v_patByte_19_, lean_object* v_table_20_, lean_object* v_guess_21_){
_start:
{
uint8_t v_patByte_boxed_22_; lean_object* v_res_23_; 
v_patByte_boxed_22_ = lean_unbox(v_patByte_19_);
v_res_23_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg(v_pat_18_, v_patByte_boxed_22_, v_table_20_, v_guess_21_);
lean_dec(v_guess_21_);
lean_dec_ref(v_table_20_);
lean_dec_ref(v_pat_18_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance(lean_object* v_pat_24_, uint8_t v_patByte_25_, lean_object* v_table_26_, lean_object* v_ht_27_, lean_object* v_h_28_, lean_object* v_guess_29_, lean_object* v_hg_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg(v_pat_24_, v_patByte_25_, v_table_26_, v_guess_29_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___boxed(lean_object* v_pat_32_, lean_object* v_patByte_33_, lean_object* v_table_34_, lean_object* v_ht_35_, lean_object* v_h_36_, lean_object* v_guess_37_, lean_object* v_hg_38_){
_start:
{
uint8_t v_patByte_boxed_39_; lean_object* v_res_40_; 
v_patByte_boxed_39_ = lean_unbox(v_patByte_33_);
v_res_40_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance(v_pat_32_, v_patByte_boxed_39_, v_table_34_, v_ht_35_, v_h_36_, v_guess_37_, v_hg_38_);
lean_dec(v_guess_37_);
lean_dec_ref(v_table_34_);
lean_dec_ref(v_pat_32_);
return v_res_40_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg(lean_object* v_pat_41_, lean_object* v_table_42_){
_start:
{
lean_object* v_str_43_; lean_object* v_startInclusive_44_; lean_object* v_endExclusive_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_str_43_ = lean_ctor_get(v_pat_41_, 0);
v_startInclusive_44_ = lean_ctor_get(v_pat_41_, 1);
v_endExclusive_45_ = lean_ctor_get(v_pat_41_, 2);
v___x_46_ = lean_array_get_size(v_table_42_);
v___x_47_ = lean_nat_sub(v_endExclusive_45_, v_startInclusive_44_);
v___x_48_ = lean_nat_dec_lt(v___x_46_, v___x_47_);
lean_dec(v___x_47_);
if (v___x_48_ == 0)
{
return v_table_42_;
}
else
{
lean_object* v___x_49_; uint8_t v_patByte_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v_dist_54_; lean_object* v___x_55_; 
v___x_49_ = lean_nat_add(v_startInclusive_44_, v___x_46_);
v_patByte_50_ = lean_string_get_byte_fast(v_str_43_, v___x_49_);
v___x_51_ = lean_unsigned_to_nat(1u);
v___x_52_ = lean_nat_sub(v___x_46_, v___x_51_);
v___x_53_ = lean_array_fget_borrowed(v_table_42_, v___x_52_);
lean_dec(v___x_52_);
v_dist_54_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_computeDistance___redArg(v_pat_41_, v_patByte_50_, v_table_42_, v___x_53_);
v___x_55_ = lean_array_push(v_table_42_, v_dist_54_);
v_table_42_ = v___x_55_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg___boxed(lean_object* v_pat_57_, lean_object* v_table_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg(v_pat_57_, v_table_58_);
lean_dec_ref(v_pat_57_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go(lean_object* v_pat_60_, lean_object* v_table_61_, lean_object* v_ht_u2080_62_, lean_object* v_ht_63_, lean_object* v_h_64_){
_start:
{
lean_object* v___x_65_; 
v___x_65_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg(v_pat_60_, v_table_61_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___boxed(lean_object* v_pat_66_, lean_object* v_table_67_, lean_object* v_ht_u2080_68_, lean_object* v_ht_69_, lean_object* v_h_70_){
_start:
{
lean_object* v_res_71_; 
v_res_71_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go(v_pat_66_, v_table_67_, v_ht_u2080_68_, v_ht_69_, v_h_70_);
lean_dec_ref(v_pat_66_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(lean_object* v_pat_74_){
_start:
{
lean_object* v_startInclusive_75_; lean_object* v_endExclusive_76_; lean_object* v___x_77_; lean_object* v___x_78_; uint8_t v___x_79_; 
v_startInclusive_75_ = lean_ctor_get(v_pat_74_, 1);
v_endExclusive_76_ = lean_ctor_get(v_pat_74_, 2);
v___x_77_ = lean_nat_sub(v_endExclusive_76_, v_startInclusive_75_);
v___x_78_ = lean_unsigned_to_nat(0u);
v___x_79_ = lean_nat_dec_eq(v___x_77_, v___x_78_);
if (v___x_79_ == 0)
{
lean_object* v_arr_80_; lean_object* v_arr_x27_81_; lean_object* v___x_82_; 
v_arr_80_ = lean_mk_empty_array_with_capacity(v___x_77_);
lean_dec(v___x_77_);
v_arr_x27_81_ = lean_array_push(v_arr_80_, v___x_78_);
v___x_82_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_buildTable_go___redArg(v_pat_74_, v_arr_x27_81_);
return v___x_82_;
}
else
{
lean_object* v___x_83_; 
lean_dec(v___x_77_);
v___x_83_ = ((lean_object*)(l_String_Slice_Pattern_ForwardSliceSearcher_buildTable___closed__0));
return v___x_83_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_buildTable___boxed(lean_object* v_pat_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v_pat_84_);
lean_dec_ref(v_pat_84_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___redArg(lean_object* v_x_86_){
_start:
{
lean_object* v___x_87_; 
v___x_87_ = lean_obj_tag_nat(v_x_86_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___redArg___boxed(lean_object* v_x_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___redArg(v_x_88_);
lean_dec(v_x_88_);
return v_res_89_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl(lean_object* v_s_90_, lean_object* v_x_91_){
_start:
{
lean_object* v___x_92_; 
v___x_92_ = lean_obj_tag_nat(v_x_91_);
return v___x_92_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl___boxed(lean_object* v_s_93_, lean_object* v_x_94_){
_start:
{
lean_object* v_res_95_; 
v_res_95_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorIdx___impl(v_s_93_, v_x_94_);
lean_dec(v_x_94_);
lean_dec_ref(v_s_93_);
return v_res_95_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(lean_object* v_t_96_, lean_object* v_k_97_){
_start:
{
switch(lean_obj_tag(v_t_96_))
{
case 0:
{
lean_object* v_pos_98_; lean_object* v___x_99_; 
v_pos_98_ = lean_ctor_get(v_t_96_, 0);
lean_inc(v_pos_98_);
lean_dec_ref_known(v_t_96_, 1);
v___x_99_ = lean_apply_1(v_k_97_, v_pos_98_);
return v___x_99_;
}
case 1:
{
lean_object* v_pos_100_; lean_object* v___x_101_; 
v_pos_100_ = lean_ctor_get(v_t_96_, 0);
lean_inc(v_pos_100_);
lean_dec_ref_known(v_t_96_, 1);
v___x_101_ = lean_apply_2(v_k_97_, v_pos_100_, lean_box(0));
return v___x_101_;
}
case 2:
{
lean_object* v_needle_102_; lean_object* v_table_103_; lean_object* v_stackPos_104_; lean_object* v_needlePos_105_; lean_object* v___x_106_; 
v_needle_102_ = lean_ctor_get(v_t_96_, 0);
lean_inc_ref(v_needle_102_);
v_table_103_ = lean_ctor_get(v_t_96_, 1);
lean_inc_ref(v_table_103_);
v_stackPos_104_ = lean_ctor_get(v_t_96_, 2);
lean_inc(v_stackPos_104_);
v_needlePos_105_ = lean_ctor_get(v_t_96_, 3);
lean_inc(v_needlePos_105_);
lean_dec_ref_known(v_t_96_, 4);
v___x_106_ = lean_apply_6(v_k_97_, v_needle_102_, v_table_103_, lean_box(0), v_stackPos_104_, v_needlePos_105_, lean_box(0));
return v___x_106_;
}
default: 
{
return v_k_97_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim(lean_object* v_s_107_, lean_object* v_motive_108_, lean_object* v_ctorIdx_109_, lean_object* v_t_110_, lean_object* v_h_111_, lean_object* v_k_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_110_, v_k_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___boxed(lean_object* v_s_114_, lean_object* v_motive_115_, lean_object* v_ctorIdx_116_, lean_object* v_t_117_, lean_object* v_h_118_, lean_object* v_k_119_){
_start:
{
lean_object* v_res_120_; 
v_res_120_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim(v_s_114_, v_motive_115_, v_ctorIdx_116_, v_t_117_, v_h_118_, v_k_119_);
lean_dec(v_ctorIdx_116_);
lean_dec_ref(v_s_114_);
return v_res_120_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim___redArg(lean_object* v_t_121_, lean_object* v_emptyBefore_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_121_, v_emptyBefore_122_);
return v___x_123_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim(lean_object* v_s_124_, lean_object* v_motive_125_, lean_object* v_t_126_, lean_object* v_h_127_, lean_object* v_emptyBefore_128_){
_start:
{
lean_object* v___x_129_; 
v___x_129_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_126_, v_emptyBefore_128_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim___boxed(lean_object* v_s_130_, lean_object* v_motive_131_, lean_object* v_t_132_, lean_object* v_h_133_, lean_object* v_emptyBefore_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_String_Slice_Pattern_ForwardSliceSearcher_emptyBefore_elim(v_s_130_, v_motive_131_, v_t_132_, v_h_133_, v_emptyBefore_134_);
lean_dec_ref(v_s_130_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim___redArg(lean_object* v_t_136_, lean_object* v_emptyAt_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_136_, v_emptyAt_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim(lean_object* v_s_139_, lean_object* v_motive_140_, lean_object* v_t_141_, lean_object* v_h_142_, lean_object* v_emptyAt_143_){
_start:
{
lean_object* v___x_144_; 
v___x_144_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_141_, v_emptyAt_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim___boxed(lean_object* v_s_145_, lean_object* v_motive_146_, lean_object* v_t_147_, lean_object* v_h_148_, lean_object* v_emptyAt_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_String_Slice_Pattern_ForwardSliceSearcher_emptyAt_elim(v_s_145_, v_motive_146_, v_t_147_, v_h_148_, v_emptyAt_149_);
lean_dec_ref(v_s_145_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim___redArg(lean_object* v_t_151_, lean_object* v_proper_152_){
_start:
{
lean_object* v___x_153_; 
v___x_153_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_151_, v_proper_152_);
return v___x_153_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim(lean_object* v_s_154_, lean_object* v_motive_155_, lean_object* v_t_156_, lean_object* v_h_157_, lean_object* v_proper_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_156_, v_proper_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim___boxed(lean_object* v_s_160_, lean_object* v_motive_161_, lean_object* v_t_162_, lean_object* v_h_163_, lean_object* v_proper_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_String_Slice_Pattern_ForwardSliceSearcher_proper_elim(v_s_160_, v_motive_161_, v_t_162_, v_h_163_, v_proper_164_);
lean_dec_ref(v_s_160_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim___redArg(lean_object* v_t_166_, lean_object* v_atEnd_167_){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_166_, v_atEnd_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim(lean_object* v_s_169_, lean_object* v_motive_170_, lean_object* v_t_171_, lean_object* v_h_172_, lean_object* v_atEnd_173_){
_start:
{
lean_object* v___x_174_; 
v___x_174_ = l_String_Slice_Pattern_ForwardSliceSearcher_ctorElim___redArg(v_t_171_, v_atEnd_173_);
return v___x_174_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim___boxed(lean_object* v_s_175_, lean_object* v_motive_176_, lean_object* v_t_177_, lean_object* v_h_178_, lean_object* v_atEnd_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_String_Slice_Pattern_ForwardSliceSearcher_atEnd_elim(v_s_175_, v_motive_176_, v_t_177_, v_h_178_, v_atEnd_179_);
lean_dec_ref(v_s_175_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg(){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = ((lean_object*)(l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___closed__0));
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___boxed(lean_object* v___dummy_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg();
return v_res_186_;
}
}
static lean_object* _init_l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0(void){
_start:
{
lean_object* v___x_187_; 
v___x_187_ = l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg();
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default(lean_object* v_s_188_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = lean_obj_once(&l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0, &l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0_once, _init_l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___boxed(lean_object* v_s_190_){
_start:
{
lean_object* v_res_191_; 
v_res_191_ = l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default(v_s_190_);
lean_dec_ref(v_s_190_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___redArg(){
_start:
{
lean_object* v___x_193_; 
v___x_193_ = lean_obj_once(&l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0, &l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0_once, _init_l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0);
return v___x_193_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___redArg___boxed(lean_object* v___dummy_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___redArg();
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited(lean_object* v_a_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = lean_obj_once(&l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0, &l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0_once, _init_l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___closed__0);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited___boxed(lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited(v_a_198_);
lean_dec_ref(v_a_198_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_iter___redArg(lean_object* v_pat_200_){
_start:
{
lean_object* v_startInclusive_201_; lean_object* v_endExclusive_202_; lean_object* v___x_203_; lean_object* v___x_204_; uint8_t v___x_205_; 
v_startInclusive_201_ = lean_ctor_get(v_pat_200_, 1);
v_endExclusive_202_ = lean_ctor_get(v_pat_200_, 2);
v___x_203_ = lean_nat_sub(v_endExclusive_202_, v_startInclusive_201_);
v___x_204_ = lean_unsigned_to_nat(0u);
v___x_205_ = lean_nat_dec_eq(v___x_203_, v___x_204_);
lean_dec(v___x_203_);
if (v___x_205_ == 0)
{
lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_206_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v_pat_200_);
v___x_207_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_207_, 0, v_pat_200_);
lean_ctor_set(v___x_207_, 1, v___x_206_);
lean_ctor_set(v___x_207_, 2, v___x_204_);
lean_ctor_set(v___x_207_, 3, v___x_204_);
return v___x_207_;
}
else
{
lean_object* v___x_208_; 
lean_dec_ref(v_pat_200_);
v___x_208_ = ((lean_object*)(l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___closed__0));
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_iter(lean_object* v_pat_209_, lean_object* v_s_210_){
_start:
{
lean_object* v_startInclusive_211_; lean_object* v_endExclusive_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v___x_215_; 
v_startInclusive_211_ = lean_ctor_get(v_pat_209_, 1);
v_endExclusive_212_ = lean_ctor_get(v_pat_209_, 2);
v___x_213_ = lean_nat_sub(v_endExclusive_212_, v_startInclusive_211_);
v___x_214_ = lean_unsigned_to_nat(0u);
v___x_215_ = lean_nat_dec_eq(v___x_213_, v___x_214_);
lean_dec(v___x_213_);
if (v___x_215_ == 0)
{
lean_object* v___x_216_; lean_object* v___x_217_; 
v___x_216_ = l_String_Slice_Pattern_ForwardSliceSearcher_buildTable(v_pat_209_);
v___x_217_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v___x_217_, 0, v_pat_209_);
lean_ctor_set(v___x_217_, 1, v___x_216_);
lean_ctor_set(v___x_217_, 2, v___x_214_);
lean_ctor_set(v___x_217_, 3, v___x_214_);
return v___x_217_;
}
else
{
lean_object* v___x_218_; 
lean_dec_ref(v_pat_209_);
v___x_218_ = ((lean_object*)(l_String_Slice_Pattern_ForwardSliceSearcher_instInhabited_default___redArg___closed__0));
return v___x_218_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed(lean_object* v_pat_219_, lean_object* v_s_220_){
_start:
{
lean_object* v_res_221_; 
v_res_221_ = l_String_Slice_Pattern_ForwardSliceSearcher_iter(v_pat_219_, v_s_220_);
lean_dec_ref(v_s_220_);
return v_res_221_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0(lean_object* v_s_222_, lean_object* v_x_223_){
_start:
{
switch(lean_obj_tag(v_x_223_))
{
case 0:
{
lean_object* v_pos_224_; lean_object* v___x_226_; uint8_t v_isShared_227_; uint8_t v_isSharedCheck_239_; 
v_pos_224_ = lean_ctor_get(v_x_223_, 0);
v_isSharedCheck_239_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_239_ == 0)
{
v___x_226_ = v_x_223_;
v_isShared_227_ = v_isSharedCheck_239_;
goto v_resetjp_225_;
}
else
{
lean_inc(v_pos_224_);
lean_dec(v_x_223_);
v___x_226_ = lean_box(0);
v_isShared_227_ = v_isSharedCheck_239_;
goto v_resetjp_225_;
}
v_resetjp_225_:
{
lean_object* v_res_228_; lean_object* v_startInclusive_229_; lean_object* v_endExclusive_230_; lean_object* v___x_231_; uint8_t v_decide_232_; 
lean_inc_n(v_pos_224_, 2);
v_res_228_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_228_, 0, v_pos_224_);
lean_ctor_set(v_res_228_, 1, v_pos_224_);
v_startInclusive_229_ = lean_ctor_get(v_s_222_, 1);
v_endExclusive_230_ = lean_ctor_get(v_s_222_, 2);
v___x_231_ = lean_nat_sub(v_endExclusive_230_, v_startInclusive_229_);
v_decide_232_ = lean_nat_dec_eq(v_pos_224_, v___x_231_);
lean_dec(v___x_231_);
if (v_decide_232_ == 0)
{
lean_object* v___x_234_; 
if (v_isShared_227_ == 0)
{
lean_ctor_set_tag(v___x_226_, 1);
v___x_234_ = v___x_226_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_pos_224_);
v___x_234_ = v_reuseFailAlloc_236_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; 
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v___x_234_);
lean_ctor_set(v___x_235_, 1, v_res_228_);
return v___x_235_;
}
}
else
{
lean_object* v___x_237_; lean_object* v___x_238_; 
lean_del_object(v___x_226_);
lean_dec(v_pos_224_);
v___x_237_ = lean_box(3);
v___x_238_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_238_, 0, v___x_237_);
lean_ctor_set(v___x_238_, 1, v_res_228_);
return v___x_238_;
}
}
}
case 1:
{
lean_object* v_pos_240_; lean_object* v___x_242_; uint8_t v_isShared_243_; uint8_t v_isSharedCheck_254_; 
v_pos_240_ = lean_ctor_get(v_x_223_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_254_ == 0)
{
v___x_242_ = v_x_223_;
v_isShared_243_ = v_isSharedCheck_254_;
goto v_resetjp_241_;
}
else
{
lean_inc(v_pos_240_);
lean_dec(v_x_223_);
v___x_242_ = lean_box(0);
v_isShared_243_ = v_isSharedCheck_254_;
goto v_resetjp_241_;
}
v_resetjp_241_:
{
lean_object* v_str_244_; lean_object* v_startInclusive_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v_res_249_; lean_object* v___x_251_; 
v_str_244_ = lean_ctor_get(v_s_222_, 0);
v_startInclusive_245_ = lean_ctor_get(v_s_222_, 1);
v___x_246_ = lean_nat_add(v_startInclusive_245_, v_pos_240_);
v___x_247_ = lean_string_utf8_next_fast(v_str_244_, v___x_246_);
lean_dec(v___x_246_);
v___x_248_ = lean_nat_sub(v___x_247_, v_startInclusive_245_);
lean_inc(v___x_248_);
v_res_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_249_, 0, v_pos_240_);
lean_ctor_set(v_res_249_, 1, v___x_248_);
if (v_isShared_243_ == 0)
{
lean_ctor_set_tag(v___x_242_, 0);
lean_ctor_set(v___x_242_, 0, v___x_248_);
v___x_251_ = v___x_242_;
goto v_reusejp_250_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v___x_248_);
v___x_251_ = v_reuseFailAlloc_253_;
goto v_reusejp_250_;
}
v_reusejp_250_:
{
lean_object* v___x_252_; 
v___x_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v_res_249_);
return v___x_252_;
}
}
}
case 2:
{
lean_object* v_needle_255_; lean_object* v_table_256_; lean_object* v_stackPos_257_; lean_object* v_needlePos_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_333_; 
v_needle_255_ = lean_ctor_get(v_x_223_, 0);
v_table_256_ = lean_ctor_get(v_x_223_, 1);
v_stackPos_257_ = lean_ctor_get(v_x_223_, 2);
v_needlePos_258_ = lean_ctor_get(v_x_223_, 3);
v_isSharedCheck_333_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_333_ == 0)
{
v___x_260_ = v_x_223_;
v_isShared_261_ = v_isSharedCheck_333_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_needlePos_258_);
lean_inc(v_stackPos_257_);
lean_inc(v_table_256_);
lean_inc(v_needle_255_);
lean_dec(v_x_223_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_333_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v_str_262_; lean_object* v_startInclusive_263_; lean_object* v_endExclusive_264_; lean_object* v_str_265_; lean_object* v_startInclusive_266_; lean_object* v_endExclusive_267_; lean_object* v_basePos_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; uint8_t v___x_272_; 
v_str_262_ = lean_ctor_get(v_needle_255_, 0);
v_startInclusive_263_ = lean_ctor_get(v_needle_255_, 1);
v_endExclusive_264_ = lean_ctor_get(v_needle_255_, 2);
v_str_265_ = lean_ctor_get(v_s_222_, 0);
v_startInclusive_266_ = lean_ctor_get(v_s_222_, 1);
v_endExclusive_267_ = lean_ctor_get(v_s_222_, 2);
v_basePos_268_ = lean_nat_sub(v_stackPos_257_, v_needlePos_258_);
v___x_269_ = lean_nat_sub(v_endExclusive_264_, v_startInclusive_263_);
v___x_270_ = lean_nat_add(v_basePos_268_, v___x_269_);
v___x_271_ = lean_nat_sub(v_endExclusive_267_, v_startInclusive_266_);
v___x_272_ = lean_nat_dec_le(v___x_270_, v___x_271_);
lean_dec(v___x_270_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; lean_object* v___x_274_; uint8_t v___x_275_; 
lean_dec(v___x_269_);
lean_del_object(v___x_260_);
lean_dec(v_needlePos_258_);
lean_dec(v_stackPos_257_);
lean_dec_ref(v_table_256_);
lean_dec_ref(v_needle_255_);
v___x_273_ = lean_unsigned_to_nat(1u);
v___x_274_ = lean_nat_add(v_basePos_268_, v___x_273_);
v___x_275_ = lean_nat_dec_le(v___x_274_, v___x_271_);
lean_dec(v___x_274_);
if (v___x_275_ == 0)
{
lean_object* v___x_276_; 
lean_dec(v___x_271_);
lean_dec(v_basePos_268_);
v___x_276_ = lean_box(2);
return v___x_276_;
}
else
{
lean_object* v___x_277_; lean_object* v_res_278_; lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_277_ = l_String_Slice_pos_x21(v_s_222_, v_basePos_268_);
lean_dec(v_basePos_268_);
v_res_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_278_, 0, v___x_277_);
lean_ctor_set(v_res_278_, 1, v___x_271_);
v___x_279_ = lean_box(3);
v___x_280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
lean_ctor_set(v___x_280_, 1, v_res_278_);
return v___x_280_;
}
}
else
{
lean_object* v___x_281_; uint8_t v_stackByte_282_; lean_object* v___x_283_; uint8_t v_patByte_284_; uint8_t v___x_285_; 
lean_dec(v___x_271_);
v___x_281_ = lean_nat_add(v_startInclusive_266_, v_stackPos_257_);
v_stackByte_282_ = lean_string_get_byte_fast(v_str_265_, v___x_281_);
v___x_283_ = lean_nat_add(v_startInclusive_263_, v_needlePos_258_);
v_patByte_284_ = lean_string_get_byte_fast(v_str_262_, v___x_283_);
v___x_285_ = lean_uint8_dec_eq(v_stackByte_282_, v_patByte_284_);
if (v___x_285_ == 0)
{
lean_object* v___x_286_; uint8_t v_decide_287_; 
lean_dec(v___x_269_);
v___x_286_ = lean_unsigned_to_nat(0u);
v_decide_287_ = lean_nat_dec_eq(v_needlePos_258_, v___x_286_);
if (v_decide_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v_newNeedlePos_290_; uint8_t v___x_291_; 
v___x_288_ = lean_unsigned_to_nat(1u);
v___x_289_ = lean_nat_sub(v_needlePos_258_, v___x_288_);
lean_dec(v_needlePos_258_);
v_newNeedlePos_290_ = lean_array_fget_borrowed(v_table_256_, v___x_289_);
lean_dec(v___x_289_);
v___x_291_ = lean_nat_dec_eq(v_newNeedlePos_290_, v___x_286_);
if (v___x_291_ == 0)
{
lean_object* v_oldBasePos_292_; lean_object* v___x_293_; lean_object* v_newBasePos_294_; lean_object* v_res_295_; lean_object* v___x_297_; 
lean_inc(v_newNeedlePos_290_);
v_oldBasePos_292_ = l_String_Slice_pos_x21(v_s_222_, v_basePos_268_);
lean_dec(v_basePos_268_);
v___x_293_ = lean_nat_sub(v_stackPos_257_, v_newNeedlePos_290_);
v_newBasePos_294_ = l_String_Slice_pos_x21(v_s_222_, v___x_293_);
lean_dec(v___x_293_);
v_res_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_295_, 0, v_oldBasePos_292_);
lean_ctor_set(v_res_295_, 1, v_newBasePos_294_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v_newNeedlePos_290_);
v___x_297_ = v___x_260_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_299_; 
v_reuseFailAlloc_299_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_299_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_299_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_299_, 2, v_stackPos_257_);
lean_ctor_set(v_reuseFailAlloc_299_, 3, v_newNeedlePos_290_);
v___x_297_ = v_reuseFailAlloc_299_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
lean_object* v___x_298_; 
v___x_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_298_, 0, v___x_297_);
lean_ctor_set(v___x_298_, 1, v_res_295_);
return v___x_298_;
}
}
else
{
lean_object* v_basePos_300_; lean_object* v_nextStackPos_301_; lean_object* v_res_302_; lean_object* v___x_304_; 
v_basePos_300_ = l_String_Slice_pos_x21(v_s_222_, v_basePos_268_);
lean_dec(v_basePos_268_);
v_nextStackPos_301_ = l_String_Slice_posGE___redArg(v_s_222_, v_stackPos_257_);
lean_inc(v_nextStackPos_301_);
v_res_302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_302_, 0, v_basePos_300_);
lean_ctor_set(v_res_302_, 1, v_nextStackPos_301_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v___x_286_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_301_);
v___x_304_ = v___x_260_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_306_, 2, v_nextStackPos_301_);
lean_ctor_set(v_reuseFailAlloc_306_, 3, v___x_286_);
v___x_304_ = v_reuseFailAlloc_306_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; 
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
lean_ctor_set(v___x_305_, 1, v_res_302_);
return v___x_305_;
}
}
}
else
{
lean_object* v_basePos_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v_nextStackPos_310_; lean_object* v_res_311_; lean_object* v___x_313_; 
lean_dec(v_basePos_268_);
lean_dec(v_needlePos_258_);
v_basePos_307_ = l_String_Slice_pos_x21(v_s_222_, v_stackPos_257_);
v___x_308_ = lean_unsigned_to_nat(1u);
v___x_309_ = lean_nat_add(v_stackPos_257_, v___x_308_);
lean_dec(v_stackPos_257_);
v_nextStackPos_310_ = l_String_Slice_posGE___redArg(v_s_222_, v___x_309_);
lean_inc(v_nextStackPos_310_);
v_res_311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_311_, 0, v_basePos_307_);
lean_ctor_set(v_res_311_, 1, v_nextStackPos_310_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v___x_286_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_310_);
v___x_313_ = v___x_260_;
goto v_reusejp_312_;
}
else
{
lean_object* v_reuseFailAlloc_315_; 
v_reuseFailAlloc_315_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_315_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_315_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_315_, 2, v_nextStackPos_310_);
lean_ctor_set(v_reuseFailAlloc_315_, 3, v___x_286_);
v___x_313_ = v_reuseFailAlloc_315_;
goto v_reusejp_312_;
}
v_reusejp_312_:
{
lean_object* v___x_314_; 
v___x_314_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_314_, 0, v___x_313_);
lean_ctor_set(v___x_314_, 1, v_res_311_);
return v___x_314_;
}
}
}
else
{
lean_object* v___x_316_; lean_object* v_nextStackPos_317_; lean_object* v_nextNeedlePos_318_; uint8_t v_decide_319_; 
lean_dec(v_basePos_268_);
v___x_316_ = lean_unsigned_to_nat(1u);
v_nextStackPos_317_ = lean_nat_add(v_stackPos_257_, v___x_316_);
lean_dec(v_stackPos_257_);
v_nextNeedlePos_318_ = lean_nat_add(v_needlePos_258_, v___x_316_);
lean_dec(v_needlePos_258_);
v_decide_319_ = lean_nat_dec_eq(v_nextNeedlePos_318_, v___x_269_);
lean_dec(v___x_269_);
if (v_decide_319_ == 0)
{
lean_object* v___x_321_; 
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v_nextNeedlePos_318_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_317_);
v___x_321_ = v___x_260_;
goto v_reusejp_320_;
}
else
{
lean_object* v_reuseFailAlloc_323_; 
v_reuseFailAlloc_323_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_323_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_323_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_323_, 2, v_nextStackPos_317_);
lean_ctor_set(v_reuseFailAlloc_323_, 3, v_nextNeedlePos_318_);
v___x_321_ = v_reuseFailAlloc_323_;
goto v_reusejp_320_;
}
v_reusejp_320_:
{
lean_object* v___x_322_; 
v___x_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_322_, 0, v___x_321_);
return v___x_322_;
}
}
else
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v_res_327_; lean_object* v___x_328_; lean_object* v___x_330_; 
v___x_324_ = lean_nat_sub(v_nextStackPos_317_, v_nextNeedlePos_318_);
lean_dec(v_nextNeedlePos_318_);
v___x_325_ = l_String_Slice_pos_x21(v_s_222_, v___x_324_);
lean_dec(v___x_324_);
v___x_326_ = l_String_Slice_pos_x21(v_s_222_, v_nextStackPos_317_);
v_res_327_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_327_, 0, v___x_325_);
lean_ctor_set(v_res_327_, 1, v___x_326_);
v___x_328_ = lean_unsigned_to_nat(0u);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v___x_328_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_317_);
v___x_330_ = v___x_260_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_332_, 2, v_nextStackPos_317_);
lean_ctor_set(v_reuseFailAlloc_332_, 3, v___x_328_);
v___x_330_ = v_reuseFailAlloc_332_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
lean_object* v___x_331_; 
v___x_331_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_331_, 0, v___x_330_);
lean_ctor_set(v___x_331_, 1, v_res_327_);
return v___x_331_;
}
}
}
}
}
}
default: 
{
lean_object* v___x_334_; 
v___x_334_ = lean_box(2);
return v___x_334_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0___boxed(lean_object* v_s_335_, lean_object* v_x_336_){
_start:
{
lean_object* v_res_337_; 
v_res_337_ = l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0(v_s_335_, v_x_336_);
lean_dec_ref(v_s_335_);
return v_res_337_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep(lean_object* v_s_338_){
_start:
{
lean_object* v___f_339_; 
v___f_339_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0___boxed), 2, 1);
lean_closure_set(v___f_339_, 0, v_s_338_);
return v___f_339_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption(lean_object* v_s_340_, lean_object* v_x_341_){
_start:
{
switch(lean_obj_tag(v_x_341_))
{
case 0:
{
lean_object* v_pos_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_352_; 
v_pos_342_ = lean_ctor_get(v_x_341_, 0);
v_isSharedCheck_352_ = !lean_is_exclusive(v_x_341_);
if (v_isSharedCheck_352_ == 0)
{
v___x_344_ = v_x_341_;
v_isShared_345_ = v_isSharedCheck_352_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_pos_342_);
lean_dec(v_x_341_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_352_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_350_; 
v___x_346_ = l_String_Slice_Pos_remainingBytes(v_s_340_, v_pos_342_);
lean_dec(v_pos_342_);
v___x_347_ = lean_unsigned_to_nat(1u);
v___x_348_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_348_, 0, v___x_346_);
lean_ctor_set(v___x_348_, 1, v___x_347_);
if (v_isShared_345_ == 0)
{
lean_ctor_set_tag(v___x_344_, 1);
lean_ctor_set(v___x_344_, 0, v___x_348_);
v___x_350_ = v___x_344_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_348_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
return v___x_350_;
}
}
}
case 1:
{
lean_object* v_pos_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_363_; 
v_pos_353_ = lean_ctor_get(v_x_341_, 0);
v_isSharedCheck_363_ = !lean_is_exclusive(v_x_341_);
if (v_isSharedCheck_363_ == 0)
{
v___x_355_ = v_x_341_;
v_isShared_356_ = v_isSharedCheck_363_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_pos_353_);
lean_dec(v_x_341_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_363_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_361_; 
v___x_357_ = l_String_Slice_Pos_remainingBytes(v_s_340_, v_pos_353_);
lean_dec(v_pos_353_);
v___x_358_ = lean_unsigned_to_nat(0u);
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_357_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 0, v___x_359_);
v___x_361_ = v___x_355_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v___x_359_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
case 2:
{
lean_object* v_stackPos_364_; lean_object* v_needlePos_365_; lean_object* v_startInclusive_366_; lean_object* v_endExclusive_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v_stackPos_364_ = lean_ctor_get(v_x_341_, 2);
lean_inc(v_stackPos_364_);
v_needlePos_365_ = lean_ctor_get(v_x_341_, 3);
lean_inc(v_needlePos_365_);
lean_dec_ref_known(v_x_341_, 4);
v_startInclusive_366_ = lean_ctor_get(v_s_340_, 1);
v_endExclusive_367_ = lean_ctor_get(v_s_340_, 2);
v___x_368_ = lean_nat_sub(v_endExclusive_367_, v_startInclusive_366_);
v___x_369_ = lean_nat_sub(v___x_368_, v_stackPos_364_);
lean_dec(v_stackPos_364_);
lean_dec(v___x_368_);
v___x_370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_370_, 0, v___x_369_);
lean_ctor_set(v___x_370_, 1, v_needlePos_365_);
v___x_371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_371_, 0, v___x_370_);
return v___x_371_;
}
default: 
{
lean_object* v___x_372_; 
v___x_372_ = lean_box(0);
return v___x_372_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption___boxed(lean_object* v_s_373_, lean_object* v_x_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption(v_s_373_, v_x_374_);
lean_dec_ref(v_s_373_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg(){
_start:
{
lean_object* v___x_377_; 
v___x_377_ = lean_box(0);
return v___x_377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg___boxed(lean_object* v___dummy_378_){
_start:
{
lean_object* v_res_379_; 
v_res_379_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg();
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation(lean_object* v_s_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = lean_box(0);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___boxed(lean_object* v_s_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation(v_s_382_);
lean_dec_ref(v_s_382_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter___redArg(lean_object* v_x_384_, lean_object* v_h__1_385_, lean_object* v_h__2_386_, lean_object* v_h__3_387_, lean_object* v_h__4_388_){
_start:
{
switch(lean_obj_tag(v_x_384_))
{
case 0:
{
lean_object* v_pos_389_; lean_object* v___x_390_; 
lean_dec(v_h__4_388_);
lean_dec(v_h__3_387_);
lean_dec(v_h__2_386_);
v_pos_389_ = lean_ctor_get(v_x_384_, 0);
lean_inc(v_pos_389_);
lean_dec_ref_known(v_x_384_, 1);
v___x_390_ = lean_apply_1(v_h__1_385_, v_pos_389_);
return v___x_390_;
}
case 1:
{
lean_object* v_pos_391_; lean_object* v___x_392_; 
lean_dec(v_h__4_388_);
lean_dec(v_h__3_387_);
lean_dec(v_h__1_385_);
v_pos_391_ = lean_ctor_get(v_x_384_, 0);
lean_inc(v_pos_391_);
lean_dec_ref_known(v_x_384_, 1);
v___x_392_ = lean_apply_2(v_h__2_386_, v_pos_391_, lean_box(0));
return v___x_392_;
}
case 2:
{
lean_object* v_needle_393_; lean_object* v_table_394_; lean_object* v_stackPos_395_; lean_object* v_needlePos_396_; lean_object* v___x_397_; 
lean_dec(v_h__4_388_);
lean_dec(v_h__2_386_);
lean_dec(v_h__1_385_);
v_needle_393_ = lean_ctor_get(v_x_384_, 0);
lean_inc_ref(v_needle_393_);
v_table_394_ = lean_ctor_get(v_x_384_, 1);
lean_inc_ref(v_table_394_);
v_stackPos_395_ = lean_ctor_get(v_x_384_, 2);
lean_inc(v_stackPos_395_);
v_needlePos_396_ = lean_ctor_get(v_x_384_, 3);
lean_inc(v_needlePos_396_);
lean_dec_ref_known(v_x_384_, 4);
v___x_397_ = lean_apply_6(v_h__3_387_, v_needle_393_, v_table_394_, lean_box(0), v_stackPos_395_, v_needlePos_396_, lean_box(0));
return v___x_397_;
}
default: 
{
lean_object* v___x_398_; lean_object* v___x_399_; 
lean_dec(v_h__3_387_);
lean_dec(v_h__2_386_);
lean_dec(v_h__1_385_);
v___x_398_ = lean_box(0);
v___x_399_ = lean_apply_1(v_h__4_388_, v___x_398_);
return v___x_399_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter(lean_object* v_s_400_, lean_object* v_motive_401_, lean_object* v_x_402_, lean_object* v_h__1_403_, lean_object* v_h__2_404_, lean_object* v_h__3_405_, lean_object* v_h__4_406_){
_start:
{
switch(lean_obj_tag(v_x_402_))
{
case 0:
{
lean_object* v_pos_407_; lean_object* v___x_408_; 
lean_dec(v_h__4_406_);
lean_dec(v_h__3_405_);
lean_dec(v_h__2_404_);
v_pos_407_ = lean_ctor_get(v_x_402_, 0);
lean_inc(v_pos_407_);
lean_dec_ref_known(v_x_402_, 1);
v___x_408_ = lean_apply_1(v_h__1_403_, v_pos_407_);
return v___x_408_;
}
case 1:
{
lean_object* v_pos_409_; lean_object* v___x_410_; 
lean_dec(v_h__4_406_);
lean_dec(v_h__3_405_);
lean_dec(v_h__1_403_);
v_pos_409_ = lean_ctor_get(v_x_402_, 0);
lean_inc(v_pos_409_);
lean_dec_ref_known(v_x_402_, 1);
v___x_410_ = lean_apply_2(v_h__2_404_, v_pos_409_, lean_box(0));
return v___x_410_;
}
case 2:
{
lean_object* v_needle_411_; lean_object* v_table_412_; lean_object* v_stackPos_413_; lean_object* v_needlePos_414_; lean_object* v___x_415_; 
lean_dec(v_h__4_406_);
lean_dec(v_h__2_404_);
lean_dec(v_h__1_403_);
v_needle_411_ = lean_ctor_get(v_x_402_, 0);
lean_inc_ref(v_needle_411_);
v_table_412_ = lean_ctor_get(v_x_402_, 1);
lean_inc_ref(v_table_412_);
v_stackPos_413_ = lean_ctor_get(v_x_402_, 2);
lean_inc(v_stackPos_413_);
v_needlePos_414_ = lean_ctor_get(v_x_402_, 3);
lean_inc(v_needlePos_414_);
lean_dec_ref_known(v_x_402_, 4);
v___x_415_ = lean_apply_6(v_h__3_405_, v_needle_411_, v_table_412_, lean_box(0), v_stackPos_413_, v_needlePos_414_, lean_box(0));
return v___x_415_;
}
default: 
{
lean_object* v___x_416_; lean_object* v___x_417_; 
lean_dec(v_h__3_405_);
lean_dec(v_h__2_404_);
lean_dec(v_h__1_403_);
v___x_416_ = lean_box(0);
v___x_417_ = lean_apply_1(v_h__4_406_, v___x_416_);
return v___x_417_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter___boxed(lean_object* v_s_418_, lean_object* v_motive_419_, lean_object* v_x_420_, lean_object* v_h__1_421_, lean_object* v_h__2_422_, lean_object* v_h__3_423_, lean_object* v_h__4_424_){
_start:
{
lean_object* v_res_425_; 
v_res_425_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep_match__1_splitter(v_s_418_, v_motive_419_, v_x_420_, v_h__1_421_, v_h__2_422_, v_h__3_423_, v_h__4_424_);
lean_dec_ref(v_s_418_);
return v_res_425_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__Option_LT_match__1_splitter___redArg(lean_object* v_x_426_, lean_object* v_x_427_, lean_object* v_h__1_428_, lean_object* v_h__2_429_, lean_object* v_h__3_430_){
_start:
{
if (lean_obj_tag(v_x_426_) == 0)
{
lean_dec(v_h__2_429_);
if (lean_obj_tag(v_x_427_) == 0)
{
lean_object* v___x_431_; 
lean_dec(v_h__1_428_);
v___x_431_ = lean_apply_4(v_h__3_430_, v_x_426_, v_x_427_, lean_box(0), lean_box(0));
return v___x_431_;
}
else
{
lean_object* v_val_432_; lean_object* v___x_433_; 
lean_dec(v_h__3_430_);
v_val_432_ = lean_ctor_get(v_x_427_, 0);
lean_inc(v_val_432_);
lean_dec_ref_known(v_x_427_, 1);
v___x_433_ = lean_apply_1(v_h__1_428_, v_val_432_);
return v___x_433_;
}
}
else
{
lean_dec(v_h__1_428_);
if (lean_obj_tag(v_x_427_) == 0)
{
lean_object* v___x_434_; 
lean_dec(v_h__2_429_);
v___x_434_ = lean_apply_4(v_h__3_430_, v_x_426_, v_x_427_, lean_box(0), lean_box(0));
return v___x_434_;
}
else
{
lean_object* v_val_435_; lean_object* v_val_436_; lean_object* v___x_437_; 
lean_dec(v_h__3_430_);
v_val_435_ = lean_ctor_get(v_x_426_, 0);
lean_inc(v_val_435_);
lean_dec_ref_known(v_x_426_, 1);
v_val_436_ = lean_ctor_get(v_x_427_, 0);
lean_inc(v_val_436_);
lean_dec_ref_known(v_x_427_, 1);
v___x_437_ = lean_apply_2(v_h__2_429_, v_val_435_, v_val_436_);
return v___x_437_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__Option_LT_match__1_splitter(lean_object* v_00_u03b1_438_, lean_object* v_00_u03b2_439_, lean_object* v_motive_440_, lean_object* v_x_441_, lean_object* v_x_442_, lean_object* v_h__1_443_, lean_object* v_h__2_444_, lean_object* v_h__3_445_){
_start:
{
if (lean_obj_tag(v_x_441_) == 0)
{
lean_dec(v_h__2_444_);
if (lean_obj_tag(v_x_442_) == 0)
{
lean_object* v___x_446_; 
lean_dec(v_h__1_443_);
v___x_446_ = lean_apply_4(v_h__3_445_, v_x_441_, v_x_442_, lean_box(0), lean_box(0));
return v___x_446_;
}
else
{
lean_object* v_val_447_; lean_object* v___x_448_; 
lean_dec(v_h__3_445_);
v_val_447_ = lean_ctor_get(v_x_442_, 0);
lean_inc(v_val_447_);
lean_dec_ref_known(v_x_442_, 1);
v___x_448_ = lean_apply_1(v_h__1_443_, v_val_447_);
return v___x_448_;
}
}
else
{
lean_dec(v_h__1_443_);
if (lean_obj_tag(v_x_442_) == 0)
{
lean_object* v___x_449_; 
lean_dec(v_h__2_444_);
v___x_449_ = lean_apply_4(v_h__3_445_, v_x_441_, v_x_442_, lean_box(0), lean_box(0));
return v___x_449_;
}
else
{
lean_object* v_val_450_; lean_object* v_val_451_; lean_object* v___x_452_; 
lean_dec(v_h__3_445_);
v_val_450_ = lean_ctor_get(v_x_441_, 0);
lean_inc(v_val_450_);
lean_dec_ref_known(v_x_441_, 1);
v_val_451_ = lean_ctor_get(v_x_442_, 0);
lean_inc(v_val_451_);
lean_dec_ref_known(v_x_442_, 1);
v___x_452_ = lean_apply_2(v_h__2_444_, v_val_450_, v_val_451_);
return v___x_452_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_454_; 
v___x_454_ = lean_box(0);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg___boxed(lean_object* v___dummy_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg();
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(lean_object* v_s_457_){
_start:
{
lean_object* v___x_458_; 
v___x_458_ = lean_box(0);
return v___x_458_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___boxed(lean_object* v_s_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(v_s_459_);
lean_dec_ref(v_s_459_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0(lean_object* v___y_461_, lean_object* v_acc_462_, lean_object* v_recur_463_, lean_object* v_s_464_){
_start:
{
switch(lean_obj_tag(v_s_464_))
{
case 0:
{
lean_object* v_it_465_; lean_object* v_out_466_; lean_object* v_val_467_; 
v_it_465_ = lean_ctor_get(v_s_464_, 0);
lean_inc(v_it_465_);
v_out_466_ = lean_ctor_get(v_s_464_, 1);
lean_inc(v_out_466_);
lean_dec_ref_known(v_s_464_, 2);
v_val_467_ = lean_apply_3(v___y_461_, v_out_466_, lean_box(0), v_acc_462_);
if (lean_obj_tag(v_val_467_) == 0)
{
lean_object* v_a_468_; 
lean_dec(v_it_465_);
lean_dec(v_recur_463_);
v_a_468_ = lean_ctor_get(v_val_467_, 0);
lean_inc(v_a_468_);
lean_dec_ref_known(v_val_467_, 1);
return v_a_468_;
}
else
{
lean_object* v_a_469_; lean_object* v___x_470_; 
v_a_469_ = lean_ctor_get(v_val_467_, 0);
lean_inc(v_a_469_);
lean_dec_ref_known(v_val_467_, 1);
v___x_470_ = lean_apply_4(v_recur_463_, v_it_465_, v_a_469_, lean_box(0), lean_box(0));
return v___x_470_;
}
}
case 1:
{
lean_object* v_it_471_; lean_object* v___x_472_; 
lean_dec_ref(v___y_461_);
v_it_471_ = lean_ctor_get(v_s_464_, 0);
lean_inc(v_it_471_);
lean_dec_ref_known(v_s_464_, 1);
v___x_472_ = lean_apply_4(v_recur_463_, v_it_471_, v_acc_462_, lean_box(0), lean_box(0));
return v___x_472_;
}
default: 
{
lean_dec(v_recur_463_);
lean_dec_ref(v___y_461_);
return v_acc_462_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(lean_object* v___y_473_, lean_object* v_s_474_, lean_object* v_lift_475_, lean_object* v_it_476_, lean_object* v_acc_477_, lean_object* v_hP_478_, lean_object* v_recur_479_){
_start:
{
lean_object* v___f_480_; 
v___f_480_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0), 4, 3);
lean_closure_set(v___f_480_, 0, v___y_473_);
lean_closure_set(v___f_480_, 1, v_acc_477_);
lean_closure_set(v___f_480_, 2, v_recur_479_);
switch(lean_obj_tag(v_it_476_))
{
case 0:
{
lean_object* v_pos_481_; lean_object* v___x_483_; uint8_t v_isShared_484_; uint8_t v_isSharedCheck_498_; 
v_pos_481_ = lean_ctor_get(v_it_476_, 0);
v_isSharedCheck_498_ = !lean_is_exclusive(v_it_476_);
if (v_isSharedCheck_498_ == 0)
{
v___x_483_ = v_it_476_;
v_isShared_484_ = v_isSharedCheck_498_;
goto v_resetjp_482_;
}
else
{
lean_inc(v_pos_481_);
lean_dec(v_it_476_);
v___x_483_ = lean_box(0);
v_isShared_484_ = v_isSharedCheck_498_;
goto v_resetjp_482_;
}
v_resetjp_482_:
{
lean_object* v_res_485_; lean_object* v_startInclusive_486_; lean_object* v_endExclusive_487_; lean_object* v___x_488_; uint8_t v_decide_489_; 
lean_inc_n(v_pos_481_, 2);
v_res_485_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_485_, 0, v_pos_481_);
lean_ctor_set(v_res_485_, 1, v_pos_481_);
v_startInclusive_486_ = lean_ctor_get(v_s_474_, 1);
v_endExclusive_487_ = lean_ctor_get(v_s_474_, 2);
v___x_488_ = lean_nat_sub(v_endExclusive_487_, v_startInclusive_486_);
v_decide_489_ = lean_nat_dec_eq(v_pos_481_, v___x_488_);
lean_dec(v___x_488_);
if (v_decide_489_ == 0)
{
lean_object* v___x_491_; 
if (v_isShared_484_ == 0)
{
lean_ctor_set_tag(v___x_483_, 1);
v___x_491_ = v___x_483_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_494_; 
v_reuseFailAlloc_494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_494_, 0, v_pos_481_);
v___x_491_ = v_reuseFailAlloc_494_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
lean_object* v___x_492_; lean_object* v___x_493_; 
v___x_492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_492_, 0, v___x_491_);
lean_ctor_set(v___x_492_, 1, v_res_485_);
v___x_493_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_492_);
return v___x_493_;
}
}
else
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
lean_del_object(v___x_483_);
lean_dec(v_pos_481_);
v___x_495_ = lean_box(3);
v___x_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_496_, 0, v___x_495_);
lean_ctor_set(v___x_496_, 1, v_res_485_);
v___x_497_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_496_);
return v___x_497_;
}
}
}
case 1:
{
lean_object* v_pos_499_; lean_object* v___x_501_; uint8_t v_isShared_502_; uint8_t v_isSharedCheck_514_; 
v_pos_499_ = lean_ctor_get(v_it_476_, 0);
v_isSharedCheck_514_ = !lean_is_exclusive(v_it_476_);
if (v_isSharedCheck_514_ == 0)
{
v___x_501_ = v_it_476_;
v_isShared_502_ = v_isSharedCheck_514_;
goto v_resetjp_500_;
}
else
{
lean_inc(v_pos_499_);
lean_dec(v_it_476_);
v___x_501_ = lean_box(0);
v_isShared_502_ = v_isSharedCheck_514_;
goto v_resetjp_500_;
}
v_resetjp_500_:
{
lean_object* v_str_503_; lean_object* v_startInclusive_504_; lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v_res_508_; lean_object* v___x_510_; 
v_str_503_ = lean_ctor_get(v_s_474_, 0);
v_startInclusive_504_ = lean_ctor_get(v_s_474_, 1);
v___x_505_ = lean_nat_add(v_startInclusive_504_, v_pos_499_);
v___x_506_ = lean_string_utf8_next_fast(v_str_503_, v___x_505_);
lean_dec(v___x_505_);
v___x_507_ = lean_nat_sub(v___x_506_, v_startInclusive_504_);
lean_inc(v___x_507_);
v_res_508_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_508_, 0, v_pos_499_);
lean_ctor_set(v_res_508_, 1, v___x_507_);
if (v_isShared_502_ == 0)
{
lean_ctor_set_tag(v___x_501_, 0);
lean_ctor_set(v___x_501_, 0, v___x_507_);
v___x_510_ = v___x_501_;
goto v_reusejp_509_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v___x_507_);
v___x_510_ = v_reuseFailAlloc_513_;
goto v_reusejp_509_;
}
v_reusejp_509_:
{
lean_object* v___x_511_; lean_object* v___x_512_; 
v___x_511_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_511_, 0, v___x_510_);
lean_ctor_set(v___x_511_, 1, v_res_508_);
v___x_512_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_511_);
return v___x_512_;
}
}
}
case 2:
{
lean_object* v_needle_515_; lean_object* v_table_516_; lean_object* v_stackPos_517_; lean_object* v_needlePos_518_; lean_object* v___x_520_; uint8_t v_isShared_521_; uint8_t v_isSharedCheck_600_; 
v_needle_515_ = lean_ctor_get(v_it_476_, 0);
v_table_516_ = lean_ctor_get(v_it_476_, 1);
v_stackPos_517_ = lean_ctor_get(v_it_476_, 2);
v_needlePos_518_ = lean_ctor_get(v_it_476_, 3);
v_isSharedCheck_600_ = !lean_is_exclusive(v_it_476_);
if (v_isSharedCheck_600_ == 0)
{
v___x_520_ = v_it_476_;
v_isShared_521_ = v_isSharedCheck_600_;
goto v_resetjp_519_;
}
else
{
lean_inc(v_needlePos_518_);
lean_inc(v_stackPos_517_);
lean_inc(v_table_516_);
lean_inc(v_needle_515_);
lean_dec(v_it_476_);
v___x_520_ = lean_box(0);
v_isShared_521_ = v_isSharedCheck_600_;
goto v_resetjp_519_;
}
v_resetjp_519_:
{
lean_object* v_str_522_; lean_object* v_startInclusive_523_; lean_object* v_endExclusive_524_; lean_object* v_str_525_; lean_object* v_startInclusive_526_; lean_object* v_endExclusive_527_; lean_object* v_basePos_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v_str_522_ = lean_ctor_get(v_needle_515_, 0);
v_startInclusive_523_ = lean_ctor_get(v_needle_515_, 1);
v_endExclusive_524_ = lean_ctor_get(v_needle_515_, 2);
v_str_525_ = lean_ctor_get(v_s_474_, 0);
v_startInclusive_526_ = lean_ctor_get(v_s_474_, 1);
v_endExclusive_527_ = lean_ctor_get(v_s_474_, 2);
v_basePos_528_ = lean_nat_sub(v_stackPos_517_, v_needlePos_518_);
v___x_529_ = lean_nat_sub(v_endExclusive_524_, v_startInclusive_523_);
v___x_530_ = lean_nat_add(v_basePos_528_, v___x_529_);
v___x_531_ = lean_nat_sub(v_endExclusive_527_, v_startInclusive_526_);
v___x_532_ = lean_nat_dec_le(v___x_530_, v___x_531_);
lean_dec(v___x_530_);
if (v___x_532_ == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; uint8_t v___x_535_; 
lean_dec(v___x_529_);
lean_del_object(v___x_520_);
lean_dec(v_needlePos_518_);
lean_dec(v_stackPos_517_);
lean_dec_ref(v_table_516_);
lean_dec_ref(v_needle_515_);
v___x_533_ = lean_unsigned_to_nat(1u);
v___x_534_ = lean_nat_add(v_basePos_528_, v___x_533_);
v___x_535_ = lean_nat_dec_le(v___x_534_, v___x_531_);
lean_dec(v___x_534_);
if (v___x_535_ == 0)
{
lean_object* v___x_536_; lean_object* v___x_537_; 
lean_dec(v___x_531_);
lean_dec(v_basePos_528_);
v___x_536_ = lean_box(2);
v___x_537_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_536_);
return v___x_537_;
}
else
{
lean_object* v___x_538_; lean_object* v_res_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; 
v___x_538_ = l_String_Slice_pos_x21(v_s_474_, v_basePos_528_);
lean_dec(v_basePos_528_);
v_res_539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_539_, 0, v___x_538_);
lean_ctor_set(v_res_539_, 1, v___x_531_);
v___x_540_ = lean_box(3);
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v___x_540_);
lean_ctor_set(v___x_541_, 1, v_res_539_);
v___x_542_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_541_);
return v___x_542_;
}
}
else
{
lean_object* v___x_543_; uint8_t v_stackByte_544_; lean_object* v___x_545_; uint8_t v_patByte_546_; uint8_t v___x_547_; 
lean_dec(v___x_531_);
v___x_543_ = lean_nat_add(v_startInclusive_526_, v_stackPos_517_);
v_stackByte_544_ = lean_string_get_byte_fast(v_str_525_, v___x_543_);
v___x_545_ = lean_nat_add(v_startInclusive_523_, v_needlePos_518_);
v_patByte_546_ = lean_string_get_byte_fast(v_str_522_, v___x_545_);
v___x_547_ = lean_uint8_dec_eq(v_stackByte_544_, v_patByte_546_);
if (v___x_547_ == 0)
{
lean_object* v___x_548_; uint8_t v_decide_549_; 
lean_dec(v___x_529_);
v___x_548_ = lean_unsigned_to_nat(0u);
v_decide_549_ = lean_nat_dec_eq(v_needlePos_518_, v___x_548_);
if (v_decide_549_ == 0)
{
lean_object* v___x_550_; lean_object* v___x_551_; lean_object* v_newNeedlePos_552_; uint8_t v___x_553_; 
v___x_550_ = lean_unsigned_to_nat(1u);
v___x_551_ = lean_nat_sub(v_needlePos_518_, v___x_550_);
lean_dec(v_needlePos_518_);
v_newNeedlePos_552_ = lean_array_fget_borrowed(v_table_516_, v___x_551_);
lean_dec(v___x_551_);
v___x_553_ = lean_nat_dec_eq(v_newNeedlePos_552_, v___x_548_);
if (v___x_553_ == 0)
{
lean_object* v_oldBasePos_554_; lean_object* v___x_555_; lean_object* v_newBasePos_556_; lean_object* v_res_557_; lean_object* v___x_559_; 
lean_inc(v_newNeedlePos_552_);
v_oldBasePos_554_ = l_String_Slice_pos_x21(v_s_474_, v_basePos_528_);
lean_dec(v_basePos_528_);
v___x_555_ = lean_nat_sub(v_stackPos_517_, v_newNeedlePos_552_);
v_newBasePos_556_ = l_String_Slice_pos_x21(v_s_474_, v___x_555_);
lean_dec(v___x_555_);
v_res_557_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_557_, 0, v_oldBasePos_554_);
lean_ctor_set(v_res_557_, 1, v_newBasePos_556_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 3, v_newNeedlePos_552_);
v___x_559_ = v___x_520_;
goto v_reusejp_558_;
}
else
{
lean_object* v_reuseFailAlloc_562_; 
v_reuseFailAlloc_562_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_562_, 0, v_needle_515_);
lean_ctor_set(v_reuseFailAlloc_562_, 1, v_table_516_);
lean_ctor_set(v_reuseFailAlloc_562_, 2, v_stackPos_517_);
lean_ctor_set(v_reuseFailAlloc_562_, 3, v_newNeedlePos_552_);
v___x_559_ = v_reuseFailAlloc_562_;
goto v_reusejp_558_;
}
v_reusejp_558_:
{
lean_object* v___x_560_; lean_object* v___x_561_; 
v___x_560_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_560_, 0, v___x_559_);
lean_ctor_set(v___x_560_, 1, v_res_557_);
v___x_561_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_560_);
return v___x_561_;
}
}
else
{
lean_object* v_basePos_563_; lean_object* v_nextStackPos_564_; lean_object* v_res_565_; lean_object* v___x_567_; 
v_basePos_563_ = l_String_Slice_pos_x21(v_s_474_, v_basePos_528_);
lean_dec(v_basePos_528_);
v_nextStackPos_564_ = l_String_Slice_posGE___redArg(v_s_474_, v_stackPos_517_);
lean_inc(v_nextStackPos_564_);
v_res_565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_565_, 0, v_basePos_563_);
lean_ctor_set(v_res_565_, 1, v_nextStackPos_564_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 3, v___x_548_);
lean_ctor_set(v___x_520_, 2, v_nextStackPos_564_);
v___x_567_ = v___x_520_;
goto v_reusejp_566_;
}
else
{
lean_object* v_reuseFailAlloc_570_; 
v_reuseFailAlloc_570_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_570_, 0, v_needle_515_);
lean_ctor_set(v_reuseFailAlloc_570_, 1, v_table_516_);
lean_ctor_set(v_reuseFailAlloc_570_, 2, v_nextStackPos_564_);
lean_ctor_set(v_reuseFailAlloc_570_, 3, v___x_548_);
v___x_567_ = v_reuseFailAlloc_570_;
goto v_reusejp_566_;
}
v_reusejp_566_:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_568_, 0, v___x_567_);
lean_ctor_set(v___x_568_, 1, v_res_565_);
v___x_569_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_568_);
return v___x_569_;
}
}
}
else
{
lean_object* v_basePos_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v_nextStackPos_574_; lean_object* v_res_575_; lean_object* v___x_577_; 
lean_dec(v_basePos_528_);
lean_dec(v_needlePos_518_);
v_basePos_571_ = l_String_Slice_pos_x21(v_s_474_, v_stackPos_517_);
v___x_572_ = lean_unsigned_to_nat(1u);
v___x_573_ = lean_nat_add(v_stackPos_517_, v___x_572_);
lean_dec(v_stackPos_517_);
v_nextStackPos_574_ = l_String_Slice_posGE___redArg(v_s_474_, v___x_573_);
lean_inc(v_nextStackPos_574_);
v_res_575_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_575_, 0, v_basePos_571_);
lean_ctor_set(v_res_575_, 1, v_nextStackPos_574_);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 3, v___x_548_);
lean_ctor_set(v___x_520_, 2, v_nextStackPos_574_);
v___x_577_ = v___x_520_;
goto v_reusejp_576_;
}
else
{
lean_object* v_reuseFailAlloc_580_; 
v_reuseFailAlloc_580_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_580_, 0, v_needle_515_);
lean_ctor_set(v_reuseFailAlloc_580_, 1, v_table_516_);
lean_ctor_set(v_reuseFailAlloc_580_, 2, v_nextStackPos_574_);
lean_ctor_set(v_reuseFailAlloc_580_, 3, v___x_548_);
v___x_577_ = v_reuseFailAlloc_580_;
goto v_reusejp_576_;
}
v_reusejp_576_:
{
lean_object* v___x_578_; lean_object* v___x_579_; 
v___x_578_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
lean_ctor_set(v___x_578_, 1, v_res_575_);
v___x_579_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_578_);
return v___x_579_;
}
}
}
else
{
lean_object* v___x_581_; lean_object* v_nextStackPos_582_; lean_object* v_nextNeedlePos_583_; uint8_t v_decide_584_; 
lean_dec(v_basePos_528_);
v___x_581_ = lean_unsigned_to_nat(1u);
v_nextStackPos_582_ = lean_nat_add(v_stackPos_517_, v___x_581_);
lean_dec(v_stackPos_517_);
v_nextNeedlePos_583_ = lean_nat_add(v_needlePos_518_, v___x_581_);
lean_dec(v_needlePos_518_);
v_decide_584_ = lean_nat_dec_eq(v_nextNeedlePos_583_, v___x_529_);
lean_dec(v___x_529_);
if (v_decide_584_ == 0)
{
lean_object* v___x_586_; 
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 3, v_nextNeedlePos_583_);
lean_ctor_set(v___x_520_, 2, v_nextStackPos_582_);
v___x_586_ = v___x_520_;
goto v_reusejp_585_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_needle_515_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_table_516_);
lean_ctor_set(v_reuseFailAlloc_589_, 2, v_nextStackPos_582_);
lean_ctor_set(v_reuseFailAlloc_589_, 3, v_nextNeedlePos_583_);
v___x_586_ = v_reuseFailAlloc_589_;
goto v_reusejp_585_;
}
v_reusejp_585_:
{
lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_587_, 0, v___x_586_);
v___x_588_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_587_);
return v___x_588_;
}
}
else
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v_res_593_; lean_object* v___x_594_; lean_object* v___x_596_; 
v___x_590_ = lean_nat_sub(v_nextStackPos_582_, v_nextNeedlePos_583_);
lean_dec(v_nextNeedlePos_583_);
v___x_591_ = l_String_Slice_pos_x21(v_s_474_, v___x_590_);
lean_dec(v___x_590_);
v___x_592_ = l_String_Slice_pos_x21(v_s_474_, v_nextStackPos_582_);
v_res_593_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_593_, 0, v___x_591_);
lean_ctor_set(v_res_593_, 1, v___x_592_);
v___x_594_ = lean_unsigned_to_nat(0u);
if (v_isShared_521_ == 0)
{
lean_ctor_set(v___x_520_, 3, v___x_594_);
lean_ctor_set(v___x_520_, 2, v_nextStackPos_582_);
v___x_596_ = v___x_520_;
goto v_reusejp_595_;
}
else
{
lean_object* v_reuseFailAlloc_599_; 
v_reuseFailAlloc_599_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_599_, 0, v_needle_515_);
lean_ctor_set(v_reuseFailAlloc_599_, 1, v_table_516_);
lean_ctor_set(v_reuseFailAlloc_599_, 2, v_nextStackPos_582_);
lean_ctor_set(v_reuseFailAlloc_599_, 3, v___x_594_);
v___x_596_ = v_reuseFailAlloc_599_;
goto v_reusejp_595_;
}
v_reusejp_595_:
{
lean_object* v___x_597_; lean_object* v___x_598_; 
v___x_597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_597_, 0, v___x_596_);
lean_ctor_set(v___x_597_, 1, v_res_593_);
v___x_598_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_597_);
return v___x_598_;
}
}
}
}
}
}
default: 
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = lean_box(2);
v___x_602_ = lean_apply_4(v_lift_475_, lean_box(0), lean_box(0), v___f_480_, v___x_601_);
return v___x_602_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed(lean_object* v___y_603_, lean_object* v_s_604_, lean_object* v_lift_605_, lean_object* v_it_606_, lean_object* v_acc_607_, lean_object* v_hP_608_, lean_object* v_recur_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(v___y_603_, v_s_604_, v_lift_605_, v_it_606_, v_acc_607_, v_hP_608_, v_recur_609_);
lean_dec_ref(v_s_604_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2(lean_object* v_s_611_, lean_object* v_lift_612_, lean_object* v_00_u03b3_613_, lean_object* v_Pl_614_, lean_object* v_it_615_, lean_object* v_init_616_, lean_object* v___y_617_){
_start:
{
lean_object* v___f_618_; lean_object* v___x_619_; 
v___f_618_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed), 7, 3);
lean_closure_set(v___f_618_, 0, v___y_617_);
lean_closure_set(v___f_618_, 1, v_s_611_);
lean_closure_set(v___f_618_, 2, v_lift_612_);
v___x_619_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_618_, v_it_615_, v_init_616_, lean_box(0));
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep(lean_object* v_s_620_){
_start:
{
lean_object* v___f_621_; 
v___f_621_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2), 7, 1);
lean_closure_set(v___f_621_, 0, v_s_620_);
return v___f_621_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher(lean_object* v_pat_622_){
_start:
{
lean_object* v___x_623_; 
v___x_623_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed), 2, 1);
lean_closure_set(v___x_623_, 0, v_pat_622_);
return v___x_623_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(lean_object* v_pat_624_, lean_object* v_s_625_){
_start:
{
lean_object* v_str_626_; lean_object* v_startInclusive_627_; lean_object* v_endExclusive_628_; lean_object* v_str_629_; lean_object* v_startInclusive_630_; lean_object* v_endExclusive_631_; lean_object* v___x_632_; lean_object* v___x_633_; uint8_t v___x_634_; 
v_str_626_ = lean_ctor_get(v_pat_624_, 0);
v_startInclusive_627_ = lean_ctor_get(v_pat_624_, 1);
v_endExclusive_628_ = lean_ctor_get(v_pat_624_, 2);
v_str_629_ = lean_ctor_get(v_s_625_, 0);
v_startInclusive_630_ = lean_ctor_get(v_s_625_, 1);
v_endExclusive_631_ = lean_ctor_get(v_s_625_, 2);
v___x_632_ = lean_nat_sub(v_endExclusive_628_, v_startInclusive_627_);
v___x_633_ = lean_nat_sub(v_endExclusive_631_, v_startInclusive_630_);
v___x_634_ = lean_nat_dec_le(v___x_632_, v___x_633_);
lean_dec(v___x_633_);
if (v___x_634_ == 0)
{
lean_dec(v___x_632_);
return v___x_634_;
}
else
{
uint8_t v___x_635_; 
v___x_635_ = lean_string_memcmp(v_str_629_, v_str_626_, v_startInclusive_630_, v_startInclusive_627_, v___x_632_);
lean_dec(v___x_632_);
return v___x_635_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed(lean_object* v_pat_636_, lean_object* v_s_637_){
_start:
{
uint8_t v_res_638_; lean_object* v_r_639_; 
v_res_638_ = l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(v_pat_636_, v_s_637_);
lean_dec_ref(v_s_637_);
lean_dec_ref(v_pat_636_);
v_r_639_ = lean_box(v_res_638_);
return v_r_639_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(lean_object* v_pat_640_, lean_object* v_s_641_){
_start:
{
lean_object* v_str_642_; lean_object* v_startInclusive_643_; lean_object* v_endExclusive_644_; lean_object* v_str_645_; lean_object* v_startInclusive_646_; lean_object* v_endExclusive_647_; lean_object* v___x_648_; lean_object* v___x_649_; uint8_t v___x_650_; 
v_str_642_ = lean_ctor_get(v_pat_640_, 0);
v_startInclusive_643_ = lean_ctor_get(v_pat_640_, 1);
v_endExclusive_644_ = lean_ctor_get(v_pat_640_, 2);
v_str_645_ = lean_ctor_get(v_s_641_, 0);
v_startInclusive_646_ = lean_ctor_get(v_s_641_, 1);
v_endExclusive_647_ = lean_ctor_get(v_s_641_, 2);
v___x_648_ = lean_nat_sub(v_endExclusive_644_, v_startInclusive_643_);
v___x_649_ = lean_nat_sub(v_endExclusive_647_, v_startInclusive_646_);
v___x_650_ = lean_nat_dec_le(v___x_648_, v___x_649_);
lean_dec(v___x_649_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; 
lean_dec(v___x_648_);
v___x_651_ = lean_box(0);
return v___x_651_;
}
else
{
uint8_t v___x_652_; 
v___x_652_ = lean_string_memcmp(v_str_645_, v_str_642_, v_startInclusive_646_, v_startInclusive_643_, v___x_648_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; 
lean_dec(v___x_648_);
v___x_653_ = lean_box(0);
return v___x_653_;
}
else
{
lean_object* v___x_654_; lean_object* v___x_655_; 
v___x_654_ = l_String_Slice_pos_x21(v_s_641_, v___x_648_);
lean_dec(v___x_648_);
v___x_655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_655_, 0, v___x_654_);
return v___x_655_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed(lean_object* v_pat_656_, lean_object* v_s_657_){
_start:
{
lean_object* v_res_658_; 
v_res_658_ = l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(v_pat_656_, v_s_657_);
lean_dec_ref(v_s_657_);
lean_dec_ref(v_pat_656_);
return v_res_658_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(lean_object* v_pat_659_, lean_object* v_s_660_, lean_object* v_x_661_){
_start:
{
lean_object* v_str_662_; lean_object* v_startInclusive_663_; lean_object* v_endExclusive_664_; lean_object* v_str_665_; lean_object* v_startInclusive_666_; lean_object* v_endExclusive_667_; lean_object* v___x_668_; lean_object* v___x_669_; uint8_t v___x_670_; 
v_str_662_ = lean_ctor_get(v_pat_659_, 0);
v_startInclusive_663_ = lean_ctor_get(v_pat_659_, 1);
v_endExclusive_664_ = lean_ctor_get(v_pat_659_, 2);
v_str_665_ = lean_ctor_get(v_s_660_, 0);
v_startInclusive_666_ = lean_ctor_get(v_s_660_, 1);
v_endExclusive_667_ = lean_ctor_get(v_s_660_, 2);
v___x_668_ = lean_nat_sub(v_endExclusive_664_, v_startInclusive_663_);
v___x_669_ = lean_nat_sub(v_endExclusive_667_, v_startInclusive_666_);
v___x_670_ = lean_nat_dec_le(v___x_668_, v___x_669_);
lean_dec(v___x_669_);
if (v___x_670_ == 0)
{
lean_object* v___x_671_; 
lean_dec(v___x_668_);
v___x_671_ = lean_box(0);
return v___x_671_;
}
else
{
uint8_t v___x_672_; 
v___x_672_ = lean_string_memcmp(v_str_665_, v_str_662_, v_startInclusive_666_, v_startInclusive_663_, v___x_668_);
if (v___x_672_ == 0)
{
lean_object* v___x_673_; 
lean_dec(v___x_668_);
v___x_673_ = lean_box(0);
return v___x_673_;
}
else
{
lean_object* v___x_674_; lean_object* v___x_675_; 
v___x_674_ = l_String_Slice_pos_x21(v_s_660_, v___x_668_);
lean_dec(v___x_668_);
v___x_675_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_675_, 0, v___x_674_);
return v___x_675_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed(lean_object* v_pat_676_, lean_object* v_s_677_, lean_object* v_x_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(v_pat_676_, v_s_677_, v_x_678_);
lean_dec_ref(v_s_677_);
lean_dec_ref(v_pat_676_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern(lean_object* v_pat_680_){
_start:
{
lean_object* v___f_681_; lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
lean_inc_ref_n(v_pat_680_, 2);
v___f_681_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed), 3, 1);
lean_closure_set(v___f_681_, 0, v_pat_680_);
v___x_682_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed), 2, 1);
lean_closure_set(v___x_682_, 0, v_pat_680_);
v___x_683_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed), 2, 1);
lean_closure_set(v___x_683_, 0, v_pat_680_);
v___x_684_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_684_, 0, v___x_682_);
lean_ctor_set(v___x_684_, 1, v___f_681_);
lean_ctor_set(v___x_684_, 2, v___x_683_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher__1(lean_object* v_pat_685_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_686_ = lean_unsigned_to_nat(0u);
v___x_687_ = lean_string_utf8_byte_size(v_pat_685_);
v___x_688_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_688_, 0, v_pat_685_);
lean_ctor_set(v___x_688_, 1, v___x_686_);
lean_ctor_set(v___x_688_, 2, v___x_687_);
v___x_689_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed), 2, 1);
lean_closure_set(v___x_689_, 0, v___x_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(lean_object* v___x_690_, lean_object* v_pat_691_, lean_object* v___x_692_, lean_object* v_s_693_, lean_object* v_x_694_){
_start:
{
lean_object* v_str_695_; lean_object* v_startInclusive_696_; lean_object* v_endExclusive_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v_str_695_ = lean_ctor_get(v_s_693_, 0);
v_startInclusive_696_ = lean_ctor_get(v_s_693_, 1);
v_endExclusive_697_ = lean_ctor_get(v_s_693_, 2);
v___x_698_ = lean_nat_sub(v_endExclusive_697_, v_startInclusive_696_);
v___x_699_ = lean_nat_dec_le(v___x_690_, v___x_698_);
lean_dec(v___x_698_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; 
v___x_700_ = lean_box(0);
return v___x_700_;
}
else
{
uint8_t v___x_701_; 
v___x_701_ = lean_string_memcmp(v_str_695_, v_pat_691_, v_startInclusive_696_, v___x_692_, v___x_690_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; 
v___x_702_ = lean_box(0);
return v___x_702_;
}
else
{
lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_703_ = l_String_Slice_pos_x21(v_s_693_, v___x_690_);
v___x_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_704_, 0, v___x_703_);
return v___x_704_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed(lean_object* v___x_705_, lean_object* v_pat_706_, lean_object* v___x_707_, lean_object* v_s_708_, lean_object* v_x_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(v___x_705_, v_pat_706_, v___x_707_, v_s_708_, v_x_709_);
lean_dec_ref(v_s_708_);
lean_dec(v___x_707_);
lean_dec_ref(v_pat_706_);
lean_dec(v___x_705_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1(lean_object* v_pat_711_){
_start:
{
lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___f_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; 
v___x_712_ = lean_unsigned_to_nat(0u);
v___x_713_ = lean_string_utf8_byte_size(v_pat_711_);
lean_inc_ref(v_pat_711_);
v___f_714_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed), 5, 3);
lean_closure_set(v___f_714_, 0, v___x_713_);
lean_closure_set(v___f_714_, 1, v_pat_711_);
lean_closure_set(v___f_714_, 2, v___x_712_);
v___x_715_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_715_, 0, v_pat_711_);
lean_ctor_set(v___x_715_, 1, v___x_712_);
lean_ctor_set(v___x_715_, 2, v___x_713_);
lean_inc_ref(v___x_715_);
v___x_716_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed), 2, 1);
lean_closure_set(v___x_716_, 0, v___x_715_);
v___x_717_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed), 2, 1);
lean_closure_set(v___x_717_, 0, v___x_715_);
v___x_718_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_718_, 0, v___x_716_);
lean_ctor_set(v___x_718_, 1, v___f_714_);
lean_ctor_set(v___x_718_, 2, v___x_717_);
return v___x_718_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(lean_object* v_pat_719_, lean_object* v_s_720_){
_start:
{
lean_object* v_str_721_; lean_object* v_startInclusive_722_; lean_object* v_endExclusive_723_; lean_object* v_str_724_; lean_object* v_startInclusive_725_; lean_object* v_endExclusive_726_; lean_object* v___x_727_; lean_object* v___x_728_; uint8_t v___x_729_; 
v_str_721_ = lean_ctor_get(v_pat_719_, 0);
v_startInclusive_722_ = lean_ctor_get(v_pat_719_, 1);
v_endExclusive_723_ = lean_ctor_get(v_pat_719_, 2);
v_str_724_ = lean_ctor_get(v_s_720_, 0);
v_startInclusive_725_ = lean_ctor_get(v_s_720_, 1);
v_endExclusive_726_ = lean_ctor_get(v_s_720_, 2);
v___x_727_ = lean_nat_sub(v_endExclusive_723_, v_startInclusive_722_);
v___x_728_ = lean_nat_sub(v_endExclusive_726_, v_startInclusive_725_);
v___x_729_ = lean_nat_dec_le(v___x_727_, v___x_728_);
if (v___x_729_ == 0)
{
lean_dec(v___x_728_);
lean_dec(v___x_727_);
return v___x_729_;
}
else
{
lean_object* v___x_730_; lean_object* v___x_731_; uint8_t v___x_732_; 
v___x_730_ = lean_nat_sub(v___x_728_, v___x_727_);
lean_dec(v___x_728_);
v___x_731_ = lean_nat_add(v_startInclusive_725_, v___x_730_);
lean_dec(v___x_730_);
v___x_732_ = lean_string_memcmp(v_str_724_, v_str_721_, v___x_731_, v_startInclusive_722_, v___x_727_);
lean_dec(v___x_727_);
lean_dec(v___x_731_);
return v___x_732_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed(lean_object* v_pat_733_, lean_object* v_s_734_){
_start:
{
uint8_t v_res_735_; lean_object* v_r_736_; 
v_res_735_ = l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(v_pat_733_, v_s_734_);
lean_dec_ref(v_s_734_);
lean_dec_ref(v_pat_733_);
v_r_736_ = lean_box(v_res_735_);
return v_r_736_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(lean_object* v_pat_737_, lean_object* v_s_738_){
_start:
{
lean_object* v_str_739_; lean_object* v_startInclusive_740_; lean_object* v_endExclusive_741_; lean_object* v_str_742_; lean_object* v_startInclusive_743_; lean_object* v_endExclusive_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; 
v_str_739_ = lean_ctor_get(v_pat_737_, 0);
v_startInclusive_740_ = lean_ctor_get(v_pat_737_, 1);
v_endExclusive_741_ = lean_ctor_get(v_pat_737_, 2);
v_str_742_ = lean_ctor_get(v_s_738_, 0);
v_startInclusive_743_ = lean_ctor_get(v_s_738_, 1);
v_endExclusive_744_ = lean_ctor_get(v_s_738_, 2);
v___x_745_ = lean_nat_sub(v_endExclusive_741_, v_startInclusive_740_);
v___x_746_ = lean_nat_sub(v_endExclusive_744_, v_startInclusive_743_);
v___x_747_ = lean_nat_dec_le(v___x_745_, v___x_746_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; 
lean_dec(v___x_746_);
lean_dec(v___x_745_);
v___x_748_ = lean_box(0);
return v___x_748_;
}
else
{
lean_object* v___x_749_; lean_object* v___x_750_; uint8_t v___x_751_; 
v___x_749_ = lean_nat_sub(v___x_746_, v___x_745_);
lean_dec(v___x_746_);
v___x_750_ = lean_nat_add(v_startInclusive_743_, v___x_749_);
v___x_751_ = lean_string_memcmp(v_str_742_, v_str_739_, v___x_750_, v_startInclusive_740_, v___x_745_);
lean_dec(v___x_745_);
lean_dec(v___x_750_);
if (v___x_751_ == 0)
{
lean_object* v___x_752_; 
lean_dec(v___x_749_);
v___x_752_ = lean_box(0);
return v___x_752_;
}
else
{
lean_object* v___x_753_; lean_object* v___x_754_; 
v___x_753_ = l_String_Slice_pos_x21(v_s_738_, v___x_749_);
lean_dec(v___x_749_);
v___x_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_754_, 0, v___x_753_);
return v___x_754_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed(lean_object* v_pat_755_, lean_object* v_s_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(v_pat_755_, v_s_756_);
lean_dec_ref(v_s_756_);
lean_dec_ref(v_pat_755_);
return v_res_757_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(lean_object* v_pat_758_, lean_object* v_s_759_, lean_object* v_x_760_){
_start:
{
lean_object* v_str_761_; lean_object* v_startInclusive_762_; lean_object* v_endExclusive_763_; lean_object* v_str_764_; lean_object* v_startInclusive_765_; lean_object* v_endExclusive_766_; lean_object* v___x_767_; lean_object* v___x_768_; uint8_t v___x_769_; 
v_str_761_ = lean_ctor_get(v_pat_758_, 0);
v_startInclusive_762_ = lean_ctor_get(v_pat_758_, 1);
v_endExclusive_763_ = lean_ctor_get(v_pat_758_, 2);
v_str_764_ = lean_ctor_get(v_s_759_, 0);
v_startInclusive_765_ = lean_ctor_get(v_s_759_, 1);
v_endExclusive_766_ = lean_ctor_get(v_s_759_, 2);
v___x_767_ = lean_nat_sub(v_endExclusive_763_, v_startInclusive_762_);
v___x_768_ = lean_nat_sub(v_endExclusive_766_, v_startInclusive_765_);
v___x_769_ = lean_nat_dec_le(v___x_767_, v___x_768_);
if (v___x_769_ == 0)
{
lean_object* v___x_770_; 
lean_dec(v___x_768_);
lean_dec(v___x_767_);
v___x_770_ = lean_box(0);
return v___x_770_;
}
else
{
lean_object* v___x_771_; lean_object* v___x_772_; uint8_t v___x_773_; 
v___x_771_ = lean_nat_sub(v___x_768_, v___x_767_);
lean_dec(v___x_768_);
v___x_772_ = lean_nat_add(v_startInclusive_765_, v___x_771_);
v___x_773_ = lean_string_memcmp(v_str_764_, v_str_761_, v___x_772_, v_startInclusive_762_, v___x_767_);
lean_dec(v___x_767_);
lean_dec(v___x_772_);
if (v___x_773_ == 0)
{
lean_object* v___x_774_; 
lean_dec(v___x_771_);
v___x_774_ = lean_box(0);
return v___x_774_;
}
else
{
lean_object* v___x_775_; lean_object* v___x_776_; 
v___x_775_ = l_String_Slice_pos_x21(v_s_759_, v___x_771_);
lean_dec(v___x_771_);
v___x_776_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_776_, 0, v___x_775_);
return v___x_776_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed(lean_object* v_pat_777_, lean_object* v_s_778_, lean_object* v_x_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(v_pat_777_, v_s_778_, v_x_779_);
lean_dec_ref(v_s_778_);
lean_dec_ref(v_pat_777_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern(lean_object* v_pat_781_){
_start:
{
lean_object* v___f_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; 
lean_inc_ref_n(v_pat_781_, 2);
v___f_782_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed), 3, 1);
lean_closure_set(v___f_782_, 0, v_pat_781_);
v___x_783_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed), 2, 1);
lean_closure_set(v___x_783_, 0, v_pat_781_);
v___x_784_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed), 2, 1);
lean_closure_set(v___x_784_, 0, v_pat_781_);
v___x_785_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_785_, 0, v___x_783_);
lean_ctor_set(v___x_785_, 1, v___f_782_);
lean_ctor_set(v___x_785_, 2, v___x_784_);
return v___x_785_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(lean_object* v___x_786_, lean_object* v_pat_787_, lean_object* v___x_788_, lean_object* v_s_789_, lean_object* v_x_790_){
_start:
{
lean_object* v_str_791_; lean_object* v_startInclusive_792_; lean_object* v_endExclusive_793_; lean_object* v___x_794_; uint8_t v___x_795_; 
v_str_791_ = lean_ctor_get(v_s_789_, 0);
v_startInclusive_792_ = lean_ctor_get(v_s_789_, 1);
v_endExclusive_793_ = lean_ctor_get(v_s_789_, 2);
v___x_794_ = lean_nat_sub(v_endExclusive_793_, v_startInclusive_792_);
v___x_795_ = lean_nat_dec_le(v___x_786_, v___x_794_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; 
lean_dec(v___x_794_);
v___x_796_ = lean_box(0);
return v___x_796_;
}
else
{
lean_object* v___x_797_; lean_object* v___x_798_; uint8_t v___x_799_; 
v___x_797_ = lean_nat_sub(v___x_794_, v___x_786_);
lean_dec(v___x_794_);
v___x_798_ = lean_nat_add(v_startInclusive_792_, v___x_797_);
v___x_799_ = lean_string_memcmp(v_str_791_, v_pat_787_, v___x_798_, v___x_788_, v___x_786_);
lean_dec(v___x_798_);
if (v___x_799_ == 0)
{
lean_object* v___x_800_; 
lean_dec(v___x_797_);
v___x_800_ = lean_box(0);
return v___x_800_;
}
else
{
lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_801_ = l_String_Slice_pos_x21(v_s_789_, v___x_797_);
lean_dec(v___x_797_);
v___x_802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_802_, 0, v___x_801_);
return v___x_802_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed(lean_object* v___x_803_, lean_object* v_pat_804_, lean_object* v___x_805_, lean_object* v_s_806_, lean_object* v_x_807_){
_start:
{
lean_object* v_res_808_; 
v_res_808_ = l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(v___x_803_, v_pat_804_, v___x_805_, v_s_806_, v_x_807_);
lean_dec_ref(v_s_806_);
lean_dec(v___x_805_);
lean_dec_ref(v_pat_804_);
lean_dec(v___x_803_);
return v_res_808_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1(lean_object* v_pat_809_){
_start:
{
lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___f_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_810_ = lean_unsigned_to_nat(0u);
v___x_811_ = lean_string_utf8_byte_size(v_pat_809_);
lean_inc_ref(v_pat_809_);
v___f_812_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed), 5, 3);
lean_closure_set(v___f_812_, 0, v___x_811_);
lean_closure_set(v___f_812_, 1, v_pat_809_);
lean_closure_set(v___f_812_, 2, v___x_810_);
v___x_813_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_813_, 0, v_pat_809_);
lean_ctor_set(v___x_813_, 1, v___x_810_);
lean_ctor_set(v___x_813_, 2, v___x_811_);
lean_inc_ref(v___x_813_);
v___x_814_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed), 2, 1);
lean_closure_set(v___x_814_, 0, v___x_813_);
v___x_815_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed), 2, 1);
lean_closure_set(v___x_815_, 0, v___x_813_);
v___x_816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_816_, 0, v___x_814_);
lean_ctor_set(v___x_816_, 1, v___f_812_);
lean_ctor_set(v___x_816_, 2, v___x_815_);
return v___x_816_;
}
}
lean_object* runtime_initialize_Init_Data_String_Pattern_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Pattern_Memcmp(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_FindPos(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_FindPos(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_String_Pattern_String(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Pattern_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Pattern_Memcmp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_String_Pattern_String(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Pattern_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Pattern_Memcmp(uint8_t builtin);
lean_object* initialize_Init_Data_Vector_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_FindPos(uint8_t builtin);
lean_object* initialize_Init_Data_String_Termination(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_FindPos(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_String_Pattern_String(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Pattern_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Pattern_Memcmp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Vector_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Termination(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Pattern_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_String_Pattern_String(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_String_Pattern_String(builtin);
}
#ifdef __cplusplus
}
#endif
