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
case 3:
{
return v_k_97_;
}
default: LEAN_UNREACHABLE();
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
lean_object* v_needle_255_; lean_object* v_table_256_; lean_object* v_stackPos_257_; lean_object* v_needlePos_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_331_; 
v_needle_255_ = lean_ctor_get(v_x_223_, 0);
v_table_256_ = lean_ctor_get(v_x_223_, 1);
v_stackPos_257_ = lean_ctor_get(v_x_223_, 2);
v_needlePos_258_ = lean_ctor_get(v_x_223_, 3);
v_isSharedCheck_331_ = !lean_is_exclusive(v_x_223_);
if (v_isSharedCheck_331_ == 0)
{
v___x_260_ = v_x_223_;
v_isShared_261_ = v_isSharedCheck_331_;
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
v_isShared_261_ = v_isSharedCheck_331_;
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
uint8_t v___x_273_; 
lean_dec(v___x_269_);
lean_del_object(v___x_260_);
lean_dec(v_needlePos_258_);
lean_dec(v_stackPos_257_);
lean_dec_ref(v_table_256_);
lean_dec_ref(v_needle_255_);
v___x_273_ = lean_nat_dec_lt(v_basePos_268_, v___x_271_);
if (v___x_273_ == 0)
{
lean_object* v___x_274_; 
lean_dec(v___x_271_);
lean_dec(v_basePos_268_);
v___x_274_ = lean_box(2);
return v___x_274_;
}
else
{
lean_object* v___x_275_; lean_object* v_res_276_; lean_object* v___x_277_; lean_object* v___x_278_; 
v___x_275_ = l_String_Slice_pos_x21(v_s_222_, v_basePos_268_);
lean_dec(v_basePos_268_);
v_res_276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_276_, 0, v___x_275_);
lean_ctor_set(v_res_276_, 1, v___x_271_);
v___x_277_ = lean_box(3);
v___x_278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_278_, 0, v___x_277_);
lean_ctor_set(v___x_278_, 1, v_res_276_);
return v___x_278_;
}
}
else
{
lean_object* v___x_279_; uint8_t v_stackByte_280_; lean_object* v___x_281_; uint8_t v_patByte_282_; uint8_t v___x_283_; 
lean_dec(v___x_271_);
v___x_279_ = lean_nat_add(v_startInclusive_266_, v_stackPos_257_);
v_stackByte_280_ = lean_string_get_byte_fast(v_str_265_, v___x_279_);
v___x_281_ = lean_nat_add(v_startInclusive_263_, v_needlePos_258_);
v_patByte_282_ = lean_string_get_byte_fast(v_str_262_, v___x_281_);
v___x_283_ = lean_uint8_dec_eq(v_stackByte_280_, v_patByte_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; uint8_t v_decide_285_; 
lean_dec(v___x_269_);
v___x_284_ = lean_unsigned_to_nat(0u);
v_decide_285_ = lean_nat_dec_eq(v_needlePos_258_, v___x_284_);
if (v_decide_285_ == 0)
{
lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v_newNeedlePos_288_; uint8_t v___x_289_; 
v___x_286_ = lean_unsigned_to_nat(1u);
v___x_287_ = lean_nat_sub(v_needlePos_258_, v___x_286_);
lean_dec(v_needlePos_258_);
v_newNeedlePos_288_ = lean_array_fget_borrowed(v_table_256_, v___x_287_);
lean_dec(v___x_287_);
v___x_289_ = lean_nat_dec_eq(v_newNeedlePos_288_, v___x_284_);
if (v___x_289_ == 0)
{
lean_object* v_oldBasePos_290_; lean_object* v___x_291_; lean_object* v_newBasePos_292_; lean_object* v_res_293_; lean_object* v___x_295_; 
lean_inc(v_newNeedlePos_288_);
v_oldBasePos_290_ = l_String_Slice_pos_x21(v_s_222_, v_basePos_268_);
lean_dec(v_basePos_268_);
v___x_291_ = lean_nat_sub(v_stackPos_257_, v_newNeedlePos_288_);
v_newBasePos_292_ = l_String_Slice_pos_x21(v_s_222_, v___x_291_);
lean_dec(v___x_291_);
v_res_293_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_293_, 0, v_oldBasePos_290_);
lean_ctor_set(v_res_293_, 1, v_newBasePos_292_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v_newNeedlePos_288_);
v___x_295_ = v___x_260_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_297_; 
v_reuseFailAlloc_297_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_297_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_297_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_297_, 2, v_stackPos_257_);
lean_ctor_set(v_reuseFailAlloc_297_, 3, v_newNeedlePos_288_);
v___x_295_ = v_reuseFailAlloc_297_;
goto v_reusejp_294_;
}
v_reusejp_294_:
{
lean_object* v___x_296_; 
v___x_296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
lean_ctor_set(v___x_296_, 1, v_res_293_);
return v___x_296_;
}
}
else
{
lean_object* v_basePos_298_; lean_object* v_nextStackPos_299_; lean_object* v_res_300_; lean_object* v___x_302_; 
v_basePos_298_ = l_String_Slice_pos_x21(v_s_222_, v_basePos_268_);
lean_dec(v_basePos_268_);
v_nextStackPos_299_ = l_String_Slice_posGE___redArg(v_s_222_, v_stackPos_257_);
lean_inc(v_nextStackPos_299_);
v_res_300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_300_, 0, v_basePos_298_);
lean_ctor_set(v_res_300_, 1, v_nextStackPos_299_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v___x_284_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_299_);
v___x_302_ = v___x_260_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_304_, 2, v_nextStackPos_299_);
lean_ctor_set(v_reuseFailAlloc_304_, 3, v___x_284_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
lean_object* v___x_303_; 
v___x_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_303_, 0, v___x_302_);
lean_ctor_set(v___x_303_, 1, v_res_300_);
return v___x_303_;
}
}
}
else
{
lean_object* v_basePos_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v_nextStackPos_308_; lean_object* v_res_309_; lean_object* v___x_311_; 
lean_dec(v_basePos_268_);
lean_dec(v_needlePos_258_);
v_basePos_305_ = l_String_Slice_pos_x21(v_s_222_, v_stackPos_257_);
v___x_306_ = lean_unsigned_to_nat(1u);
v___x_307_ = lean_nat_add(v_stackPos_257_, v___x_306_);
lean_dec(v_stackPos_257_);
v_nextStackPos_308_ = l_String_Slice_posGE___redArg(v_s_222_, v___x_307_);
lean_inc(v_nextStackPos_308_);
v_res_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_309_, 0, v_basePos_305_);
lean_ctor_set(v_res_309_, 1, v_nextStackPos_308_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v___x_284_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_308_);
v___x_311_ = v___x_260_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_313_, 2, v_nextStackPos_308_);
lean_ctor_set(v_reuseFailAlloc_313_, 3, v___x_284_);
v___x_311_ = v_reuseFailAlloc_313_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
lean_object* v___x_312_; 
v___x_312_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_312_, 0, v___x_311_);
lean_ctor_set(v___x_312_, 1, v_res_309_);
return v___x_312_;
}
}
}
else
{
lean_object* v___x_314_; lean_object* v_nextStackPos_315_; lean_object* v_nextNeedlePos_316_; uint8_t v_decide_317_; 
lean_dec(v_basePos_268_);
v___x_314_ = lean_unsigned_to_nat(1u);
v_nextStackPos_315_ = lean_nat_add(v_stackPos_257_, v___x_314_);
lean_dec(v_stackPos_257_);
v_nextNeedlePos_316_ = lean_nat_add(v_needlePos_258_, v___x_314_);
lean_dec(v_needlePos_258_);
v_decide_317_ = lean_nat_dec_eq(v_nextNeedlePos_316_, v___x_269_);
lean_dec(v___x_269_);
if (v_decide_317_ == 0)
{
lean_object* v___x_319_; 
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v_nextNeedlePos_316_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_315_);
v___x_319_ = v___x_260_;
goto v_reusejp_318_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_321_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_321_, 2, v_nextStackPos_315_);
lean_ctor_set(v_reuseFailAlloc_321_, 3, v_nextNeedlePos_316_);
v___x_319_ = v_reuseFailAlloc_321_;
goto v_reusejp_318_;
}
v_reusejp_318_:
{
lean_object* v___x_320_; 
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
return v___x_320_;
}
}
else
{
lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v_res_325_; lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_322_ = lean_nat_sub(v_nextStackPos_315_, v_nextNeedlePos_316_);
lean_dec(v_nextNeedlePos_316_);
v___x_323_ = l_String_Slice_pos_x21(v_s_222_, v___x_322_);
lean_dec(v___x_322_);
v___x_324_ = l_String_Slice_pos_x21(v_s_222_, v_nextStackPos_315_);
v_res_325_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_325_, 0, v___x_323_);
lean_ctor_set(v_res_325_, 1, v___x_324_);
v___x_326_ = lean_unsigned_to_nat(0u);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 3, v___x_326_);
lean_ctor_set(v___x_260_, 2, v_nextStackPos_315_);
v___x_328_ = v___x_260_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_needle_255_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_table_256_);
lean_ctor_set(v_reuseFailAlloc_330_, 2, v_nextStackPos_315_);
lean_ctor_set(v_reuseFailAlloc_330_, 3, v___x_326_);
v___x_328_ = v_reuseFailAlloc_330_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
lean_object* v___x_329_; 
v___x_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_329_, 0, v___x_328_);
lean_ctor_set(v___x_329_, 1, v_res_325_);
return v___x_329_;
}
}
}
}
}
}
case 3:
{
lean_object* v___x_332_; 
v___x_332_ = lean_box(2);
return v___x_332_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0___boxed(lean_object* v_s_333_, lean_object* v_x_334_){
_start:
{
lean_object* v_res_335_; 
v_res_335_ = l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0(v_s_333_, v_x_334_);
lean_dec_ref(v_s_333_);
return v_res_335_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep(lean_object* v_s_336_){
_start:
{
lean_object* v___f_337_; 
v___f_337_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorIdSearchStep___lam__0___boxed), 2, 1);
lean_closure_set(v___f_337_, 0, v_s_336_);
return v___f_337_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption(lean_object* v_s_338_, lean_object* v_x_339_){
_start:
{
switch(lean_obj_tag(v_x_339_))
{
case 0:
{
lean_object* v_pos_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_350_; 
v_pos_340_ = lean_ctor_get(v_x_339_, 0);
v_isSharedCheck_350_ = !lean_is_exclusive(v_x_339_);
if (v_isSharedCheck_350_ == 0)
{
v___x_342_ = v_x_339_;
v_isShared_343_ = v_isSharedCheck_350_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_pos_340_);
lean_dec(v_x_339_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_350_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; lean_object* v___x_348_; 
v___x_344_ = l_String_Slice_Pos_remainingBytes(v_s_338_, v_pos_340_);
lean_dec(v_pos_340_);
v___x_345_ = lean_unsigned_to_nat(1u);
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v___x_344_);
lean_ctor_set(v___x_346_, 1, v___x_345_);
if (v_isShared_343_ == 0)
{
lean_ctor_set_tag(v___x_342_, 1);
lean_ctor_set(v___x_342_, 0, v___x_346_);
v___x_348_ = v___x_342_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v___x_346_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
return v___x_348_;
}
}
}
case 1:
{
lean_object* v_pos_351_; lean_object* v___x_353_; uint8_t v_isShared_354_; uint8_t v_isSharedCheck_361_; 
v_pos_351_ = lean_ctor_get(v_x_339_, 0);
v_isSharedCheck_361_ = !lean_is_exclusive(v_x_339_);
if (v_isSharedCheck_361_ == 0)
{
v___x_353_ = v_x_339_;
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
else
{
lean_inc(v_pos_351_);
lean_dec(v_x_339_);
v___x_353_ = lean_box(0);
v_isShared_354_ = v_isSharedCheck_361_;
goto v_resetjp_352_;
}
v_resetjp_352_:
{
lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_355_ = l_String_Slice_Pos_remainingBytes(v_s_338_, v_pos_351_);
lean_dec(v_pos_351_);
v___x_356_ = lean_unsigned_to_nat(0u);
v___x_357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_357_, 0, v___x_355_);
lean_ctor_set(v___x_357_, 1, v___x_356_);
if (v_isShared_354_ == 0)
{
lean_ctor_set(v___x_353_, 0, v___x_357_);
v___x_359_ = v___x_353_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_360_; 
v_reuseFailAlloc_360_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_360_, 0, v___x_357_);
v___x_359_ = v_reuseFailAlloc_360_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
return v___x_359_;
}
}
}
case 2:
{
lean_object* v_stackPos_362_; lean_object* v_needlePos_363_; lean_object* v_startInclusive_364_; lean_object* v_endExclusive_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; 
v_stackPos_362_ = lean_ctor_get(v_x_339_, 2);
lean_inc(v_stackPos_362_);
v_needlePos_363_ = lean_ctor_get(v_x_339_, 3);
lean_inc(v_needlePos_363_);
lean_dec_ref_known(v_x_339_, 4);
v_startInclusive_364_ = lean_ctor_get(v_s_338_, 1);
v_endExclusive_365_ = lean_ctor_get(v_s_338_, 2);
v___x_366_ = lean_nat_sub(v_endExclusive_365_, v_startInclusive_364_);
v___x_367_ = lean_nat_sub(v___x_366_, v_stackPos_362_);
lean_dec(v_stackPos_362_);
lean_dec(v___x_366_);
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v___x_367_);
lean_ctor_set(v___x_368_, 1, v_needlePos_363_);
v___x_369_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_369_, 0, v___x_368_);
return v___x_369_;
}
case 3:
{
lean_object* v___x_370_; 
v___x_370_ = lean_box(0);
return v___x_370_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption___boxed(lean_object* v_s_371_, lean_object* v_x_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_toOption(v_s_371_, v_x_372_);
lean_dec_ref(v_s_371_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg(){
_start:
{
lean_object* v___x_375_; 
v___x_375_ = lean_box(0);
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg___boxed(lean_object* v___dummy_376_){
_start:
{
lean_object* v_res_377_; 
v_res_377_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___redArg();
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation(lean_object* v_s_378_){
_start:
{
lean_object* v___x_379_; 
v___x_379_ = lean_box(0);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation___boxed(lean_object* v_s_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_instWellFoundedRelation(v_s_380_);
lean_dec_ref(v_s_380_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_383_; 
v___x_383_ = lean_box(0);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg___boxed(lean_object* v___dummy_384_){
_start:
{
lean_object* v_res_385_; 
v_res_385_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg();
return v_res_385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(lean_object* v_s_386_){
_start:
{
lean_object* v___x_387_; 
v___x_387_ = lean_box(0);
return v___x_387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___boxed(lean_object* v_s_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(v_s_388_);
lean_dec_ref(v_s_388_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0(lean_object* v___y_390_, lean_object* v_acc_391_, lean_object* v_recur_392_, lean_object* v_s_393_){
_start:
{
switch(lean_obj_tag(v_s_393_))
{
case 0:
{
lean_object* v_it_394_; lean_object* v_out_395_; lean_object* v_val_396_; 
v_it_394_ = lean_ctor_get(v_s_393_, 0);
lean_inc(v_it_394_);
v_out_395_ = lean_ctor_get(v_s_393_, 1);
lean_inc(v_out_395_);
lean_dec_ref_known(v_s_393_, 2);
v_val_396_ = lean_apply_3(v___y_390_, v_out_395_, lean_box(0), v_acc_391_);
if (lean_ptr_tag(v_val_396_) == 0)
{
lean_object* v_a_397_; 
lean_dec(v_it_394_);
lean_dec(v_recur_392_);
v_a_397_ = lean_ctor_get(v_val_396_, 0);
lean_inc(v_a_397_);
lean_dec_ref_known(v_val_396_, 1);
return v_a_397_;
}
else
{
lean_object* v_a_398_; lean_object* v___x_399_; 
v_a_398_ = lean_ctor_get(v_val_396_, 0);
lean_inc(v_a_398_);
lean_dec_ref_known(v_val_396_, 1);
v___x_399_ = lean_apply_4(v_recur_392_, v_it_394_, v_a_398_, lean_box(0), lean_box(0));
return v___x_399_;
}
}
case 1:
{
lean_object* v_it_400_; lean_object* v___x_401_; 
lean_dec_ref(v___y_390_);
v_it_400_ = lean_ctor_get(v_s_393_, 0);
lean_inc(v_it_400_);
lean_dec_ref_known(v_s_393_, 1);
v___x_401_ = lean_apply_4(v_recur_392_, v_it_400_, v_acc_391_, lean_box(0), lean_box(0));
return v___x_401_;
}
case 2:
{
lean_dec(v_recur_392_);
lean_dec_ref(v___y_390_);
return v_acc_391_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(lean_object* v___y_402_, lean_object* v_s_403_, lean_object* v_lift_404_, lean_object* v_it_405_, lean_object* v_acc_406_, lean_object* v_hP_407_, lean_object* v_recur_408_){
_start:
{
lean_object* v___f_409_; 
v___f_409_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0), 4, 3);
lean_closure_set(v___f_409_, 0, v___y_402_);
lean_closure_set(v___f_409_, 1, v_acc_406_);
lean_closure_set(v___f_409_, 2, v_recur_408_);
switch(lean_obj_tag(v_it_405_))
{
case 0:
{
lean_object* v_pos_410_; lean_object* v___x_412_; uint8_t v_isShared_413_; uint8_t v_isSharedCheck_427_; 
v_pos_410_ = lean_ctor_get(v_it_405_, 0);
v_isSharedCheck_427_ = !lean_is_exclusive(v_it_405_);
if (v_isSharedCheck_427_ == 0)
{
v___x_412_ = v_it_405_;
v_isShared_413_ = v_isSharedCheck_427_;
goto v_resetjp_411_;
}
else
{
lean_inc(v_pos_410_);
lean_dec(v_it_405_);
v___x_412_ = lean_box(0);
v_isShared_413_ = v_isSharedCheck_427_;
goto v_resetjp_411_;
}
v_resetjp_411_:
{
lean_object* v_res_414_; lean_object* v_startInclusive_415_; lean_object* v_endExclusive_416_; lean_object* v___x_417_; uint8_t v_decide_418_; 
lean_inc_n(v_pos_410_, 2);
v_res_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_414_, 0, v_pos_410_);
lean_ctor_set(v_res_414_, 1, v_pos_410_);
v_startInclusive_415_ = lean_ctor_get(v_s_403_, 1);
v_endExclusive_416_ = lean_ctor_get(v_s_403_, 2);
v___x_417_ = lean_nat_sub(v_endExclusive_416_, v_startInclusive_415_);
v_decide_418_ = lean_nat_dec_eq(v_pos_410_, v___x_417_);
lean_dec(v___x_417_);
if (v_decide_418_ == 0)
{
lean_object* v___x_420_; 
if (v_isShared_413_ == 0)
{
lean_ctor_set_tag(v___x_412_, 1);
v___x_420_ = v___x_412_;
goto v_reusejp_419_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v_pos_410_);
v___x_420_ = v_reuseFailAlloc_423_;
goto v_reusejp_419_;
}
v_reusejp_419_:
{
lean_object* v___x_421_; lean_object* v___x_422_; 
v___x_421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_421_, 0, v___x_420_);
lean_ctor_set(v___x_421_, 1, v_res_414_);
v___x_422_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_421_);
return v___x_422_;
}
}
else
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; 
lean_del_object(v___x_412_);
lean_dec(v_pos_410_);
v___x_424_ = lean_box(3);
v___x_425_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_425_, 0, v___x_424_);
lean_ctor_set(v___x_425_, 1, v_res_414_);
v___x_426_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_425_);
return v___x_426_;
}
}
}
case 1:
{
lean_object* v_pos_428_; lean_object* v___x_430_; uint8_t v_isShared_431_; uint8_t v_isSharedCheck_443_; 
v_pos_428_ = lean_ctor_get(v_it_405_, 0);
v_isSharedCheck_443_ = !lean_is_exclusive(v_it_405_);
if (v_isSharedCheck_443_ == 0)
{
v___x_430_ = v_it_405_;
v_isShared_431_ = v_isSharedCheck_443_;
goto v_resetjp_429_;
}
else
{
lean_inc(v_pos_428_);
lean_dec(v_it_405_);
v___x_430_ = lean_box(0);
v_isShared_431_ = v_isSharedCheck_443_;
goto v_resetjp_429_;
}
v_resetjp_429_:
{
lean_object* v_str_432_; lean_object* v_startInclusive_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v_res_437_; lean_object* v___x_439_; 
v_str_432_ = lean_ctor_get(v_s_403_, 0);
v_startInclusive_433_ = lean_ctor_get(v_s_403_, 1);
v___x_434_ = lean_nat_add(v_startInclusive_433_, v_pos_428_);
v___x_435_ = lean_string_utf8_next_fast(v_str_432_, v___x_434_);
lean_dec(v___x_434_);
v___x_436_ = lean_nat_sub(v___x_435_, v_startInclusive_433_);
lean_inc(v___x_436_);
v_res_437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_437_, 0, v_pos_428_);
lean_ctor_set(v_res_437_, 1, v___x_436_);
if (v_isShared_431_ == 0)
{
lean_ctor_set_tag(v___x_430_, 0);
lean_ctor_set(v___x_430_, 0, v___x_436_);
v___x_439_ = v___x_430_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_436_);
v___x_439_ = v_reuseFailAlloc_442_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_440_; lean_object* v___x_441_; 
v___x_440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
lean_ctor_set(v___x_440_, 1, v_res_437_);
v___x_441_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_440_);
return v___x_441_;
}
}
}
case 2:
{
lean_object* v_needle_444_; lean_object* v_table_445_; lean_object* v_stackPos_446_; lean_object* v_needlePos_447_; lean_object* v___x_449_; uint8_t v_isShared_450_; uint8_t v_isSharedCheck_527_; 
v_needle_444_ = lean_ctor_get(v_it_405_, 0);
v_table_445_ = lean_ctor_get(v_it_405_, 1);
v_stackPos_446_ = lean_ctor_get(v_it_405_, 2);
v_needlePos_447_ = lean_ctor_get(v_it_405_, 3);
v_isSharedCheck_527_ = !lean_is_exclusive(v_it_405_);
if (v_isSharedCheck_527_ == 0)
{
v___x_449_ = v_it_405_;
v_isShared_450_ = v_isSharedCheck_527_;
goto v_resetjp_448_;
}
else
{
lean_inc(v_needlePos_447_);
lean_inc(v_stackPos_446_);
lean_inc(v_table_445_);
lean_inc(v_needle_444_);
lean_dec(v_it_405_);
v___x_449_ = lean_box(0);
v_isShared_450_ = v_isSharedCheck_527_;
goto v_resetjp_448_;
}
v_resetjp_448_:
{
lean_object* v_str_451_; lean_object* v_startInclusive_452_; lean_object* v_endExclusive_453_; lean_object* v_str_454_; lean_object* v_startInclusive_455_; lean_object* v_endExclusive_456_; lean_object* v_basePos_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v_str_451_ = lean_ctor_get(v_needle_444_, 0);
v_startInclusive_452_ = lean_ctor_get(v_needle_444_, 1);
v_endExclusive_453_ = lean_ctor_get(v_needle_444_, 2);
v_str_454_ = lean_ctor_get(v_s_403_, 0);
v_startInclusive_455_ = lean_ctor_get(v_s_403_, 1);
v_endExclusive_456_ = lean_ctor_get(v_s_403_, 2);
v_basePos_457_ = lean_nat_sub(v_stackPos_446_, v_needlePos_447_);
v___x_458_ = lean_nat_sub(v_endExclusive_453_, v_startInclusive_452_);
v___x_459_ = lean_nat_add(v_basePos_457_, v___x_458_);
v___x_460_ = lean_nat_sub(v_endExclusive_456_, v_startInclusive_455_);
v___x_461_ = lean_nat_dec_le(v___x_459_, v___x_460_);
lean_dec(v___x_459_);
if (v___x_461_ == 0)
{
uint8_t v___x_462_; 
lean_dec(v___x_458_);
lean_del_object(v___x_449_);
lean_dec(v_needlePos_447_);
lean_dec(v_stackPos_446_);
lean_dec_ref(v_table_445_);
lean_dec_ref(v_needle_444_);
v___x_462_ = lean_nat_dec_lt(v_basePos_457_, v___x_460_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; lean_object* v___x_464_; 
lean_dec(v___x_460_);
lean_dec(v_basePos_457_);
v___x_463_ = lean_box(2);
v___x_464_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_463_);
return v___x_464_;
}
else
{
lean_object* v___x_465_; lean_object* v_res_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_465_ = l_String_Slice_pos_x21(v_s_403_, v_basePos_457_);
lean_dec(v_basePos_457_);
v_res_466_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_466_, 0, v___x_465_);
lean_ctor_set(v_res_466_, 1, v___x_460_);
v___x_467_ = lean_box(3);
v___x_468_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_468_, 0, v___x_467_);
lean_ctor_set(v___x_468_, 1, v_res_466_);
v___x_469_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_468_);
return v___x_469_;
}
}
else
{
lean_object* v___x_470_; uint8_t v_stackByte_471_; lean_object* v___x_472_; uint8_t v_patByte_473_; uint8_t v___x_474_; 
lean_dec(v___x_460_);
v___x_470_ = lean_nat_add(v_startInclusive_455_, v_stackPos_446_);
v_stackByte_471_ = lean_string_get_byte_fast(v_str_454_, v___x_470_);
v___x_472_ = lean_nat_add(v_startInclusive_452_, v_needlePos_447_);
v_patByte_473_ = lean_string_get_byte_fast(v_str_451_, v___x_472_);
v___x_474_ = lean_uint8_dec_eq(v_stackByte_471_, v_patByte_473_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; uint8_t v_decide_476_; 
lean_dec(v___x_458_);
v___x_475_ = lean_unsigned_to_nat(0u);
v_decide_476_ = lean_nat_dec_eq(v_needlePos_447_, v___x_475_);
if (v_decide_476_ == 0)
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v_newNeedlePos_479_; uint8_t v___x_480_; 
v___x_477_ = lean_unsigned_to_nat(1u);
v___x_478_ = lean_nat_sub(v_needlePos_447_, v___x_477_);
lean_dec(v_needlePos_447_);
v_newNeedlePos_479_ = lean_array_fget_borrowed(v_table_445_, v___x_478_);
lean_dec(v___x_478_);
v___x_480_ = lean_nat_dec_eq(v_newNeedlePos_479_, v___x_475_);
if (v___x_480_ == 0)
{
lean_object* v_oldBasePos_481_; lean_object* v___x_482_; lean_object* v_newBasePos_483_; lean_object* v_res_484_; lean_object* v___x_486_; 
lean_inc(v_newNeedlePos_479_);
v_oldBasePos_481_ = l_String_Slice_pos_x21(v_s_403_, v_basePos_457_);
lean_dec(v_basePos_457_);
v___x_482_ = lean_nat_sub(v_stackPos_446_, v_newNeedlePos_479_);
v_newBasePos_483_ = l_String_Slice_pos_x21(v_s_403_, v___x_482_);
lean_dec(v___x_482_);
v_res_484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_484_, 0, v_oldBasePos_481_);
lean_ctor_set(v_res_484_, 1, v_newBasePos_483_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 3, v_newNeedlePos_479_);
v___x_486_ = v___x_449_;
goto v_reusejp_485_;
}
else
{
lean_object* v_reuseFailAlloc_489_; 
v_reuseFailAlloc_489_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_489_, 0, v_needle_444_);
lean_ctor_set(v_reuseFailAlloc_489_, 1, v_table_445_);
lean_ctor_set(v_reuseFailAlloc_489_, 2, v_stackPos_446_);
lean_ctor_set(v_reuseFailAlloc_489_, 3, v_newNeedlePos_479_);
v___x_486_ = v_reuseFailAlloc_489_;
goto v_reusejp_485_;
}
v_reusejp_485_:
{
lean_object* v___x_487_; lean_object* v___x_488_; 
v___x_487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_487_, 0, v___x_486_);
lean_ctor_set(v___x_487_, 1, v_res_484_);
v___x_488_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_487_);
return v___x_488_;
}
}
else
{
lean_object* v_basePos_490_; lean_object* v_nextStackPos_491_; lean_object* v_res_492_; lean_object* v___x_494_; 
v_basePos_490_ = l_String_Slice_pos_x21(v_s_403_, v_basePos_457_);
lean_dec(v_basePos_457_);
v_nextStackPos_491_ = l_String_Slice_posGE___redArg(v_s_403_, v_stackPos_446_);
lean_inc(v_nextStackPos_491_);
v_res_492_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_492_, 0, v_basePos_490_);
lean_ctor_set(v_res_492_, 1, v_nextStackPos_491_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 3, v___x_475_);
lean_ctor_set(v___x_449_, 2, v_nextStackPos_491_);
v___x_494_ = v___x_449_;
goto v_reusejp_493_;
}
else
{
lean_object* v_reuseFailAlloc_497_; 
v_reuseFailAlloc_497_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_497_, 0, v_needle_444_);
lean_ctor_set(v_reuseFailAlloc_497_, 1, v_table_445_);
lean_ctor_set(v_reuseFailAlloc_497_, 2, v_nextStackPos_491_);
lean_ctor_set(v_reuseFailAlloc_497_, 3, v___x_475_);
v___x_494_ = v_reuseFailAlloc_497_;
goto v_reusejp_493_;
}
v_reusejp_493_:
{
lean_object* v___x_495_; lean_object* v___x_496_; 
v___x_495_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_495_, 0, v___x_494_);
lean_ctor_set(v___x_495_, 1, v_res_492_);
v___x_496_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_495_);
return v___x_496_;
}
}
}
else
{
lean_object* v_basePos_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v_nextStackPos_501_; lean_object* v_res_502_; lean_object* v___x_504_; 
lean_dec(v_basePos_457_);
lean_dec(v_needlePos_447_);
v_basePos_498_ = l_String_Slice_pos_x21(v_s_403_, v_stackPos_446_);
v___x_499_ = lean_unsigned_to_nat(1u);
v___x_500_ = lean_nat_add(v_stackPos_446_, v___x_499_);
lean_dec(v_stackPos_446_);
v_nextStackPos_501_ = l_String_Slice_posGE___redArg(v_s_403_, v___x_500_);
lean_inc(v_nextStackPos_501_);
v_res_502_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_502_, 0, v_basePos_498_);
lean_ctor_set(v_res_502_, 1, v_nextStackPos_501_);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 3, v___x_475_);
lean_ctor_set(v___x_449_, 2, v_nextStackPos_501_);
v___x_504_ = v___x_449_;
goto v_reusejp_503_;
}
else
{
lean_object* v_reuseFailAlloc_507_; 
v_reuseFailAlloc_507_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_507_, 0, v_needle_444_);
lean_ctor_set(v_reuseFailAlloc_507_, 1, v_table_445_);
lean_ctor_set(v_reuseFailAlloc_507_, 2, v_nextStackPos_501_);
lean_ctor_set(v_reuseFailAlloc_507_, 3, v___x_475_);
v___x_504_ = v_reuseFailAlloc_507_;
goto v_reusejp_503_;
}
v_reusejp_503_:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_505_, 0, v___x_504_);
lean_ctor_set(v___x_505_, 1, v_res_502_);
v___x_506_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_505_);
return v___x_506_;
}
}
}
else
{
lean_object* v___x_508_; lean_object* v_nextStackPos_509_; lean_object* v_nextNeedlePos_510_; uint8_t v_decide_511_; 
lean_dec(v_basePos_457_);
v___x_508_ = lean_unsigned_to_nat(1u);
v_nextStackPos_509_ = lean_nat_add(v_stackPos_446_, v___x_508_);
lean_dec(v_stackPos_446_);
v_nextNeedlePos_510_ = lean_nat_add(v_needlePos_447_, v___x_508_);
lean_dec(v_needlePos_447_);
v_decide_511_ = lean_nat_dec_eq(v_nextNeedlePos_510_, v___x_458_);
lean_dec(v___x_458_);
if (v_decide_511_ == 0)
{
lean_object* v___x_513_; 
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 3, v_nextNeedlePos_510_);
lean_ctor_set(v___x_449_, 2, v_nextStackPos_509_);
v___x_513_ = v___x_449_;
goto v_reusejp_512_;
}
else
{
lean_object* v_reuseFailAlloc_516_; 
v_reuseFailAlloc_516_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_516_, 0, v_needle_444_);
lean_ctor_set(v_reuseFailAlloc_516_, 1, v_table_445_);
lean_ctor_set(v_reuseFailAlloc_516_, 2, v_nextStackPos_509_);
lean_ctor_set(v_reuseFailAlloc_516_, 3, v_nextNeedlePos_510_);
v___x_513_ = v_reuseFailAlloc_516_;
goto v_reusejp_512_;
}
v_reusejp_512_:
{
lean_object* v___x_514_; lean_object* v___x_515_; 
v___x_514_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_514_, 0, v___x_513_);
v___x_515_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_514_);
return v___x_515_;
}
}
else
{
lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v_res_520_; lean_object* v___x_521_; lean_object* v___x_523_; 
v___x_517_ = lean_nat_sub(v_nextStackPos_509_, v_nextNeedlePos_510_);
lean_dec(v_nextNeedlePos_510_);
v___x_518_ = l_String_Slice_pos_x21(v_s_403_, v___x_517_);
lean_dec(v___x_517_);
v___x_519_ = l_String_Slice_pos_x21(v_s_403_, v_nextStackPos_509_);
v_res_520_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_520_, 0, v___x_518_);
lean_ctor_set(v_res_520_, 1, v___x_519_);
v___x_521_ = lean_unsigned_to_nat(0u);
if (v_isShared_450_ == 0)
{
lean_ctor_set(v___x_449_, 3, v___x_521_);
lean_ctor_set(v___x_449_, 2, v_nextStackPos_509_);
v___x_523_ = v___x_449_;
goto v_reusejp_522_;
}
else
{
lean_object* v_reuseFailAlloc_526_; 
v_reuseFailAlloc_526_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_526_, 0, v_needle_444_);
lean_ctor_set(v_reuseFailAlloc_526_, 1, v_table_445_);
lean_ctor_set(v_reuseFailAlloc_526_, 2, v_nextStackPos_509_);
lean_ctor_set(v_reuseFailAlloc_526_, 3, v___x_521_);
v___x_523_ = v_reuseFailAlloc_526_;
goto v_reusejp_522_;
}
v_reusejp_522_:
{
lean_object* v___x_524_; lean_object* v___x_525_; 
v___x_524_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_524_, 0, v___x_523_);
lean_ctor_set(v___x_524_, 1, v_res_520_);
v___x_525_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_524_);
return v___x_525_;
}
}
}
}
}
}
case 3:
{
lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_528_ = lean_box(2);
v___x_529_ = lean_apply_4(v_lift_404_, lean_box(0), lean_box(0), v___f_409_, v___x_528_);
return v___x_529_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed(lean_object* v___y_530_, lean_object* v_s_531_, lean_object* v_lift_532_, lean_object* v_it_533_, lean_object* v_acc_534_, lean_object* v_hP_535_, lean_object* v_recur_536_){
_start:
{
lean_object* v_res_537_; 
v_res_537_ = l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(v___y_530_, v_s_531_, v_lift_532_, v_it_533_, v_acc_534_, v_hP_535_, v_recur_536_);
lean_dec_ref(v_s_531_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2(lean_object* v_s_538_, lean_object* v_lift_539_, lean_object* v_00_u03b3_540_, lean_object* v_Pl_541_, lean_object* v_it_542_, lean_object* v_init_543_, lean_object* v___y_544_){
_start:
{
lean_object* v___f_545_; lean_object* v___x_546_; 
v___f_545_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed), 7, 3);
lean_closure_set(v___f_545_, 0, v___y_544_);
lean_closure_set(v___f_545_, 1, v_s_538_);
lean_closure_set(v___f_545_, 2, v_lift_539_);
v___x_546_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_545_, v_it_542_, v_init_543_, lean_box(0));
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep(lean_object* v_s_547_){
_start:
{
lean_object* v___f_548_; 
v___f_548_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2), 7, 1);
lean_closure_set(v___f_548_, 0, v_s_547_);
return v___f_548_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher(lean_object* v_pat_549_){
_start:
{
lean_object* v___x_550_; 
v___x_550_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed), 2, 1);
lean_closure_set(v___x_550_, 0, v_pat_549_);
return v___x_550_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(lean_object* v_pat_551_, lean_object* v_s_552_){
_start:
{
lean_object* v_str_553_; lean_object* v_startInclusive_554_; lean_object* v_endExclusive_555_; lean_object* v_str_556_; lean_object* v_startInclusive_557_; lean_object* v_endExclusive_558_; lean_object* v___x_559_; lean_object* v___x_560_; uint8_t v___x_561_; 
v_str_553_ = lean_ctor_get(v_pat_551_, 0);
v_startInclusive_554_ = lean_ctor_get(v_pat_551_, 1);
v_endExclusive_555_ = lean_ctor_get(v_pat_551_, 2);
v_str_556_ = lean_ctor_get(v_s_552_, 0);
v_startInclusive_557_ = lean_ctor_get(v_s_552_, 1);
v_endExclusive_558_ = lean_ctor_get(v_s_552_, 2);
v___x_559_ = lean_nat_sub(v_endExclusive_555_, v_startInclusive_554_);
v___x_560_ = lean_nat_sub(v_endExclusive_558_, v_startInclusive_557_);
v___x_561_ = lean_nat_dec_le(v___x_559_, v___x_560_);
lean_dec(v___x_560_);
if (v___x_561_ == 0)
{
lean_dec(v___x_559_);
return v___x_561_;
}
else
{
uint8_t v___x_562_; 
v___x_562_ = lean_string_memcmp(v_str_556_, v_str_553_, v_startInclusive_557_, v_startInclusive_554_, v___x_559_);
lean_dec(v___x_559_);
return v___x_562_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed(lean_object* v_pat_563_, lean_object* v_s_564_){
_start:
{
uint8_t v_res_565_; lean_object* v_r_566_; 
v_res_565_ = l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(v_pat_563_, v_s_564_);
lean_dec_ref(v_s_564_);
lean_dec_ref(v_pat_563_);
v_r_566_ = lean_box(v_res_565_);
return v_r_566_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(lean_object* v_pat_567_, lean_object* v_s_568_){
_start:
{
lean_object* v_str_569_; lean_object* v_startInclusive_570_; lean_object* v_endExclusive_571_; lean_object* v_str_572_; lean_object* v_startInclusive_573_; lean_object* v_endExclusive_574_; lean_object* v___x_575_; lean_object* v___x_576_; uint8_t v___x_577_; 
v_str_569_ = lean_ctor_get(v_pat_567_, 0);
v_startInclusive_570_ = lean_ctor_get(v_pat_567_, 1);
v_endExclusive_571_ = lean_ctor_get(v_pat_567_, 2);
v_str_572_ = lean_ctor_get(v_s_568_, 0);
v_startInclusive_573_ = lean_ctor_get(v_s_568_, 1);
v_endExclusive_574_ = lean_ctor_get(v_s_568_, 2);
v___x_575_ = lean_nat_sub(v_endExclusive_571_, v_startInclusive_570_);
v___x_576_ = lean_nat_sub(v_endExclusive_574_, v_startInclusive_573_);
v___x_577_ = lean_nat_dec_le(v___x_575_, v___x_576_);
lean_dec(v___x_576_);
if (v___x_577_ == 0)
{
lean_object* v___x_578_; 
lean_dec(v___x_575_);
v___x_578_ = lean_box(0);
return v___x_578_;
}
else
{
uint8_t v___x_579_; 
v___x_579_ = lean_string_memcmp(v_str_572_, v_str_569_, v_startInclusive_573_, v_startInclusive_570_, v___x_575_);
if (v___x_579_ == 0)
{
lean_object* v___x_580_; 
lean_dec(v___x_575_);
v___x_580_ = lean_box(0);
return v___x_580_;
}
else
{
lean_object* v___x_581_; lean_object* v___x_582_; 
v___x_581_ = l_String_Slice_pos_x21(v_s_568_, v___x_575_);
lean_dec(v___x_575_);
v___x_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_582_, 0, v___x_581_);
return v___x_582_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed(lean_object* v_pat_583_, lean_object* v_s_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(v_pat_583_, v_s_584_);
lean_dec_ref(v_s_584_);
lean_dec_ref(v_pat_583_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(lean_object* v_pat_586_, lean_object* v_s_587_, lean_object* v_x_588_){
_start:
{
lean_object* v_str_589_; lean_object* v_startInclusive_590_; lean_object* v_endExclusive_591_; lean_object* v_str_592_; lean_object* v_startInclusive_593_; lean_object* v_endExclusive_594_; lean_object* v___x_595_; lean_object* v___x_596_; uint8_t v___x_597_; 
v_str_589_ = lean_ctor_get(v_pat_586_, 0);
v_startInclusive_590_ = lean_ctor_get(v_pat_586_, 1);
v_endExclusive_591_ = lean_ctor_get(v_pat_586_, 2);
v_str_592_ = lean_ctor_get(v_s_587_, 0);
v_startInclusive_593_ = lean_ctor_get(v_s_587_, 1);
v_endExclusive_594_ = lean_ctor_get(v_s_587_, 2);
v___x_595_ = lean_nat_sub(v_endExclusive_591_, v_startInclusive_590_);
v___x_596_ = lean_nat_sub(v_endExclusive_594_, v_startInclusive_593_);
v___x_597_ = lean_nat_dec_le(v___x_595_, v___x_596_);
lean_dec(v___x_596_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; 
lean_dec(v___x_595_);
v___x_598_ = lean_box(0);
return v___x_598_;
}
else
{
uint8_t v___x_599_; 
v___x_599_ = lean_string_memcmp(v_str_592_, v_str_589_, v_startInclusive_593_, v_startInclusive_590_, v___x_595_);
if (v___x_599_ == 0)
{
lean_object* v___x_600_; 
lean_dec(v___x_595_);
v___x_600_ = lean_box(0);
return v___x_600_;
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; 
v___x_601_ = l_String_Slice_pos_x21(v_s_587_, v___x_595_);
lean_dec(v___x_595_);
v___x_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed(lean_object* v_pat_603_, lean_object* v_s_604_, lean_object* v_x_605_){
_start:
{
lean_object* v_res_606_; 
v_res_606_ = l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(v_pat_603_, v_s_604_, v_x_605_);
lean_dec_ref(v_s_604_);
lean_dec_ref(v_pat_603_);
return v_res_606_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern(lean_object* v_pat_607_){
_start:
{
lean_object* v___f_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; 
lean_inc_ref_n(v_pat_607_, 2);
v___f_608_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed), 3, 1);
lean_closure_set(v___f_608_, 0, v_pat_607_);
v___x_609_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed), 2, 1);
lean_closure_set(v___x_609_, 0, v_pat_607_);
v___x_610_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed), 2, 1);
lean_closure_set(v___x_610_, 0, v_pat_607_);
v___x_611_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_611_, 0, v___x_609_);
lean_ctor_set(v___x_611_, 1, v___f_608_);
lean_ctor_set(v___x_611_, 2, v___x_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher__1(lean_object* v_pat_612_){
_start:
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; 
v___x_613_ = lean_unsigned_to_nat(0u);
v___x_614_ = lean_string_utf8_byte_size(v_pat_612_);
v___x_615_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_615_, 0, v_pat_612_);
lean_ctor_set(v___x_615_, 1, v___x_613_);
lean_ctor_set(v___x_615_, 2, v___x_614_);
v___x_616_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed), 2, 1);
lean_closure_set(v___x_616_, 0, v___x_615_);
return v___x_616_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(lean_object* v___x_617_, lean_object* v_pat_618_, lean_object* v___x_619_, lean_object* v_s_620_, lean_object* v_x_621_){
_start:
{
lean_object* v_str_622_; lean_object* v_startInclusive_623_; lean_object* v_endExclusive_624_; lean_object* v___x_625_; uint8_t v___x_626_; 
v_str_622_ = lean_ctor_get(v_s_620_, 0);
v_startInclusive_623_ = lean_ctor_get(v_s_620_, 1);
v_endExclusive_624_ = lean_ctor_get(v_s_620_, 2);
v___x_625_ = lean_nat_sub(v_endExclusive_624_, v_startInclusive_623_);
v___x_626_ = lean_nat_dec_le(v___x_617_, v___x_625_);
lean_dec(v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; 
v___x_627_ = lean_box(0);
return v___x_627_;
}
else
{
uint8_t v___x_628_; 
v___x_628_ = lean_string_memcmp(v_str_622_, v_pat_618_, v_startInclusive_623_, v___x_619_, v___x_617_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; 
v___x_629_ = lean_box(0);
return v___x_629_;
}
else
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = l_String_Slice_pos_x21(v_s_620_, v___x_617_);
v___x_631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_631_, 0, v___x_630_);
return v___x_631_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed(lean_object* v___x_632_, lean_object* v_pat_633_, lean_object* v___x_634_, lean_object* v_s_635_, lean_object* v_x_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(v___x_632_, v_pat_633_, v___x_634_, v_s_635_, v_x_636_);
lean_dec_ref(v_s_635_);
lean_dec(v___x_634_);
lean_dec_ref(v_pat_633_);
lean_dec(v___x_632_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1(lean_object* v_pat_638_){
_start:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___f_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_639_ = lean_unsigned_to_nat(0u);
v___x_640_ = lean_string_utf8_byte_size(v_pat_638_);
lean_inc_ref(v_pat_638_);
v___f_641_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed), 5, 3);
lean_closure_set(v___f_641_, 0, v___x_640_);
lean_closure_set(v___f_641_, 1, v_pat_638_);
lean_closure_set(v___f_641_, 2, v___x_639_);
v___x_642_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_642_, 0, v_pat_638_);
lean_ctor_set(v___x_642_, 1, v___x_639_);
lean_ctor_set(v___x_642_, 2, v___x_640_);
lean_inc_ref(v___x_642_);
v___x_643_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed), 2, 1);
lean_closure_set(v___x_643_, 0, v___x_642_);
v___x_644_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed), 2, 1);
lean_closure_set(v___x_644_, 0, v___x_642_);
v___x_645_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_645_, 0, v___x_643_);
lean_ctor_set(v___x_645_, 1, v___f_641_);
lean_ctor_set(v___x_645_, 2, v___x_644_);
return v___x_645_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(lean_object* v_pat_646_, lean_object* v_s_647_){
_start:
{
lean_object* v_str_648_; lean_object* v_startInclusive_649_; lean_object* v_endExclusive_650_; lean_object* v_str_651_; lean_object* v_startInclusive_652_; lean_object* v_endExclusive_653_; lean_object* v___x_654_; lean_object* v___x_655_; uint8_t v___x_656_; 
v_str_648_ = lean_ctor_get(v_pat_646_, 0);
v_startInclusive_649_ = lean_ctor_get(v_pat_646_, 1);
v_endExclusive_650_ = lean_ctor_get(v_pat_646_, 2);
v_str_651_ = lean_ctor_get(v_s_647_, 0);
v_startInclusive_652_ = lean_ctor_get(v_s_647_, 1);
v_endExclusive_653_ = lean_ctor_get(v_s_647_, 2);
v___x_654_ = lean_nat_sub(v_endExclusive_650_, v_startInclusive_649_);
v___x_655_ = lean_nat_sub(v_endExclusive_653_, v_startInclusive_652_);
v___x_656_ = lean_nat_dec_le(v___x_654_, v___x_655_);
if (v___x_656_ == 0)
{
lean_dec(v___x_655_);
lean_dec(v___x_654_);
return v___x_656_;
}
else
{
lean_object* v___x_657_; lean_object* v___x_658_; uint8_t v___x_659_; 
v___x_657_ = lean_nat_sub(v___x_655_, v___x_654_);
lean_dec(v___x_655_);
v___x_658_ = lean_nat_add(v_startInclusive_652_, v___x_657_);
lean_dec(v___x_657_);
v___x_659_ = lean_string_memcmp(v_str_651_, v_str_648_, v___x_658_, v_startInclusive_649_, v___x_654_);
lean_dec(v___x_654_);
lean_dec(v___x_658_);
return v___x_659_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed(lean_object* v_pat_660_, lean_object* v_s_661_){
_start:
{
uint8_t v_res_662_; lean_object* v_r_663_; 
v_res_662_ = l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(v_pat_660_, v_s_661_);
lean_dec_ref(v_s_661_);
lean_dec_ref(v_pat_660_);
v_r_663_ = lean_box(v_res_662_);
return v_r_663_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(lean_object* v_pat_664_, lean_object* v_s_665_){
_start:
{
lean_object* v_str_666_; lean_object* v_startInclusive_667_; lean_object* v_endExclusive_668_; lean_object* v_str_669_; lean_object* v_startInclusive_670_; lean_object* v_endExclusive_671_; lean_object* v___x_672_; lean_object* v___x_673_; uint8_t v___x_674_; 
v_str_666_ = lean_ctor_get(v_pat_664_, 0);
v_startInclusive_667_ = lean_ctor_get(v_pat_664_, 1);
v_endExclusive_668_ = lean_ctor_get(v_pat_664_, 2);
v_str_669_ = lean_ctor_get(v_s_665_, 0);
v_startInclusive_670_ = lean_ctor_get(v_s_665_, 1);
v_endExclusive_671_ = lean_ctor_get(v_s_665_, 2);
v___x_672_ = lean_nat_sub(v_endExclusive_668_, v_startInclusive_667_);
v___x_673_ = lean_nat_sub(v_endExclusive_671_, v_startInclusive_670_);
v___x_674_ = lean_nat_dec_le(v___x_672_, v___x_673_);
if (v___x_674_ == 0)
{
lean_object* v___x_675_; 
lean_dec(v___x_673_);
lean_dec(v___x_672_);
v___x_675_ = lean_box(0);
return v___x_675_;
}
else
{
lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_676_ = lean_nat_sub(v___x_673_, v___x_672_);
lean_dec(v___x_673_);
v___x_677_ = lean_nat_add(v_startInclusive_670_, v___x_676_);
v___x_678_ = lean_string_memcmp(v_str_669_, v_str_666_, v___x_677_, v_startInclusive_667_, v___x_672_);
lean_dec(v___x_672_);
lean_dec(v___x_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; 
lean_dec(v___x_676_);
v___x_679_ = lean_box(0);
return v___x_679_;
}
else
{
lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_680_ = l_String_Slice_pos_x21(v_s_665_, v___x_676_);
lean_dec(v___x_676_);
v___x_681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_681_, 0, v___x_680_);
return v___x_681_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed(lean_object* v_pat_682_, lean_object* v_s_683_){
_start:
{
lean_object* v_res_684_; 
v_res_684_ = l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(v_pat_682_, v_s_683_);
lean_dec_ref(v_s_683_);
lean_dec_ref(v_pat_682_);
return v_res_684_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(lean_object* v_pat_685_, lean_object* v_s_686_, lean_object* v_x_687_){
_start:
{
lean_object* v_str_688_; lean_object* v_startInclusive_689_; lean_object* v_endExclusive_690_; lean_object* v_str_691_; lean_object* v_startInclusive_692_; lean_object* v_endExclusive_693_; lean_object* v___x_694_; lean_object* v___x_695_; uint8_t v___x_696_; 
v_str_688_ = lean_ctor_get(v_pat_685_, 0);
v_startInclusive_689_ = lean_ctor_get(v_pat_685_, 1);
v_endExclusive_690_ = lean_ctor_get(v_pat_685_, 2);
v_str_691_ = lean_ctor_get(v_s_686_, 0);
v_startInclusive_692_ = lean_ctor_get(v_s_686_, 1);
v_endExclusive_693_ = lean_ctor_get(v_s_686_, 2);
v___x_694_ = lean_nat_sub(v_endExclusive_690_, v_startInclusive_689_);
v___x_695_ = lean_nat_sub(v_endExclusive_693_, v_startInclusive_692_);
v___x_696_ = lean_nat_dec_le(v___x_694_, v___x_695_);
if (v___x_696_ == 0)
{
lean_object* v___x_697_; 
lean_dec(v___x_695_);
lean_dec(v___x_694_);
v___x_697_ = lean_box(0);
return v___x_697_;
}
else
{
lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v___x_698_ = lean_nat_sub(v___x_695_, v___x_694_);
lean_dec(v___x_695_);
v___x_699_ = lean_nat_add(v_startInclusive_692_, v___x_698_);
v___x_700_ = lean_string_memcmp(v_str_691_, v_str_688_, v___x_699_, v_startInclusive_689_, v___x_694_);
lean_dec(v___x_694_);
lean_dec(v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; 
lean_dec(v___x_698_);
v___x_701_ = lean_box(0);
return v___x_701_;
}
else
{
lean_object* v___x_702_; lean_object* v___x_703_; 
v___x_702_ = l_String_Slice_pos_x21(v_s_686_, v___x_698_);
lean_dec(v___x_698_);
v___x_703_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_703_, 0, v___x_702_);
return v___x_703_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed(lean_object* v_pat_704_, lean_object* v_s_705_, lean_object* v_x_706_){
_start:
{
lean_object* v_res_707_; 
v_res_707_ = l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(v_pat_704_, v_s_705_, v_x_706_);
lean_dec_ref(v_s_705_);
lean_dec_ref(v_pat_704_);
return v_res_707_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern(lean_object* v_pat_708_){
_start:
{
lean_object* v___f_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; 
lean_inc_ref_n(v_pat_708_, 2);
v___f_709_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed), 3, 1);
lean_closure_set(v___f_709_, 0, v_pat_708_);
v___x_710_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed), 2, 1);
lean_closure_set(v___x_710_, 0, v_pat_708_);
v___x_711_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed), 2, 1);
lean_closure_set(v___x_711_, 0, v_pat_708_);
v___x_712_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_712_, 0, v___x_710_);
lean_ctor_set(v___x_712_, 1, v___f_709_);
lean_ctor_set(v___x_712_, 2, v___x_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(lean_object* v___x_713_, lean_object* v_pat_714_, lean_object* v___x_715_, lean_object* v_s_716_, lean_object* v_x_717_){
_start:
{
lean_object* v_str_718_; lean_object* v_startInclusive_719_; lean_object* v_endExclusive_720_; lean_object* v___x_721_; uint8_t v___x_722_; 
v_str_718_ = lean_ctor_get(v_s_716_, 0);
v_startInclusive_719_ = lean_ctor_get(v_s_716_, 1);
v_endExclusive_720_ = lean_ctor_get(v_s_716_, 2);
v___x_721_ = lean_nat_sub(v_endExclusive_720_, v_startInclusive_719_);
v___x_722_ = lean_nat_dec_le(v___x_713_, v___x_721_);
if (v___x_722_ == 0)
{
lean_object* v___x_723_; 
lean_dec(v___x_721_);
v___x_723_ = lean_box(0);
return v___x_723_;
}
else
{
lean_object* v___x_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v___x_724_ = lean_nat_sub(v___x_721_, v___x_713_);
lean_dec(v___x_721_);
v___x_725_ = lean_nat_add(v_startInclusive_719_, v___x_724_);
v___x_726_ = lean_string_memcmp(v_str_718_, v_pat_714_, v___x_725_, v___x_715_, v___x_713_);
lean_dec(v___x_725_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; 
lean_dec(v___x_724_);
v___x_727_ = lean_box(0);
return v___x_727_;
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; 
v___x_728_ = l_String_Slice_pos_x21(v_s_716_, v___x_724_);
lean_dec(v___x_724_);
v___x_729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_729_, 0, v___x_728_);
return v___x_729_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed(lean_object* v___x_730_, lean_object* v_pat_731_, lean_object* v___x_732_, lean_object* v_s_733_, lean_object* v_x_734_){
_start:
{
lean_object* v_res_735_; 
v_res_735_ = l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(v___x_730_, v_pat_731_, v___x_732_, v_s_733_, v_x_734_);
lean_dec_ref(v_s_733_);
lean_dec(v___x_732_);
lean_dec_ref(v_pat_731_);
lean_dec(v___x_730_);
return v_res_735_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1(lean_object* v_pat_736_){
_start:
{
lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___f_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; 
v___x_737_ = lean_unsigned_to_nat(0u);
v___x_738_ = lean_string_utf8_byte_size(v_pat_736_);
lean_inc_ref(v_pat_736_);
v___f_739_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed), 5, 3);
lean_closure_set(v___f_739_, 0, v___x_738_);
lean_closure_set(v___f_739_, 1, v_pat_736_);
lean_closure_set(v___f_739_, 2, v___x_737_);
v___x_740_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_740_, 0, v_pat_736_);
lean_ctor_set(v___x_740_, 1, v___x_737_);
lean_ctor_set(v___x_740_, 2, v___x_738_);
lean_inc_ref(v___x_740_);
v___x_741_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed), 2, 1);
lean_closure_set(v___x_741_, 0, v___x_740_);
v___x_742_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed), 2, 1);
lean_closure_set(v___x_742_, 0, v___x_740_);
v___x_743_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_743_, 0, v___x_741_);
lean_ctor_set(v___x_743_, 1, v___f_739_);
lean_ctor_set(v___x_743_, 2, v___x_742_);
return v___x_743_;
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
