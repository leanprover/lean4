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
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg(){
_start:
{
lean_object* v___x_385_; 
v___x_385_ = lean_box(0);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg___boxed(lean_object* v___dummy_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___redArg();
return v_res_387_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(lean_object* v_s_388_){
_start:
{
lean_object* v___x_389_; 
v___x_389_ = lean_box(0);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation___boxed(lean_object* v_s_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l___private_Init_Data_String_Pattern_String_0__String_Slice_Pattern_ForwardSliceSearcher_finitenessRelation(v_s_390_);
lean_dec_ref(v_s_390_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0(lean_object* v___y_392_, lean_object* v_acc_393_, lean_object* v_recur_394_, lean_object* v_s_395_){
_start:
{
switch(lean_obj_tag(v_s_395_))
{
case 0:
{
lean_object* v_it_396_; lean_object* v_out_397_; lean_object* v_val_398_; 
v_it_396_ = lean_ctor_get(v_s_395_, 0);
lean_inc(v_it_396_);
v_out_397_ = lean_ctor_get(v_s_395_, 1);
lean_inc(v_out_397_);
lean_dec_ref_known(v_s_395_, 2);
v_val_398_ = lean_apply_3(v___y_392_, v_out_397_, lean_box(0), v_acc_393_);
if (lean_obj_tag(v_val_398_) == 0)
{
lean_object* v_a_399_; 
lean_dec(v_it_396_);
lean_dec(v_recur_394_);
v_a_399_ = lean_ctor_get(v_val_398_, 0);
lean_inc(v_a_399_);
lean_dec_ref_known(v_val_398_, 1);
return v_a_399_;
}
else
{
lean_object* v_a_400_; lean_object* v___x_401_; 
v_a_400_ = lean_ctor_get(v_val_398_, 0);
lean_inc(v_a_400_);
lean_dec_ref_known(v_val_398_, 1);
v___x_401_ = lean_apply_4(v_recur_394_, v_it_396_, v_a_400_, lean_box(0), lean_box(0));
return v___x_401_;
}
}
case 1:
{
lean_object* v_it_402_; lean_object* v___x_403_; 
lean_dec_ref(v___y_392_);
v_it_402_ = lean_ctor_get(v_s_395_, 0);
lean_inc(v_it_402_);
lean_dec_ref_known(v_s_395_, 1);
v___x_403_ = lean_apply_4(v_recur_394_, v_it_402_, v_acc_393_, lean_box(0), lean_box(0));
return v___x_403_;
}
default: 
{
lean_dec(v_recur_394_);
lean_dec_ref(v___y_392_);
return v_acc_393_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(lean_object* v___y_404_, lean_object* v_s_405_, lean_object* v_lift_406_, lean_object* v_it_407_, lean_object* v_acc_408_, lean_object* v_hP_409_, lean_object* v_recur_410_){
_start:
{
lean_object* v___f_411_; 
v___f_411_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__0), 4, 3);
lean_closure_set(v___f_411_, 0, v___y_404_);
lean_closure_set(v___f_411_, 1, v_acc_408_);
lean_closure_set(v___f_411_, 2, v_recur_410_);
switch(lean_obj_tag(v_it_407_))
{
case 0:
{
lean_object* v_pos_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_429_; 
v_pos_412_ = lean_ctor_get(v_it_407_, 0);
v_isSharedCheck_429_ = !lean_is_exclusive(v_it_407_);
if (v_isSharedCheck_429_ == 0)
{
v___x_414_ = v_it_407_;
v_isShared_415_ = v_isSharedCheck_429_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_pos_412_);
lean_dec(v_it_407_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_429_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v_res_416_; lean_object* v_startInclusive_417_; lean_object* v_endExclusive_418_; lean_object* v___x_419_; uint8_t v_decide_420_; 
lean_inc_n(v_pos_412_, 2);
v_res_416_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_416_, 0, v_pos_412_);
lean_ctor_set(v_res_416_, 1, v_pos_412_);
v_startInclusive_417_ = lean_ctor_get(v_s_405_, 1);
v_endExclusive_418_ = lean_ctor_get(v_s_405_, 2);
v___x_419_ = lean_nat_sub(v_endExclusive_418_, v_startInclusive_417_);
v_decide_420_ = lean_nat_dec_eq(v_pos_412_, v___x_419_);
lean_dec(v___x_419_);
if (v_decide_420_ == 0)
{
lean_object* v___x_422_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set_tag(v___x_414_, 1);
v___x_422_ = v___x_414_;
goto v_reusejp_421_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_pos_412_);
v___x_422_ = v_reuseFailAlloc_425_;
goto v_reusejp_421_;
}
v_reusejp_421_:
{
lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v_res_416_);
v___x_424_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_423_);
return v___x_424_;
}
}
else
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; 
lean_del_object(v___x_414_);
lean_dec(v_pos_412_);
v___x_426_ = lean_box(3);
v___x_427_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_426_);
lean_ctor_set(v___x_427_, 1, v_res_416_);
v___x_428_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_427_);
return v___x_428_;
}
}
}
case 1:
{
lean_object* v_pos_430_; lean_object* v___x_432_; uint8_t v_isShared_433_; uint8_t v_isSharedCheck_445_; 
v_pos_430_ = lean_ctor_get(v_it_407_, 0);
v_isSharedCheck_445_ = !lean_is_exclusive(v_it_407_);
if (v_isSharedCheck_445_ == 0)
{
v___x_432_ = v_it_407_;
v_isShared_433_ = v_isSharedCheck_445_;
goto v_resetjp_431_;
}
else
{
lean_inc(v_pos_430_);
lean_dec(v_it_407_);
v___x_432_ = lean_box(0);
v_isShared_433_ = v_isSharedCheck_445_;
goto v_resetjp_431_;
}
v_resetjp_431_:
{
lean_object* v_str_434_; lean_object* v_startInclusive_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v_res_439_; lean_object* v___x_441_; 
v_str_434_ = lean_ctor_get(v_s_405_, 0);
v_startInclusive_435_ = lean_ctor_get(v_s_405_, 1);
v___x_436_ = lean_nat_add(v_startInclusive_435_, v_pos_430_);
v___x_437_ = lean_string_utf8_next_fast(v_str_434_, v___x_436_);
lean_dec(v___x_436_);
v___x_438_ = lean_nat_sub(v___x_437_, v_startInclusive_435_);
lean_inc(v___x_438_);
v_res_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_439_, 0, v_pos_430_);
lean_ctor_set(v_res_439_, 1, v___x_438_);
if (v_isShared_433_ == 0)
{
lean_ctor_set_tag(v___x_432_, 0);
lean_ctor_set(v___x_432_, 0, v___x_438_);
v___x_441_ = v___x_432_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v___x_438_);
v___x_441_ = v_reuseFailAlloc_444_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_442_, 0, v___x_441_);
lean_ctor_set(v___x_442_, 1, v_res_439_);
v___x_443_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_442_);
return v___x_443_;
}
}
}
case 2:
{
lean_object* v_needle_446_; lean_object* v_table_447_; lean_object* v_stackPos_448_; lean_object* v_needlePos_449_; lean_object* v___x_451_; uint8_t v_isShared_452_; uint8_t v_isSharedCheck_531_; 
v_needle_446_ = lean_ctor_get(v_it_407_, 0);
v_table_447_ = lean_ctor_get(v_it_407_, 1);
v_stackPos_448_ = lean_ctor_get(v_it_407_, 2);
v_needlePos_449_ = lean_ctor_get(v_it_407_, 3);
v_isSharedCheck_531_ = !lean_is_exclusive(v_it_407_);
if (v_isSharedCheck_531_ == 0)
{
v___x_451_ = v_it_407_;
v_isShared_452_ = v_isSharedCheck_531_;
goto v_resetjp_450_;
}
else
{
lean_inc(v_needlePos_449_);
lean_inc(v_stackPos_448_);
lean_inc(v_table_447_);
lean_inc(v_needle_446_);
lean_dec(v_it_407_);
v___x_451_ = lean_box(0);
v_isShared_452_ = v_isSharedCheck_531_;
goto v_resetjp_450_;
}
v_resetjp_450_:
{
lean_object* v_str_453_; lean_object* v_startInclusive_454_; lean_object* v_endExclusive_455_; lean_object* v_str_456_; lean_object* v_startInclusive_457_; lean_object* v_endExclusive_458_; lean_object* v_basePos_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; uint8_t v___x_463_; 
v_str_453_ = lean_ctor_get(v_needle_446_, 0);
v_startInclusive_454_ = lean_ctor_get(v_needle_446_, 1);
v_endExclusive_455_ = lean_ctor_get(v_needle_446_, 2);
v_str_456_ = lean_ctor_get(v_s_405_, 0);
v_startInclusive_457_ = lean_ctor_get(v_s_405_, 1);
v_endExclusive_458_ = lean_ctor_get(v_s_405_, 2);
v_basePos_459_ = lean_nat_sub(v_stackPos_448_, v_needlePos_449_);
v___x_460_ = lean_nat_sub(v_endExclusive_455_, v_startInclusive_454_);
v___x_461_ = lean_nat_add(v_basePos_459_, v___x_460_);
v___x_462_ = lean_nat_sub(v_endExclusive_458_, v_startInclusive_457_);
v___x_463_ = lean_nat_dec_le(v___x_461_, v___x_462_);
lean_dec(v___x_461_);
if (v___x_463_ == 0)
{
lean_object* v___x_464_; lean_object* v___x_465_; uint8_t v___x_466_; 
lean_dec(v___x_460_);
lean_del_object(v___x_451_);
lean_dec(v_needlePos_449_);
lean_dec(v_stackPos_448_);
lean_dec_ref(v_table_447_);
lean_dec_ref(v_needle_446_);
v___x_464_ = lean_unsigned_to_nat(1u);
v___x_465_ = lean_nat_add(v_basePos_459_, v___x_464_);
v___x_466_ = lean_nat_dec_le(v___x_465_, v___x_462_);
lean_dec(v___x_465_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; lean_object* v___x_468_; 
lean_dec(v___x_462_);
lean_dec(v_basePos_459_);
v___x_467_ = lean_box(2);
v___x_468_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_467_);
return v___x_468_;
}
else
{
lean_object* v___x_469_; lean_object* v_res_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_469_ = l_String_Slice_pos_x21(v_s_405_, v_basePos_459_);
lean_dec(v_basePos_459_);
v_res_470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_470_, 0, v___x_469_);
lean_ctor_set(v_res_470_, 1, v___x_462_);
v___x_471_ = lean_box(3);
v___x_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_471_);
lean_ctor_set(v___x_472_, 1, v_res_470_);
v___x_473_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_472_);
return v___x_473_;
}
}
else
{
lean_object* v___x_474_; uint8_t v_stackByte_475_; lean_object* v___x_476_; uint8_t v_patByte_477_; uint8_t v___x_478_; 
lean_dec(v___x_462_);
v___x_474_ = lean_nat_add(v_startInclusive_457_, v_stackPos_448_);
v_stackByte_475_ = lean_string_get_byte_fast(v_str_456_, v___x_474_);
v___x_476_ = lean_nat_add(v_startInclusive_454_, v_needlePos_449_);
v_patByte_477_ = lean_string_get_byte_fast(v_str_453_, v___x_476_);
v___x_478_ = lean_uint8_dec_eq(v_stackByte_475_, v_patByte_477_);
if (v___x_478_ == 0)
{
lean_object* v___x_479_; uint8_t v_decide_480_; 
lean_dec(v___x_460_);
v___x_479_ = lean_unsigned_to_nat(0u);
v_decide_480_ = lean_nat_dec_eq(v_needlePos_449_, v___x_479_);
if (v_decide_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v_newNeedlePos_483_; uint8_t v___x_484_; 
v___x_481_ = lean_unsigned_to_nat(1u);
v___x_482_ = lean_nat_sub(v_needlePos_449_, v___x_481_);
lean_dec(v_needlePos_449_);
v_newNeedlePos_483_ = lean_array_fget_borrowed(v_table_447_, v___x_482_);
lean_dec(v___x_482_);
v___x_484_ = lean_nat_dec_eq(v_newNeedlePos_483_, v___x_479_);
if (v___x_484_ == 0)
{
lean_object* v_oldBasePos_485_; lean_object* v___x_486_; lean_object* v_newBasePos_487_; lean_object* v_res_488_; lean_object* v___x_490_; 
lean_inc(v_newNeedlePos_483_);
v_oldBasePos_485_ = l_String_Slice_pos_x21(v_s_405_, v_basePos_459_);
lean_dec(v_basePos_459_);
v___x_486_ = lean_nat_sub(v_stackPos_448_, v_newNeedlePos_483_);
v_newBasePos_487_ = l_String_Slice_pos_x21(v_s_405_, v___x_486_);
lean_dec(v___x_486_);
v_res_488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_488_, 0, v_oldBasePos_485_);
lean_ctor_set(v_res_488_, 1, v_newBasePos_487_);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 3, v_newNeedlePos_483_);
v___x_490_ = v___x_451_;
goto v_reusejp_489_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v_needle_446_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_table_447_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_stackPos_448_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v_newNeedlePos_483_);
v___x_490_ = v_reuseFailAlloc_493_;
goto v_reusejp_489_;
}
v_reusejp_489_:
{
lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_490_);
lean_ctor_set(v___x_491_, 1, v_res_488_);
v___x_492_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_491_);
return v___x_492_;
}
}
else
{
lean_object* v_basePos_494_; lean_object* v_nextStackPos_495_; lean_object* v_res_496_; lean_object* v___x_498_; 
v_basePos_494_ = l_String_Slice_pos_x21(v_s_405_, v_basePos_459_);
lean_dec(v_basePos_459_);
v_nextStackPos_495_ = l_String_Slice_posGE___redArg(v_s_405_, v_stackPos_448_);
lean_inc(v_nextStackPos_495_);
v_res_496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_496_, 0, v_basePos_494_);
lean_ctor_set(v_res_496_, 1, v_nextStackPos_495_);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 3, v___x_479_);
lean_ctor_set(v___x_451_, 2, v_nextStackPos_495_);
v___x_498_ = v___x_451_;
goto v_reusejp_497_;
}
else
{
lean_object* v_reuseFailAlloc_501_; 
v_reuseFailAlloc_501_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_501_, 0, v_needle_446_);
lean_ctor_set(v_reuseFailAlloc_501_, 1, v_table_447_);
lean_ctor_set(v_reuseFailAlloc_501_, 2, v_nextStackPos_495_);
lean_ctor_set(v_reuseFailAlloc_501_, 3, v___x_479_);
v___x_498_ = v_reuseFailAlloc_501_;
goto v_reusejp_497_;
}
v_reusejp_497_:
{
lean_object* v___x_499_; lean_object* v___x_500_; 
v___x_499_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_499_, 0, v___x_498_);
lean_ctor_set(v___x_499_, 1, v_res_496_);
v___x_500_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_499_);
return v___x_500_;
}
}
}
else
{
lean_object* v_basePos_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v_nextStackPos_505_; lean_object* v_res_506_; lean_object* v___x_508_; 
lean_dec(v_basePos_459_);
lean_dec(v_needlePos_449_);
v_basePos_502_ = l_String_Slice_pos_x21(v_s_405_, v_stackPos_448_);
v___x_503_ = lean_unsigned_to_nat(1u);
v___x_504_ = lean_nat_add(v_stackPos_448_, v___x_503_);
lean_dec(v_stackPos_448_);
v_nextStackPos_505_ = l_String_Slice_posGE___redArg(v_s_405_, v___x_504_);
lean_inc(v_nextStackPos_505_);
v_res_506_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_res_506_, 0, v_basePos_502_);
lean_ctor_set(v_res_506_, 1, v_nextStackPos_505_);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 3, v___x_479_);
lean_ctor_set(v___x_451_, 2, v_nextStackPos_505_);
v___x_508_ = v___x_451_;
goto v_reusejp_507_;
}
else
{
lean_object* v_reuseFailAlloc_511_; 
v_reuseFailAlloc_511_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_511_, 0, v_needle_446_);
lean_ctor_set(v_reuseFailAlloc_511_, 1, v_table_447_);
lean_ctor_set(v_reuseFailAlloc_511_, 2, v_nextStackPos_505_);
lean_ctor_set(v_reuseFailAlloc_511_, 3, v___x_479_);
v___x_508_ = v_reuseFailAlloc_511_;
goto v_reusejp_507_;
}
v_reusejp_507_:
{
lean_object* v___x_509_; lean_object* v___x_510_; 
v___x_509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_509_, 0, v___x_508_);
lean_ctor_set(v___x_509_, 1, v_res_506_);
v___x_510_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_509_);
return v___x_510_;
}
}
}
else
{
lean_object* v___x_512_; lean_object* v_nextStackPos_513_; lean_object* v_nextNeedlePos_514_; uint8_t v_decide_515_; 
lean_dec(v_basePos_459_);
v___x_512_ = lean_unsigned_to_nat(1u);
v_nextStackPos_513_ = lean_nat_add(v_stackPos_448_, v___x_512_);
lean_dec(v_stackPos_448_);
v_nextNeedlePos_514_ = lean_nat_add(v_needlePos_449_, v___x_512_);
lean_dec(v_needlePos_449_);
v_decide_515_ = lean_nat_dec_eq(v_nextNeedlePos_514_, v___x_460_);
lean_dec(v___x_460_);
if (v_decide_515_ == 0)
{
lean_object* v___x_517_; 
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 3, v_nextNeedlePos_514_);
lean_ctor_set(v___x_451_, 2, v_nextStackPos_513_);
v___x_517_ = v___x_451_;
goto v_reusejp_516_;
}
else
{
lean_object* v_reuseFailAlloc_520_; 
v_reuseFailAlloc_520_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_520_, 0, v_needle_446_);
lean_ctor_set(v_reuseFailAlloc_520_, 1, v_table_447_);
lean_ctor_set(v_reuseFailAlloc_520_, 2, v_nextStackPos_513_);
lean_ctor_set(v_reuseFailAlloc_520_, 3, v_nextNeedlePos_514_);
v___x_517_ = v_reuseFailAlloc_520_;
goto v_reusejp_516_;
}
v_reusejp_516_:
{
lean_object* v___x_518_; lean_object* v___x_519_; 
v___x_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_518_, 0, v___x_517_);
v___x_519_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_518_);
return v___x_519_;
}
}
else
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v_res_524_; lean_object* v___x_525_; lean_object* v___x_527_; 
v___x_521_ = lean_nat_sub(v_nextStackPos_513_, v_nextNeedlePos_514_);
lean_dec(v_nextNeedlePos_514_);
v___x_522_ = l_String_Slice_pos_x21(v_s_405_, v___x_521_);
lean_dec(v___x_521_);
v___x_523_ = l_String_Slice_pos_x21(v_s_405_, v_nextStackPos_513_);
v_res_524_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_res_524_, 0, v___x_522_);
lean_ctor_set(v_res_524_, 1, v___x_523_);
v___x_525_ = lean_unsigned_to_nat(0u);
if (v_isShared_452_ == 0)
{
lean_ctor_set(v___x_451_, 3, v___x_525_);
lean_ctor_set(v___x_451_, 2, v_nextStackPos_513_);
v___x_527_ = v___x_451_;
goto v_reusejp_526_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(2, 4, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v_needle_446_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v_table_447_);
lean_ctor_set(v_reuseFailAlloc_530_, 2, v_nextStackPos_513_);
lean_ctor_set(v_reuseFailAlloc_530_, 3, v___x_525_);
v___x_527_ = v_reuseFailAlloc_530_;
goto v_reusejp_526_;
}
v_reusejp_526_:
{
lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_528_, 0, v___x_527_);
lean_ctor_set(v___x_528_, 1, v_res_524_);
v___x_529_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_528_);
return v___x_529_;
}
}
}
}
}
}
default: 
{
lean_object* v___x_532_; lean_object* v___x_533_; 
v___x_532_ = lean_box(2);
v___x_533_ = lean_apply_4(v_lift_406_, lean_box(0), lean_box(0), v___f_411_, v___x_532_);
return v___x_533_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed(lean_object* v___y_534_, lean_object* v_s_535_, lean_object* v_lift_536_, lean_object* v_it_537_, lean_object* v_acc_538_, lean_object* v_hP_539_, lean_object* v_recur_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1(v___y_534_, v_s_535_, v_lift_536_, v_it_537_, v_acc_538_, v_hP_539_, v_recur_540_);
lean_dec_ref(v_s_535_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2(lean_object* v_s_542_, lean_object* v_lift_543_, lean_object* v_00_u03b3_544_, lean_object* v_Pl_545_, lean_object* v_it_546_, lean_object* v_init_547_, lean_object* v___y_548_){
_start:
{
lean_object* v___f_549_; lean_object* v___x_550_; 
v___f_549_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__1___boxed), 7, 3);
lean_closure_set(v___f_549_, 0, v___y_548_);
lean_closure_set(v___f_549_, 1, v_s_542_);
lean_closure_set(v___f_549_, 2, v_lift_543_);
v___x_550_ = l_WellFounded_opaqueFix_u2083___redArg(v___f_549_, v_it_546_, v_init_547_, lean_box(0));
return v___x_550_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep(lean_object* v_s_551_){
_start:
{
lean_object* v___f_552_; 
v___f_552_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instIteratorLoopIdSearchStep___lam__2), 7, 1);
lean_closure_set(v___f_552_, 0, v_s_551_);
return v___f_552_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher(lean_object* v_pat_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed), 2, 1);
lean_closure_set(v___x_554_, 0, v_pat_553_);
return v___x_554_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(lean_object* v_pat_555_, lean_object* v_s_556_){
_start:
{
lean_object* v_str_557_; lean_object* v_startInclusive_558_; lean_object* v_endExclusive_559_; lean_object* v_str_560_; lean_object* v_startInclusive_561_; lean_object* v_endExclusive_562_; lean_object* v___x_563_; lean_object* v___x_564_; uint8_t v___x_565_; 
v_str_557_ = lean_ctor_get(v_pat_555_, 0);
v_startInclusive_558_ = lean_ctor_get(v_pat_555_, 1);
v_endExclusive_559_ = lean_ctor_get(v_pat_555_, 2);
v_str_560_ = lean_ctor_get(v_s_556_, 0);
v_startInclusive_561_ = lean_ctor_get(v_s_556_, 1);
v_endExclusive_562_ = lean_ctor_get(v_s_556_, 2);
v___x_563_ = lean_nat_sub(v_endExclusive_559_, v_startInclusive_558_);
v___x_564_ = lean_nat_sub(v_endExclusive_562_, v_startInclusive_561_);
v___x_565_ = lean_nat_dec_le(v___x_563_, v___x_564_);
lean_dec(v___x_564_);
if (v___x_565_ == 0)
{
lean_dec(v___x_563_);
return v___x_565_;
}
else
{
uint8_t v___x_566_; 
v___x_566_ = lean_string_memcmp(v_str_560_, v_str_557_, v_startInclusive_561_, v_startInclusive_558_, v___x_563_);
lean_dec(v___x_563_);
return v___x_566_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed(lean_object* v_pat_567_, lean_object* v_s_568_){
_start:
{
uint8_t v_res_569_; lean_object* v_r_570_; 
v_res_569_ = l_String_Slice_Pattern_ForwardSliceSearcher_startsWith(v_pat_567_, v_s_568_);
lean_dec_ref(v_s_568_);
lean_dec_ref(v_pat_567_);
v_r_570_ = lean_box(v_res_569_);
return v_r_570_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(lean_object* v_pat_571_, lean_object* v_s_572_){
_start:
{
lean_object* v_str_573_; lean_object* v_startInclusive_574_; lean_object* v_endExclusive_575_; lean_object* v_str_576_; lean_object* v_startInclusive_577_; lean_object* v_endExclusive_578_; lean_object* v___x_579_; lean_object* v___x_580_; uint8_t v___x_581_; 
v_str_573_ = lean_ctor_get(v_pat_571_, 0);
v_startInclusive_574_ = lean_ctor_get(v_pat_571_, 1);
v_endExclusive_575_ = lean_ctor_get(v_pat_571_, 2);
v_str_576_ = lean_ctor_get(v_s_572_, 0);
v_startInclusive_577_ = lean_ctor_get(v_s_572_, 1);
v_endExclusive_578_ = lean_ctor_get(v_s_572_, 2);
v___x_579_ = lean_nat_sub(v_endExclusive_575_, v_startInclusive_574_);
v___x_580_ = lean_nat_sub(v_endExclusive_578_, v_startInclusive_577_);
v___x_581_ = lean_nat_dec_le(v___x_579_, v___x_580_);
lean_dec(v___x_580_);
if (v___x_581_ == 0)
{
lean_object* v___x_582_; 
lean_dec(v___x_579_);
v___x_582_ = lean_box(0);
return v___x_582_;
}
else
{
uint8_t v___x_583_; 
v___x_583_ = lean_string_memcmp(v_str_576_, v_str_573_, v_startInclusive_577_, v_startInclusive_574_, v___x_579_);
if (v___x_583_ == 0)
{
lean_object* v___x_584_; 
lean_dec(v___x_579_);
v___x_584_ = lean_box(0);
return v___x_584_;
}
else
{
lean_object* v___x_585_; lean_object* v___x_586_; 
v___x_585_ = l_String_Slice_pos_x21(v_s_572_, v___x_579_);
lean_dec(v___x_579_);
v___x_586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
return v___x_586_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed(lean_object* v_pat_587_, lean_object* v_s_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f(v_pat_587_, v_s_588_);
lean_dec_ref(v_s_588_);
lean_dec_ref(v_pat_587_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(lean_object* v_pat_590_, lean_object* v_s_591_, lean_object* v_x_592_){
_start:
{
lean_object* v_str_593_; lean_object* v_startInclusive_594_; lean_object* v_endExclusive_595_; lean_object* v_str_596_; lean_object* v_startInclusive_597_; lean_object* v_endExclusive_598_; lean_object* v___x_599_; lean_object* v___x_600_; uint8_t v___x_601_; 
v_str_593_ = lean_ctor_get(v_pat_590_, 0);
v_startInclusive_594_ = lean_ctor_get(v_pat_590_, 1);
v_endExclusive_595_ = lean_ctor_get(v_pat_590_, 2);
v_str_596_ = lean_ctor_get(v_s_591_, 0);
v_startInclusive_597_ = lean_ctor_get(v_s_591_, 1);
v_endExclusive_598_ = lean_ctor_get(v_s_591_, 2);
v___x_599_ = lean_nat_sub(v_endExclusive_595_, v_startInclusive_594_);
v___x_600_ = lean_nat_sub(v_endExclusive_598_, v_startInclusive_597_);
v___x_601_ = lean_nat_dec_le(v___x_599_, v___x_600_);
lean_dec(v___x_600_);
if (v___x_601_ == 0)
{
lean_object* v___x_602_; 
lean_dec(v___x_599_);
v___x_602_ = lean_box(0);
return v___x_602_;
}
else
{
uint8_t v___x_603_; 
v___x_603_ = lean_string_memcmp(v_str_596_, v_str_593_, v_startInclusive_597_, v_startInclusive_594_, v___x_599_);
if (v___x_603_ == 0)
{
lean_object* v___x_604_; 
lean_dec(v___x_599_);
v___x_604_ = lean_box(0);
return v___x_604_;
}
else
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = l_String_Slice_pos_x21(v_s_591_, v___x_599_);
lean_dec(v___x_599_);
v___x_606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_606_, 0, v___x_605_);
return v___x_606_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed(lean_object* v_pat_607_, lean_object* v_s_608_, lean_object* v_x_609_){
_start:
{
lean_object* v_res_610_; 
v_res_610_ = l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0(v_pat_607_, v_s_608_, v_x_609_);
lean_dec_ref(v_s_608_);
lean_dec_ref(v_pat_607_);
return v_res_610_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern(lean_object* v_pat_611_){
_start:
{
lean_object* v___f_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; 
lean_inc_ref_n(v_pat_611_, 2);
v___f_612_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern___lam__0___boxed), 3, 1);
lean_closure_set(v___f_612_, 0, v_pat_611_);
v___x_613_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed), 2, 1);
lean_closure_set(v___x_613_, 0, v_pat_611_);
v___x_614_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed), 2, 1);
lean_closure_set(v___x_614_, 0, v_pat_611_);
v___x_615_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_615_, 0, v___x_613_);
lean_ctor_set(v___x_615_, 1, v___f_612_);
lean_ctor_set(v___x_615_, 2, v___x_614_);
return v___x_615_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instToForwardSearcher__1(lean_object* v_pat_616_){
_start:
{
lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; 
v___x_617_ = lean_unsigned_to_nat(0u);
v___x_618_ = lean_string_utf8_byte_size(v_pat_616_);
v___x_619_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_619_, 0, v_pat_616_);
lean_ctor_set(v___x_619_, 1, v___x_617_);
lean_ctor_set(v___x_619_, 2, v___x_618_);
v___x_620_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_iter___boxed), 2, 1);
lean_closure_set(v___x_620_, 0, v___x_619_);
return v___x_620_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(lean_object* v___x_621_, lean_object* v_pat_622_, lean_object* v___x_623_, lean_object* v_s_624_, lean_object* v_x_625_){
_start:
{
lean_object* v_str_626_; lean_object* v_startInclusive_627_; lean_object* v_endExclusive_628_; lean_object* v___x_629_; uint8_t v___x_630_; 
v_str_626_ = lean_ctor_get(v_s_624_, 0);
v_startInclusive_627_ = lean_ctor_get(v_s_624_, 1);
v_endExclusive_628_ = lean_ctor_get(v_s_624_, 2);
v___x_629_ = lean_nat_sub(v_endExclusive_628_, v_startInclusive_627_);
v___x_630_ = lean_nat_dec_le(v___x_621_, v___x_629_);
lean_dec(v___x_629_);
if (v___x_630_ == 0)
{
lean_object* v___x_631_; 
v___x_631_ = lean_box(0);
return v___x_631_;
}
else
{
uint8_t v___x_632_; 
v___x_632_ = lean_string_memcmp(v_str_626_, v_pat_622_, v_startInclusive_627_, v___x_623_, v___x_621_);
if (v___x_632_ == 0)
{
lean_object* v___x_633_; 
v___x_633_ = lean_box(0);
return v___x_633_;
}
else
{
lean_object* v___x_634_; lean_object* v___x_635_; 
v___x_634_ = l_String_Slice_pos_x21(v_s_624_, v___x_621_);
v___x_635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_635_, 0, v___x_634_);
return v___x_635_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed(lean_object* v___x_636_, lean_object* v_pat_637_, lean_object* v___x_638_, lean_object* v_s_639_, lean_object* v_x_640_){
_start:
{
lean_object* v_res_641_; 
v_res_641_ = l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0(v___x_636_, v_pat_637_, v___x_638_, v_s_639_, v_x_640_);
lean_dec_ref(v_s_639_);
lean_dec(v___x_638_);
lean_dec_ref(v_pat_637_);
lean_dec(v___x_636_);
return v_res_641_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1(lean_object* v_pat_642_){
_start:
{
lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___f_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___x_649_; 
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = lean_string_utf8_byte_size(v_pat_642_);
lean_inc_ref(v_pat_642_);
v___f_645_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_instForwardPattern__1___lam__0___boxed), 5, 3);
lean_closure_set(v___f_645_, 0, v___x_644_);
lean_closure_set(v___f_645_, 1, v_pat_642_);
lean_closure_set(v___f_645_, 2, v___x_643_);
v___x_646_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_646_, 0, v_pat_642_);
lean_ctor_set(v___x_646_, 1, v___x_643_);
lean_ctor_set(v___x_646_, 2, v___x_644_);
lean_inc_ref(v___x_646_);
v___x_647_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_skipPrefix_x3f___boxed), 2, 1);
lean_closure_set(v___x_647_, 0, v___x_646_);
v___x_648_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_ForwardSliceSearcher_startsWith___boxed), 2, 1);
lean_closure_set(v___x_648_, 0, v___x_646_);
v___x_649_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_649_, 0, v___x_647_);
lean_ctor_set(v___x_649_, 1, v___f_645_);
lean_ctor_set(v___x_649_, 2, v___x_648_);
return v___x_649_;
}
}
LEAN_EXPORT uint8_t l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(lean_object* v_pat_650_, lean_object* v_s_651_){
_start:
{
lean_object* v_str_652_; lean_object* v_startInclusive_653_; lean_object* v_endExclusive_654_; lean_object* v_str_655_; lean_object* v_startInclusive_656_; lean_object* v_endExclusive_657_; lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v_str_652_ = lean_ctor_get(v_pat_650_, 0);
v_startInclusive_653_ = lean_ctor_get(v_pat_650_, 1);
v_endExclusive_654_ = lean_ctor_get(v_pat_650_, 2);
v_str_655_ = lean_ctor_get(v_s_651_, 0);
v_startInclusive_656_ = lean_ctor_get(v_s_651_, 1);
v_endExclusive_657_ = lean_ctor_get(v_s_651_, 2);
v___x_658_ = lean_nat_sub(v_endExclusive_654_, v_startInclusive_653_);
v___x_659_ = lean_nat_sub(v_endExclusive_657_, v_startInclusive_656_);
v___x_660_ = lean_nat_dec_le(v___x_658_, v___x_659_);
if (v___x_660_ == 0)
{
lean_dec(v___x_659_);
lean_dec(v___x_658_);
return v___x_660_;
}
else
{
lean_object* v___x_661_; lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_661_ = lean_nat_sub(v___x_659_, v___x_658_);
lean_dec(v___x_659_);
v___x_662_ = lean_nat_add(v_startInclusive_656_, v___x_661_);
lean_dec(v___x_661_);
v___x_663_ = lean_string_memcmp(v_str_655_, v_str_652_, v___x_662_, v_startInclusive_653_, v___x_658_);
lean_dec(v___x_658_);
lean_dec(v___x_662_);
return v___x_663_;
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed(lean_object* v_pat_664_, lean_object* v_s_665_){
_start:
{
uint8_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l_String_Slice_Pattern_BackwardSliceSearcher_endsWith(v_pat_664_, v_s_665_);
lean_dec_ref(v_s_665_);
lean_dec_ref(v_pat_664_);
v_r_667_ = lean_box(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(lean_object* v_pat_668_, lean_object* v_s_669_){
_start:
{
lean_object* v_str_670_; lean_object* v_startInclusive_671_; lean_object* v_endExclusive_672_; lean_object* v_str_673_; lean_object* v_startInclusive_674_; lean_object* v_endExclusive_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v_str_670_ = lean_ctor_get(v_pat_668_, 0);
v_startInclusive_671_ = lean_ctor_get(v_pat_668_, 1);
v_endExclusive_672_ = lean_ctor_get(v_pat_668_, 2);
v_str_673_ = lean_ctor_get(v_s_669_, 0);
v_startInclusive_674_ = lean_ctor_get(v_s_669_, 1);
v_endExclusive_675_ = lean_ctor_get(v_s_669_, 2);
v___x_676_ = lean_nat_sub(v_endExclusive_672_, v_startInclusive_671_);
v___x_677_ = lean_nat_sub(v_endExclusive_675_, v_startInclusive_674_);
v___x_678_ = lean_nat_dec_le(v___x_676_, v___x_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; 
lean_dec(v___x_677_);
lean_dec(v___x_676_);
v___x_679_ = lean_box(0);
return v___x_679_;
}
else
{
lean_object* v___x_680_; lean_object* v___x_681_; uint8_t v___x_682_; 
v___x_680_ = lean_nat_sub(v___x_677_, v___x_676_);
lean_dec(v___x_677_);
v___x_681_ = lean_nat_add(v_startInclusive_674_, v___x_680_);
v___x_682_ = lean_string_memcmp(v_str_673_, v_str_670_, v___x_681_, v_startInclusive_671_, v___x_676_);
lean_dec(v___x_676_);
lean_dec(v___x_681_);
if (v___x_682_ == 0)
{
lean_object* v___x_683_; 
lean_dec(v___x_680_);
v___x_683_ = lean_box(0);
return v___x_683_;
}
else
{
lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_684_ = l_String_Slice_pos_x21(v_s_669_, v___x_680_);
lean_dec(v___x_680_);
v___x_685_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_685_, 0, v___x_684_);
return v___x_685_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed(lean_object* v_pat_686_, lean_object* v_s_687_){
_start:
{
lean_object* v_res_688_; 
v_res_688_ = l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f(v_pat_686_, v_s_687_);
lean_dec_ref(v_s_687_);
lean_dec_ref(v_pat_686_);
return v_res_688_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(lean_object* v_pat_689_, lean_object* v_s_690_, lean_object* v_x_691_){
_start:
{
lean_object* v_str_692_; lean_object* v_startInclusive_693_; lean_object* v_endExclusive_694_; lean_object* v_str_695_; lean_object* v_startInclusive_696_; lean_object* v_endExclusive_697_; lean_object* v___x_698_; lean_object* v___x_699_; uint8_t v___x_700_; 
v_str_692_ = lean_ctor_get(v_pat_689_, 0);
v_startInclusive_693_ = lean_ctor_get(v_pat_689_, 1);
v_endExclusive_694_ = lean_ctor_get(v_pat_689_, 2);
v_str_695_ = lean_ctor_get(v_s_690_, 0);
v_startInclusive_696_ = lean_ctor_get(v_s_690_, 1);
v_endExclusive_697_ = lean_ctor_get(v_s_690_, 2);
v___x_698_ = lean_nat_sub(v_endExclusive_694_, v_startInclusive_693_);
v___x_699_ = lean_nat_sub(v_endExclusive_697_, v_startInclusive_696_);
v___x_700_ = lean_nat_dec_le(v___x_698_, v___x_699_);
if (v___x_700_ == 0)
{
lean_object* v___x_701_; 
lean_dec(v___x_699_);
lean_dec(v___x_698_);
v___x_701_ = lean_box(0);
return v___x_701_;
}
else
{
lean_object* v___x_702_; lean_object* v___x_703_; uint8_t v___x_704_; 
v___x_702_ = lean_nat_sub(v___x_699_, v___x_698_);
lean_dec(v___x_699_);
v___x_703_ = lean_nat_add(v_startInclusive_696_, v___x_702_);
v___x_704_ = lean_string_memcmp(v_str_695_, v_str_692_, v___x_703_, v_startInclusive_693_, v___x_698_);
lean_dec(v___x_698_);
lean_dec(v___x_703_);
if (v___x_704_ == 0)
{
lean_object* v___x_705_; 
lean_dec(v___x_702_);
v___x_705_ = lean_box(0);
return v___x_705_;
}
else
{
lean_object* v___x_706_; lean_object* v___x_707_; 
v___x_706_ = l_String_Slice_pos_x21(v_s_690_, v___x_702_);
lean_dec(v___x_702_);
v___x_707_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_707_, 0, v___x_706_);
return v___x_707_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed(lean_object* v_pat_708_, lean_object* v_s_709_, lean_object* v_x_710_){
_start:
{
lean_object* v_res_711_; 
v_res_711_ = l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0(v_pat_708_, v_s_709_, v_x_710_);
lean_dec_ref(v_s_709_);
lean_dec_ref(v_pat_708_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern(lean_object* v_pat_712_){
_start:
{
lean_object* v___f_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
lean_inc_ref_n(v_pat_712_, 2);
v___f_713_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern___lam__0___boxed), 3, 1);
lean_closure_set(v___f_713_, 0, v_pat_712_);
v___x_714_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed), 2, 1);
lean_closure_set(v___x_714_, 0, v_pat_712_);
v___x_715_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed), 2, 1);
lean_closure_set(v___x_715_, 0, v_pat_712_);
v___x_716_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_716_, 0, v___x_714_);
lean_ctor_set(v___x_716_, 1, v___f_713_);
lean_ctor_set(v___x_716_, 2, v___x_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(lean_object* v___x_717_, lean_object* v_pat_718_, lean_object* v___x_719_, lean_object* v_s_720_, lean_object* v_x_721_){
_start:
{
lean_object* v_str_722_; lean_object* v_startInclusive_723_; lean_object* v_endExclusive_724_; lean_object* v___x_725_; uint8_t v___x_726_; 
v_str_722_ = lean_ctor_get(v_s_720_, 0);
v_startInclusive_723_ = lean_ctor_get(v_s_720_, 1);
v_endExclusive_724_ = lean_ctor_get(v_s_720_, 2);
v___x_725_ = lean_nat_sub(v_endExclusive_724_, v_startInclusive_723_);
v___x_726_ = lean_nat_dec_le(v___x_717_, v___x_725_);
if (v___x_726_ == 0)
{
lean_object* v___x_727_; 
lean_dec(v___x_725_);
v___x_727_ = lean_box(0);
return v___x_727_;
}
else
{
lean_object* v___x_728_; lean_object* v___x_729_; uint8_t v___x_730_; 
v___x_728_ = lean_nat_sub(v___x_725_, v___x_717_);
lean_dec(v___x_725_);
v___x_729_ = lean_nat_add(v_startInclusive_723_, v___x_728_);
v___x_730_ = lean_string_memcmp(v_str_722_, v_pat_718_, v___x_729_, v___x_719_, v___x_717_);
lean_dec(v___x_729_);
if (v___x_730_ == 0)
{
lean_object* v___x_731_; 
lean_dec(v___x_728_);
v___x_731_ = lean_box(0);
return v___x_731_;
}
else
{
lean_object* v___x_732_; lean_object* v___x_733_; 
v___x_732_ = l_String_Slice_pos_x21(v_s_720_, v___x_728_);
lean_dec(v___x_728_);
v___x_733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_733_, 0, v___x_732_);
return v___x_733_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed(lean_object* v___x_734_, lean_object* v_pat_735_, lean_object* v___x_736_, lean_object* v_s_737_, lean_object* v_x_738_){
_start:
{
lean_object* v_res_739_; 
v_res_739_ = l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0(v___x_734_, v_pat_735_, v___x_736_, v_s_737_, v_x_738_);
lean_dec_ref(v_s_737_);
lean_dec(v___x_736_);
lean_dec_ref(v_pat_735_);
lean_dec(v___x_734_);
return v_res_739_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1(lean_object* v_pat_740_){
_start:
{
lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___f_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; 
v___x_741_ = lean_unsigned_to_nat(0u);
v___x_742_ = lean_string_utf8_byte_size(v_pat_740_);
lean_inc_ref(v_pat_740_);
v___f_743_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_instBackwardPattern__1___lam__0___boxed), 5, 3);
lean_closure_set(v___f_743_, 0, v___x_742_);
lean_closure_set(v___f_743_, 1, v_pat_740_);
lean_closure_set(v___f_743_, 2, v___x_741_);
v___x_744_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_744_, 0, v_pat_740_);
lean_ctor_set(v___x_744_, 1, v___x_741_);
lean_ctor_set(v___x_744_, 2, v___x_742_);
lean_inc_ref(v___x_744_);
v___x_745_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_skipSuffix_x3f___boxed), 2, 1);
lean_closure_set(v___x_745_, 0, v___x_744_);
v___x_746_ = lean_alloc_closure((void*)(l_String_Slice_Pattern_BackwardSliceSearcher_endsWith___boxed), 2, 1);
lean_closure_set(v___x_746_, 0, v___x_744_);
v___x_747_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_747_, 0, v___x_745_);
lean_ctor_set(v___x_747_, 1, v___f_743_);
lean_ctor_set(v___x_747_, 2, v___x_746_);
return v___x_747_;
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
