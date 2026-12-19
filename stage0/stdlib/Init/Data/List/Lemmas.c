// Lean compiler output
// Module: Init.Data.List.Lemmas
// Imports: public import Init.Data.List.BasicAux import all Init.Data.List.BasicAux public import Init.Data.List.Control import all Init.Data.List.Control public import Init.BinderPredicates import Init.Grind.Annotated public import Init.Data.BEq public import Init.Data.Option.Instances import Init.Data.Bool import Init.Data.Option.Lemmas import Init.TacticsExtra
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_set_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_set_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_isEqv_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_isEqv_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x21_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x21_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLastD_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLastD_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__instDecidableEqList_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__instDecidableEqList_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__Option_isSome_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__Option_isSome_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_flatten_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_flatten_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_findSome_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_findSome_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap__replicate_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap__replicate_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_reverseAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_reverseAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlRecOn___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlRecOn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldlRecOn(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_partition_loop_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_partition_loop_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_dropLast_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_dropLast_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_splitAt_go_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_splitAt_go_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___redArg(uint8_t v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_){
_start:
{
if (v_x_1_ == 0)
{
lean_object* v___x_4_; lean_object* v___x_5_; 
lean_dec(v_h__1_2_);
v___x_4_ = lean_box(0);
v___x_5_ = lean_apply_1(v_h__2_3_, v___x_4_);
return v___x_5_;
}
else
{
lean_object* v___x_6_; lean_object* v___x_7_; 
lean_dec(v_h__2_3_);
v___x_6_ = lean_box(0);
v___x_7_ = lean_apply_1(v_h__1_2_, v___x_6_);
return v___x_7_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___redArg___boxed(lean_object* v_x_8_, lean_object* v_h__1_9_, lean_object* v_h__2_10_){
_start:
{
uint8_t v_x_24__boxed_11_; lean_object* v_res_12_; 
v_x_24__boxed_11_ = lean_unbox(v_x_8_);
v_res_12_ = l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___redArg(v_x_24__boxed_11_, v_h__1_9_, v_h__2_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter(lean_object* v_motive_13_, uint8_t v_x_14_, lean_object* v_h__1_15_, lean_object* v_h__2_16_){
_start:
{
if (v_x_14_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; 
lean_dec(v_h__1_15_);
v___x_17_ = lean_box(0);
v___x_18_ = lean_apply_1(v_h__2_16_, v___x_17_);
return v___x_18_;
}
else
{
lean_object* v___x_19_; lean_object* v___x_20_; 
lean_dec(v_h__2_16_);
v___x_19_ = lean_box(0);
v___x_20_ = lean_apply_1(v_h__1_15_, v___x_19_);
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter___boxed(lean_object* v_motive_21_, lean_object* v_x_22_, lean_object* v_h__1_23_, lean_object* v_h__2_24_){
_start:
{
uint8_t v_x_35__boxed_25_; lean_object* v_res_26_; 
v_x_35__boxed_25_ = lean_unbox(v_x_22_);
v_res_26_ = l___private_Init_Data_List_Lemmas_0__List_filter_match__1_splitter(v_motive_21_, v_x_35__boxed_25_, v_h__1_23_, v_h__2_24_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_set_match__1_splitter___redArg(lean_object* v_x_27_, lean_object* v_x_28_, lean_object* v_x_29_, lean_object* v_h__1_30_, lean_object* v_h__2_31_, lean_object* v_h__3_32_){
_start:
{
if (lean_obj_tag(v_x_27_) == 0)
{
lean_object* v___x_33_; 
lean_dec(v_h__2_31_);
lean_dec(v_h__1_30_);
v___x_33_ = lean_apply_2(v_h__3_32_, v_x_28_, v_x_29_);
return v___x_33_;
}
else
{
lean_object* v_head_34_; lean_object* v_tail_35_; lean_object* v_zero_36_; uint8_t v_isZero_37_; 
lean_dec(v_h__3_32_);
v_head_34_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_head_34_);
v_tail_35_ = lean_ctor_get(v_x_27_, 1);
lean_inc(v_tail_35_);
lean_dec_ref_known(v_x_27_, 2);
v_zero_36_ = lean_unsigned_to_nat(0u);
v_isZero_37_ = lean_nat_dec_eq(v_x_28_, v_zero_36_);
if (v_isZero_37_ == 1)
{
lean_object* v___x_38_; 
lean_dec(v_h__2_31_);
lean_dec(v_x_28_);
v___x_38_ = lean_apply_3(v_h__1_30_, v_head_34_, v_tail_35_, v_x_29_);
return v___x_38_;
}
else
{
lean_object* v_one_39_; lean_object* v_n_40_; lean_object* v___x_41_; 
lean_dec(v_h__1_30_);
v_one_39_ = lean_unsigned_to_nat(1u);
v_n_40_ = lean_nat_sub(v_x_28_, v_one_39_);
lean_dec(v_x_28_);
v___x_41_ = lean_apply_4(v_h__2_31_, v_head_34_, v_tail_35_, v_n_40_, v_x_29_);
return v___x_41_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_set_match__1_splitter(lean_object* v_00_u03b1_42_, lean_object* v_motive_43_, lean_object* v_x_44_, lean_object* v_x_45_, lean_object* v_x_46_, lean_object* v_h__1_47_, lean_object* v_h__2_48_, lean_object* v_h__3_49_){
_start:
{
if (lean_obj_tag(v_x_44_) == 0)
{
lean_object* v___x_50_; 
lean_dec(v_h__2_48_);
lean_dec(v_h__1_47_);
v___x_50_ = lean_apply_2(v_h__3_49_, v_x_45_, v_x_46_);
return v___x_50_;
}
else
{
lean_object* v_head_51_; lean_object* v_tail_52_; lean_object* v_zero_53_; uint8_t v_isZero_54_; 
lean_dec(v_h__3_49_);
v_head_51_ = lean_ctor_get(v_x_44_, 0);
lean_inc(v_head_51_);
v_tail_52_ = lean_ctor_get(v_x_44_, 1);
lean_inc(v_tail_52_);
lean_dec_ref_known(v_x_44_, 2);
v_zero_53_ = lean_unsigned_to_nat(0u);
v_isZero_54_ = lean_nat_dec_eq(v_x_45_, v_zero_53_);
if (v_isZero_54_ == 1)
{
lean_object* v___x_55_; 
lean_dec(v_h__2_48_);
lean_dec(v_x_45_);
v___x_55_ = lean_apply_3(v_h__1_47_, v_head_51_, v_tail_52_, v_x_46_);
return v___x_55_;
}
else
{
lean_object* v_one_56_; lean_object* v_n_57_; lean_object* v___x_58_; 
lean_dec(v_h__1_47_);
v_one_56_ = lean_unsigned_to_nat(1u);
v_n_57_ = lean_nat_sub(v_x_45_, v_one_56_);
lean_dec(v_x_45_);
v___x_58_ = lean_apply_4(v_h__2_48_, v_head_51_, v_tail_52_, v_n_57_, v_x_46_);
return v___x_58_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_isEqv_match__1_splitter___redArg(lean_object* v_x_59_, lean_object* v_x_60_, lean_object* v_x_61_, lean_object* v_h__1_62_, lean_object* v_h__2_63_, lean_object* v_h__3_64_){
_start:
{
if (lean_obj_tag(v_x_59_) == 0)
{
lean_dec(v_h__2_63_);
if (lean_obj_tag(v_x_60_) == 0)
{
lean_object* v___x_65_; 
lean_dec(v_h__3_64_);
v___x_65_ = lean_apply_1(v_h__1_62_, v_x_61_);
return v___x_65_;
}
else
{
lean_object* v___x_66_; 
lean_dec(v_h__1_62_);
v___x_66_ = lean_apply_5(v_h__3_64_, v_x_59_, v_x_60_, v_x_61_, lean_box(0), lean_box(0));
return v___x_66_;
}
}
else
{
lean_dec(v_h__1_62_);
if (lean_obj_tag(v_x_60_) == 0)
{
lean_object* v___x_67_; 
lean_dec(v_h__2_63_);
v___x_67_ = lean_apply_5(v_h__3_64_, v_x_59_, v_x_60_, v_x_61_, lean_box(0), lean_box(0));
return v___x_67_;
}
else
{
lean_object* v_head_68_; lean_object* v_tail_69_; lean_object* v_head_70_; lean_object* v_tail_71_; lean_object* v___x_72_; 
lean_dec(v_h__3_64_);
v_head_68_ = lean_ctor_get(v_x_59_, 0);
lean_inc(v_head_68_);
v_tail_69_ = lean_ctor_get(v_x_59_, 1);
lean_inc(v_tail_69_);
lean_dec_ref_known(v_x_59_, 2);
v_head_70_ = lean_ctor_get(v_x_60_, 0);
lean_inc(v_head_70_);
v_tail_71_ = lean_ctor_get(v_x_60_, 1);
lean_inc(v_tail_71_);
lean_dec_ref_known(v_x_60_, 2);
v___x_72_ = lean_apply_5(v_h__2_63_, v_head_68_, v_tail_69_, v_head_70_, v_tail_71_, v_x_61_);
return v___x_72_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_isEqv_match__1_splitter(lean_object* v_00_u03b1_73_, lean_object* v_motive_74_, lean_object* v_x_75_, lean_object* v_x_76_, lean_object* v_x_77_, lean_object* v_h__1_78_, lean_object* v_h__2_79_, lean_object* v_h__3_80_){
_start:
{
if (lean_obj_tag(v_x_75_) == 0)
{
lean_dec(v_h__2_79_);
if (lean_obj_tag(v_x_76_) == 0)
{
lean_object* v___x_81_; 
lean_dec(v_h__3_80_);
v___x_81_ = lean_apply_1(v_h__1_78_, v_x_77_);
return v___x_81_;
}
else
{
lean_object* v___x_82_; 
lean_dec(v_h__1_78_);
v___x_82_ = lean_apply_5(v_h__3_80_, v_x_75_, v_x_76_, v_x_77_, lean_box(0), lean_box(0));
return v___x_82_;
}
}
else
{
lean_dec(v_h__1_78_);
if (lean_obj_tag(v_x_76_) == 0)
{
lean_object* v___x_83_; 
lean_dec(v_h__2_79_);
v___x_83_ = lean_apply_5(v_h__3_80_, v_x_75_, v_x_76_, v_x_77_, lean_box(0), lean_box(0));
return v___x_83_;
}
else
{
lean_object* v_head_84_; lean_object* v_tail_85_; lean_object* v_head_86_; lean_object* v_tail_87_; lean_object* v___x_88_; 
lean_dec(v_h__3_80_);
v_head_84_ = lean_ctor_get(v_x_75_, 0);
lean_inc(v_head_84_);
v_tail_85_ = lean_ctor_get(v_x_75_, 1);
lean_inc(v_tail_85_);
lean_dec_ref_known(v_x_75_, 2);
v_head_86_ = lean_ctor_get(v_x_76_, 0);
lean_inc(v_head_86_);
v_tail_87_ = lean_ctor_get(v_x_76_, 1);
lean_inc(v_tail_87_);
lean_dec_ref_known(v_x_76_, 2);
v___x_88_ = lean_apply_5(v_h__2_79_, v_head_84_, v_tail_85_, v_head_86_, v_tail_87_, v_x_77_);
return v___x_88_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_match__1_splitter___redArg(lean_object* v_x_89_, lean_object* v_h__1_90_, lean_object* v_h__2_91_, lean_object* v_h__3_92_){
_start:
{
if (lean_obj_tag(v_x_89_) == 0)
{
lean_object* v___x_93_; 
lean_dec(v_h__3_92_);
lean_dec(v_h__2_91_);
v___x_93_ = lean_apply_1(v_h__1_90_, lean_box(0));
return v___x_93_;
}
else
{
lean_object* v_tail_94_; 
lean_dec(v_h__1_90_);
v_tail_94_ = lean_ctor_get(v_x_89_, 1);
if (lean_obj_tag(v_tail_94_) == 0)
{
lean_object* v_head_95_; lean_object* v___x_96_; 
lean_dec(v_h__3_92_);
v_head_95_ = lean_ctor_get(v_x_89_, 0);
lean_inc(v_head_95_);
lean_dec_ref_known(v_x_89_, 2);
v___x_96_ = lean_apply_2(v_h__2_91_, v_head_95_, lean_box(0));
return v___x_96_;
}
else
{
lean_object* v_head_97_; lean_object* v_head_98_; lean_object* v_tail_99_; lean_object* v___x_100_; 
lean_inc_ref(v_tail_94_);
lean_dec(v_h__2_91_);
v_head_97_ = lean_ctor_get(v_x_89_, 0);
lean_inc(v_head_97_);
lean_dec_ref_known(v_x_89_, 2);
v_head_98_ = lean_ctor_get(v_tail_94_, 0);
lean_inc(v_head_98_);
v_tail_99_ = lean_ctor_get(v_tail_94_, 1);
lean_inc(v_tail_99_);
lean_dec_ref_known(v_tail_94_, 2);
v___x_100_ = lean_apply_4(v_h__3_92_, v_head_97_, v_head_98_, v_tail_99_, lean_box(0));
return v___x_100_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_match__1_splitter(lean_object* v_00_u03b1_101_, lean_object* v_motive_102_, lean_object* v_x_103_, lean_object* v_x_104_, lean_object* v_h__1_105_, lean_object* v_h__2_106_, lean_object* v_h__3_107_){
_start:
{
if (lean_obj_tag(v_x_103_) == 0)
{
lean_object* v___x_108_; 
lean_dec(v_h__3_107_);
lean_dec(v_h__2_106_);
v___x_108_ = lean_apply_1(v_h__1_105_, lean_box(0));
return v___x_108_;
}
else
{
lean_object* v_tail_109_; 
lean_dec(v_h__1_105_);
v_tail_109_ = lean_ctor_get(v_x_103_, 1);
if (lean_obj_tag(v_tail_109_) == 0)
{
lean_object* v_head_110_; lean_object* v___x_111_; 
lean_dec(v_h__3_107_);
v_head_110_ = lean_ctor_get(v_x_103_, 0);
lean_inc(v_head_110_);
lean_dec_ref_known(v_x_103_, 2);
v___x_111_ = lean_apply_2(v_h__2_106_, v_head_110_, lean_box(0));
return v___x_111_;
}
else
{
lean_object* v_head_112_; lean_object* v_head_113_; lean_object* v_tail_114_; lean_object* v___x_115_; 
lean_inc_ref(v_tail_109_);
lean_dec(v_h__2_106_);
v_head_112_ = lean_ctor_get(v_x_103_, 0);
lean_inc(v_head_112_);
lean_dec_ref_known(v_x_103_, 2);
v_head_113_ = lean_ctor_get(v_tail_109_, 0);
lean_inc(v_head_113_);
v_tail_114_ = lean_ctor_get(v_tail_109_, 1);
lean_inc(v_tail_114_);
lean_dec_ref_known(v_tail_109_, 2);
v___x_115_ = lean_apply_4(v_h__3_107_, v_head_112_, v_head_113_, v_tail_114_, lean_box(0));
return v___x_115_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x21_match__1_splitter___redArg(lean_object* v_x_116_, lean_object* v_h__1_117_, lean_object* v_h__2_118_){
_start:
{
if (lean_obj_tag(v_x_116_) == 0)
{
lean_object* v___x_119_; lean_object* v___x_120_; 
lean_dec(v_h__2_118_);
v___x_119_ = lean_box(0);
v___x_120_ = lean_apply_1(v_h__1_117_, v___x_119_);
return v___x_120_;
}
else
{
lean_object* v_head_121_; lean_object* v_tail_122_; lean_object* v___x_123_; 
lean_dec(v_h__1_117_);
v_head_121_ = lean_ctor_get(v_x_116_, 0);
lean_inc(v_head_121_);
v_tail_122_ = lean_ctor_get(v_x_116_, 1);
lean_inc(v_tail_122_);
lean_dec_ref_known(v_x_116_, 2);
v___x_123_ = lean_apply_2(v_h__2_118_, v_head_121_, v_tail_122_);
return v___x_123_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x21_match__1_splitter(lean_object* v_00_u03b1_124_, lean_object* v_motive_125_, lean_object* v_x_126_, lean_object* v_h__1_127_, lean_object* v_h__2_128_){
_start:
{
if (lean_obj_tag(v_x_126_) == 0)
{
lean_object* v___x_129_; lean_object* v___x_130_; 
lean_dec(v_h__2_128_);
v___x_129_ = lean_box(0);
v___x_130_ = lean_apply_1(v_h__1_127_, v___x_129_);
return v___x_130_;
}
else
{
lean_object* v_head_131_; lean_object* v_tail_132_; lean_object* v___x_133_; 
lean_dec(v_h__1_127_);
v_head_131_ = lean_ctor_get(v_x_126_, 0);
lean_inc(v_head_131_);
v_tail_132_ = lean_ctor_get(v_x_126_, 1);
lean_inc(v_tail_132_);
lean_dec_ref_known(v_x_126_, 2);
v___x_133_ = lean_apply_2(v_h__2_128_, v_head_131_, v_tail_132_);
return v___x_133_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x3f_match__1_splitter___redArg(lean_object* v_x_134_, lean_object* v_h__1_135_, lean_object* v_h__2_136_){
_start:
{
if (lean_obj_tag(v_x_134_) == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; 
lean_dec(v_h__2_136_);
v___x_137_ = lean_box(0);
v___x_138_ = lean_apply_1(v_h__1_135_, v___x_137_);
return v___x_138_;
}
else
{
lean_object* v_head_139_; lean_object* v_tail_140_; lean_object* v___x_141_; 
lean_dec(v_h__1_135_);
v_head_139_ = lean_ctor_get(v_x_134_, 0);
lean_inc(v_head_139_);
v_tail_140_ = lean_ctor_get(v_x_134_, 1);
lean_inc(v_tail_140_);
lean_dec_ref_known(v_x_134_, 2);
v___x_141_ = lean_apply_2(v_h__2_136_, v_head_139_, v_tail_140_);
return v___x_141_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLast_x3f_match__1_splitter(lean_object* v_00_u03b1_142_, lean_object* v_motive_143_, lean_object* v_x_144_, lean_object* v_h__1_145_, lean_object* v_h__2_146_){
_start:
{
if (lean_obj_tag(v_x_144_) == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; 
lean_dec(v_h__2_146_);
v___x_147_ = lean_box(0);
v___x_148_ = lean_apply_1(v_h__1_145_, v___x_147_);
return v___x_148_;
}
else
{
lean_object* v_head_149_; lean_object* v_tail_150_; lean_object* v___x_151_; 
lean_dec(v_h__1_145_);
v_head_149_ = lean_ctor_get(v_x_144_, 0);
lean_inc(v_head_149_);
v_tail_150_ = lean_ctor_get(v_x_144_, 1);
lean_inc(v_tail_150_);
lean_dec_ref_known(v_x_144_, 2);
v___x_151_ = lean_apply_2(v_h__2_146_, v_head_149_, v_tail_150_);
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLastD_match__1_splitter___redArg(lean_object* v_x_152_, lean_object* v_x_153_, lean_object* v_h__1_154_, lean_object* v_h__2_155_){
_start:
{
if (lean_obj_tag(v_x_152_) == 0)
{
lean_object* v___x_156_; 
lean_dec(v_h__2_155_);
v___x_156_ = lean_apply_1(v_h__1_154_, v_x_153_);
return v___x_156_;
}
else
{
lean_object* v_head_157_; lean_object* v_tail_158_; lean_object* v___x_159_; 
lean_dec(v_h__1_154_);
v_head_157_ = lean_ctor_get(v_x_152_, 0);
lean_inc(v_head_157_);
v_tail_158_ = lean_ctor_get(v_x_152_, 1);
lean_inc(v_tail_158_);
lean_dec_ref_known(v_x_152_, 2);
v___x_159_ = lean_apply_3(v_h__2_155_, v_head_157_, v_tail_158_, v_x_153_);
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_getLastD_match__1_splitter(lean_object* v_00_u03b1_160_, lean_object* v_motive_161_, lean_object* v_x_162_, lean_object* v_x_163_, lean_object* v_h__1_164_, lean_object* v_h__2_165_){
_start:
{
if (lean_obj_tag(v_x_162_) == 0)
{
lean_object* v___x_166_; 
lean_dec(v_h__2_165_);
v___x_166_ = lean_apply_1(v_h__1_164_, v_x_163_);
return v___x_166_;
}
else
{
lean_object* v_head_167_; lean_object* v_tail_168_; lean_object* v___x_169_; 
lean_dec(v_h__1_164_);
v_head_167_ = lean_ctor_get(v_x_162_, 0);
lean_inc(v_head_167_);
v_tail_168_ = lean_ctor_get(v_x_162_, 1);
lean_inc(v_tail_168_);
lean_dec_ref_known(v_x_162_, 2);
v___x_169_ = lean_apply_3(v_h__2_165_, v_head_167_, v_tail_168_, v_x_163_);
return v___x_169_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__instDecidableEqList_match__1_splitter___redArg(lean_object* v_ys_170_, lean_object* v_h__1_171_, lean_object* v_h__2_172_){
_start:
{
if (lean_obj_tag(v_ys_170_) == 0)
{
lean_object* v___x_173_; lean_object* v___x_174_; 
lean_dec(v_h__2_172_);
v___x_173_ = lean_box(0);
v___x_174_ = lean_apply_1(v_h__1_171_, v___x_173_);
return v___x_174_;
}
else
{
lean_object* v_head_175_; lean_object* v_tail_176_; lean_object* v___x_177_; 
lean_dec(v_h__1_171_);
v_head_175_ = lean_ctor_get(v_ys_170_, 0);
lean_inc(v_head_175_);
v_tail_176_ = lean_ctor_get(v_ys_170_, 1);
lean_inc(v_tail_176_);
lean_dec_ref_known(v_ys_170_, 2);
v___x_177_ = lean_apply_2(v_h__2_172_, v_head_175_, v_tail_176_);
return v___x_177_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__instDecidableEqList_match__1_splitter(lean_object* v_00_u03b1_178_, lean_object* v_motive_179_, lean_object* v_ys_180_, lean_object* v_h__1_181_, lean_object* v_h__2_182_){
_start:
{
if (lean_obj_tag(v_ys_180_) == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; 
lean_dec(v_h__2_182_);
v___x_183_ = lean_box(0);
v___x_184_ = lean_apply_1(v_h__1_181_, v___x_183_);
return v___x_184_;
}
else
{
lean_object* v_head_185_; lean_object* v_tail_186_; lean_object* v___x_187_; 
lean_dec(v_h__1_181_);
v_head_185_ = lean_ctor_get(v_ys_180_, 0);
lean_inc(v_head_185_);
v_tail_186_ = lean_ctor_get(v_ys_180_, 1);
lean_inc(v_tail_186_);
lean_dec_ref_known(v_ys_180_, 2);
v___x_187_ = lean_apply_2(v_h__2_182_, v_head_185_, v_tail_186_);
return v___x_187_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap_match__1_splitter___redArg(lean_object* v_x_188_, lean_object* v_h__1_189_, lean_object* v_h__2_190_){
_start:
{
if (lean_obj_tag(v_x_188_) == 0)
{
lean_object* v___x_191_; lean_object* v___x_192_; 
lean_dec(v_h__2_190_);
v___x_191_ = lean_box(0);
v___x_192_ = lean_apply_1(v_h__1_189_, v___x_191_);
return v___x_192_;
}
else
{
lean_object* v_val_193_; lean_object* v___x_194_; 
lean_dec(v_h__1_189_);
v_val_193_ = lean_ctor_get(v_x_188_, 0);
lean_inc(v_val_193_);
lean_dec_ref_known(v_x_188_, 1);
v___x_194_ = lean_apply_1(v_h__2_190_, v_val_193_);
return v___x_194_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap_match__1_splitter(lean_object* v_00_u03b2_195_, lean_object* v_motive_196_, lean_object* v_x_197_, lean_object* v_h__1_198_, lean_object* v_h__2_199_){
_start:
{
if (lean_obj_tag(v_x_197_) == 0)
{
lean_object* v___x_200_; lean_object* v___x_201_; 
lean_dec(v_h__2_199_);
v___x_200_ = lean_box(0);
v___x_201_ = lean_apply_1(v_h__1_198_, v___x_200_);
return v___x_201_;
}
else
{
lean_object* v_val_202_; lean_object* v___x_203_; 
lean_dec(v_h__1_198_);
v_val_202_ = lean_ctor_get(v_x_197_, 0);
lean_inc(v_val_202_);
lean_dec_ref_known(v_x_197_, 1);
v___x_203_ = lean_apply_1(v_h__2_199_, v_val_202_);
return v___x_203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__Option_isSome_match__1_splitter___redArg(lean_object* v_x_204_, lean_object* v_h__1_205_, lean_object* v_h__2_206_){
_start:
{
if (lean_obj_tag(v_x_204_) == 0)
{
lean_object* v___x_207_; lean_object* v___x_208_; 
lean_dec(v_h__1_205_);
v___x_207_ = lean_box(0);
v___x_208_ = lean_apply_1(v_h__2_206_, v___x_207_);
return v___x_208_;
}
else
{
lean_object* v_val_209_; lean_object* v___x_210_; 
lean_dec(v_h__2_206_);
v_val_209_ = lean_ctor_get(v_x_204_, 0);
lean_inc(v_val_209_);
lean_dec_ref_known(v_x_204_, 1);
v___x_210_ = lean_apply_1(v_h__1_205_, v_val_209_);
return v___x_210_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__Option_isSome_match__1_splitter(lean_object* v_00_u03b1_211_, lean_object* v_motive_212_, lean_object* v_x_213_, lean_object* v_h__1_214_, lean_object* v_h__2_215_){
_start:
{
if (lean_obj_tag(v_x_213_) == 0)
{
lean_object* v___x_216_; lean_object* v___x_217_; 
lean_dec(v_h__1_214_);
v___x_216_ = lean_box(0);
v___x_217_ = lean_apply_1(v_h__2_215_, v___x_216_);
return v___x_217_;
}
else
{
lean_object* v_val_218_; lean_object* v___x_219_; 
lean_dec(v_h__2_215_);
v_val_218_ = lean_ctor_get(v_x_213_, 0);
lean_inc(v_val_218_);
lean_dec_ref_known(v_x_213_, 1);
v___x_219_ = lean_apply_1(v_h__1_214_, v_val_218_);
return v___x_219_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_flatten_match__1_splitter___redArg(lean_object* v_x_220_, lean_object* v_h__1_221_, lean_object* v_h__2_222_){
_start:
{
if (lean_obj_tag(v_x_220_) == 0)
{
lean_object* v___x_223_; lean_object* v___x_224_; 
lean_dec(v_h__2_222_);
v___x_223_ = lean_box(0);
v___x_224_ = lean_apply_1(v_h__1_221_, v___x_223_);
return v___x_224_;
}
else
{
lean_object* v_head_225_; lean_object* v_tail_226_; lean_object* v___x_227_; 
lean_dec(v_h__1_221_);
v_head_225_ = lean_ctor_get(v_x_220_, 0);
lean_inc(v_head_225_);
v_tail_226_ = lean_ctor_get(v_x_220_, 1);
lean_inc(v_tail_226_);
lean_dec_ref_known(v_x_220_, 2);
v___x_227_ = lean_apply_2(v_h__2_222_, v_head_225_, v_tail_226_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_flatten_match__1_splitter(lean_object* v_00_u03b1_228_, lean_object* v_motive_229_, lean_object* v_x_230_, lean_object* v_h__1_231_, lean_object* v_h__2_232_){
_start:
{
if (lean_obj_tag(v_x_230_) == 0)
{
lean_object* v___x_233_; lean_object* v___x_234_; 
lean_dec(v_h__2_232_);
v___x_233_ = lean_box(0);
v___x_234_ = lean_apply_1(v_h__1_231_, v___x_233_);
return v___x_234_;
}
else
{
lean_object* v_head_235_; lean_object* v_tail_236_; lean_object* v___x_237_; 
lean_dec(v_h__1_231_);
v_head_235_ = lean_ctor_get(v_x_230_, 0);
lean_inc(v_head_235_);
v_tail_236_ = lean_ctor_get(v_x_230_, 1);
lean_inc(v_tail_236_);
lean_dec_ref_known(v_x_230_, 2);
v___x_237_ = lean_apply_2(v_h__2_232_, v_head_235_, v_tail_236_);
return v___x_237_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_findSome_x3f_match__1_splitter___redArg(lean_object* v_x_238_, lean_object* v_h__1_239_, lean_object* v_h__2_240_){
_start:
{
if (lean_obj_tag(v_x_238_) == 0)
{
lean_object* v___x_241_; lean_object* v___x_242_; 
lean_dec(v_h__1_239_);
v___x_241_ = lean_box(0);
v___x_242_ = lean_apply_1(v_h__2_240_, v___x_241_);
return v___x_242_;
}
else
{
lean_object* v_val_243_; lean_object* v___x_244_; 
lean_dec(v_h__2_240_);
v_val_243_ = lean_ctor_get(v_x_238_, 0);
lean_inc(v_val_243_);
lean_dec_ref_known(v_x_238_, 1);
v___x_244_ = lean_apply_1(v_h__1_239_, v_val_243_);
return v___x_244_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_findSome_x3f_match__1_splitter(lean_object* v_00_u03b2_245_, lean_object* v_motive_246_, lean_object* v_x_247_, lean_object* v_h__1_248_, lean_object* v_h__2_249_){
_start:
{
if (lean_obj_tag(v_x_247_) == 0)
{
lean_object* v___x_250_; lean_object* v___x_251_; 
lean_dec(v_h__1_248_);
v___x_250_ = lean_box(0);
v___x_251_ = lean_apply_1(v_h__2_249_, v___x_250_);
return v___x_251_;
}
else
{
lean_object* v_val_252_; lean_object* v___x_253_; 
lean_dec(v_h__2_249_);
v_val_252_ = lean_ctor_get(v_x_247_, 0);
lean_inc(v_val_252_);
lean_dec_ref_known(v_x_247_, 1);
v___x_253_ = lean_apply_1(v_h__1_248_, v_val_252_);
return v___x_253_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___redArg(lean_object* v_x_254_, lean_object* v_x_255_, lean_object* v_h__1_256_, lean_object* v_h__2_257_){
_start:
{
lean_object* v_zero_258_; uint8_t v_isZero_259_; 
v_zero_258_ = lean_unsigned_to_nat(0u);
v_isZero_259_ = lean_nat_dec_eq(v_x_254_, v_zero_258_);
if (v_isZero_259_ == 1)
{
lean_object* v___x_260_; 
lean_dec(v_h__2_257_);
v___x_260_ = lean_apply_1(v_h__1_256_, v_x_255_);
return v___x_260_;
}
else
{
lean_object* v_one_261_; lean_object* v_n_262_; lean_object* v___x_263_; 
lean_dec(v_h__1_256_);
v_one_261_ = lean_unsigned_to_nat(1u);
v_n_262_ = lean_nat_sub(v_x_254_, v_one_261_);
v___x_263_ = lean_apply_2(v_h__2_257_, v_n_262_, v_x_255_);
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___redArg___boxed(lean_object* v_x_264_, lean_object* v_x_265_, lean_object* v_h__1_266_, lean_object* v_h__2_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___redArg(v_x_264_, v_x_265_, v_h__1_266_, v_h__2_267_);
lean_dec(v_x_264_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter(lean_object* v_00_u03b1_269_, lean_object* v_motive_270_, lean_object* v_x_271_, lean_object* v_x_272_, lean_object* v_h__1_273_, lean_object* v_h__2_274_){
_start:
{
lean_object* v_zero_275_; uint8_t v_isZero_276_; 
v_zero_275_ = lean_unsigned_to_nat(0u);
v_isZero_276_ = lean_nat_dec_eq(v_x_271_, v_zero_275_);
if (v_isZero_276_ == 1)
{
lean_object* v___x_277_; 
lean_dec(v_h__2_274_);
v___x_277_ = lean_apply_1(v_h__1_273_, v_x_272_);
return v___x_277_;
}
else
{
lean_object* v_one_278_; lean_object* v_n_279_; lean_object* v___x_280_; 
lean_dec(v_h__1_273_);
v_one_278_ = lean_unsigned_to_nat(1u);
v_n_279_ = lean_nat_sub(v_x_271_, v_one_278_);
v___x_280_ = lean_apply_2(v_h__2_274_, v_n_279_, v_x_272_);
return v___x_280_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter___boxed(lean_object* v_00_u03b1_281_, lean_object* v_motive_282_, lean_object* v_x_283_, lean_object* v_x_284_, lean_object* v_h__1_285_, lean_object* v_h__2_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l___private_Init_Data_List_Lemmas_0__List_replicate_match__1_splitter(v_00_u03b1_281_, v_motive_282_, v_x_283_, v_x_284_, v_h__1_285_, v_h__2_286_);
lean_dec(v_x_283_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap__replicate_match__1_splitter___redArg(lean_object* v_x_288_, lean_object* v_h__1_289_, lean_object* v_h__2_290_){
_start:
{
if (lean_obj_tag(v_x_288_) == 0)
{
lean_object* v___x_291_; lean_object* v___x_292_; 
lean_dec(v_h__2_290_);
v___x_291_ = lean_box(0);
v___x_292_ = lean_apply_1(v_h__1_289_, v___x_291_);
return v___x_292_;
}
else
{
lean_object* v_val_293_; lean_object* v___x_294_; 
lean_dec(v_h__1_289_);
v_val_293_ = lean_ctor_get(v_x_288_, 0);
lean_inc(v_val_293_);
lean_dec_ref_known(v_x_288_, 1);
v___x_294_ = lean_apply_1(v_h__2_290_, v_val_293_);
return v___x_294_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_filterMap__replicate_match__1_splitter(lean_object* v_00_u03b2_295_, lean_object* v_motive_296_, lean_object* v_x_297_, lean_object* v_h__1_298_, lean_object* v_h__2_299_){
_start:
{
if (lean_obj_tag(v_x_297_) == 0)
{
lean_object* v___x_300_; lean_object* v___x_301_; 
lean_dec(v_h__2_299_);
v___x_300_ = lean_box(0);
v___x_301_ = lean_apply_1(v_h__1_298_, v___x_300_);
return v___x_301_;
}
else
{
lean_object* v_val_302_; lean_object* v___x_303_; 
lean_dec(v_h__1_298_);
v_val_302_ = lean_ctor_get(v_x_297_, 0);
lean_inc(v_val_302_);
lean_dec_ref_known(v_x_297_, 1);
v___x_303_ = lean_apply_1(v_h__2_299_, v_val_302_);
return v___x_303_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_reverseAux_match__1_splitter___redArg(lean_object* v_x_304_, lean_object* v_x_305_, lean_object* v_h__1_306_, lean_object* v_h__2_307_){
_start:
{
if (lean_obj_tag(v_x_304_) == 0)
{
lean_object* v___x_308_; 
lean_dec(v_h__2_307_);
v___x_308_ = lean_apply_1(v_h__1_306_, v_x_305_);
return v___x_308_;
}
else
{
lean_object* v_head_309_; lean_object* v_tail_310_; lean_object* v___x_311_; 
lean_dec(v_h__1_306_);
v_head_309_ = lean_ctor_get(v_x_304_, 0);
lean_inc(v_head_309_);
v_tail_310_ = lean_ctor_get(v_x_304_, 1);
lean_inc(v_tail_310_);
lean_dec_ref_known(v_x_304_, 2);
v___x_311_ = lean_apply_3(v_h__2_307_, v_head_309_, v_tail_310_, v_x_305_);
return v___x_311_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_reverseAux_match__1_splitter(lean_object* v_00_u03b1_312_, lean_object* v_motive_313_, lean_object* v_x_314_, lean_object* v_x_315_, lean_object* v_h__1_316_, lean_object* v_h__2_317_){
_start:
{
if (lean_obj_tag(v_x_314_) == 0)
{
lean_object* v___x_318_; 
lean_dec(v_h__2_317_);
v___x_318_ = lean_apply_1(v_h__1_316_, v_x_315_);
return v___x_318_;
}
else
{
lean_object* v_head_319_; lean_object* v_tail_320_; lean_object* v___x_321_; 
lean_dec(v_h__1_316_);
v_head_319_ = lean_ctor_get(v_x_314_, 0);
lean_inc(v_head_319_);
v_tail_320_ = lean_ctor_get(v_x_314_, 1);
lean_inc(v_tail_320_);
lean_dec_ref_known(v_x_314_, 2);
v___x_321_ = lean_apply_3(v_h__2_317_, v_head_319_, v_tail_320_, v_x_315_);
return v___x_321_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlRecOn___redArg___lam__0(lean_object* v_x_322_, lean_object* v_y_323_, lean_object* v_hy_324_, lean_object* v_x_325_, lean_object* v_hx_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = lean_apply_4(v_x_322_, v_y_323_, v_hy_324_, v_x_325_, lean_box(0));
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_List_foldlRecOn___redArg(lean_object* v_x_328_, lean_object* v_x_329_, lean_object* v_x_330_, lean_object* v_x_331_, lean_object* v_x_332_){
_start:
{
if (lean_obj_tag(v_x_328_) == 0)
{
lean_dec(v_x_332_);
lean_dec(v_x_330_);
lean_dec(v_x_329_);
return v_x_331_;
}
else
{
lean_object* v_head_333_; lean_object* v_tail_334_; lean_object* v___f_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v_head_333_ = lean_ctor_get(v_x_328_, 0);
lean_inc_n(v_head_333_, 2);
v_tail_334_ = lean_ctor_get(v_x_328_, 1);
lean_inc(v_tail_334_);
lean_dec_ref_known(v_x_328_, 2);
lean_inc(v_x_332_);
v___f_335_ = lean_alloc_closure((void*)(l_List_foldlRecOn___redArg___lam__0), 5, 1);
lean_closure_set(v___f_335_, 0, v_x_332_);
lean_inc(v_x_329_);
lean_inc(v_x_330_);
v___x_336_ = lean_apply_2(v_x_329_, v_x_330_, v_head_333_);
v___x_337_ = lean_apply_4(v_x_332_, v_x_330_, v_x_331_, v_head_333_, lean_box(0));
v_x_328_ = v_tail_334_;
v_x_330_ = v___x_336_;
v_x_331_ = v___x_337_;
v_x_332_ = v___f_335_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_foldlRecOn(lean_object* v_00_u03b2_339_, lean_object* v_00_u03b1_340_, lean_object* v_motive_341_, lean_object* v_x_342_, lean_object* v_x_343_, lean_object* v_x_344_, lean_object* v_x_345_, lean_object* v_x_346_){
_start:
{
lean_object* v___x_347_; 
v___x_347_ = l_List_foldlRecOn___redArg(v_x_342_, v_x_343_, v_x_344_, v_x_345_, v_x_346_);
return v___x_347_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_partition_loop_match__1_splitter___redArg(lean_object* v_x_348_, lean_object* v_x_349_, lean_object* v_h__1_350_, lean_object* v_h__2_351_){
_start:
{
if (lean_obj_tag(v_x_348_) == 0)
{
lean_object* v_fst_352_; lean_object* v_snd_353_; lean_object* v___x_354_; 
lean_dec(v_h__2_351_);
v_fst_352_ = lean_ctor_get(v_x_349_, 0);
lean_inc(v_fst_352_);
v_snd_353_ = lean_ctor_get(v_x_349_, 1);
lean_inc(v_snd_353_);
lean_dec_ref(v_x_349_);
v___x_354_ = lean_apply_2(v_h__1_350_, v_fst_352_, v_snd_353_);
return v___x_354_;
}
else
{
lean_object* v_head_355_; lean_object* v_tail_356_; lean_object* v_fst_357_; lean_object* v_snd_358_; lean_object* v___x_359_; 
lean_dec(v_h__1_350_);
v_head_355_ = lean_ctor_get(v_x_348_, 0);
lean_inc(v_head_355_);
v_tail_356_ = lean_ctor_get(v_x_348_, 1);
lean_inc(v_tail_356_);
lean_dec_ref_known(v_x_348_, 2);
v_fst_357_ = lean_ctor_get(v_x_349_, 0);
lean_inc(v_fst_357_);
v_snd_358_ = lean_ctor_get(v_x_349_, 1);
lean_inc(v_snd_358_);
lean_dec_ref(v_x_349_);
v___x_359_ = lean_apply_4(v_h__2_351_, v_head_355_, v_tail_356_, v_fst_357_, v_snd_358_);
return v___x_359_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_partition_loop_match__1_splitter(lean_object* v_00_u03b1_360_, lean_object* v_motive_361_, lean_object* v_x_362_, lean_object* v_x_363_, lean_object* v_h__1_364_, lean_object* v_h__2_365_){
_start:
{
if (lean_obj_tag(v_x_362_) == 0)
{
lean_object* v_fst_366_; lean_object* v_snd_367_; lean_object* v___x_368_; 
lean_dec(v_h__2_365_);
v_fst_366_ = lean_ctor_get(v_x_363_, 0);
lean_inc(v_fst_366_);
v_snd_367_ = lean_ctor_get(v_x_363_, 1);
lean_inc(v_snd_367_);
lean_dec_ref(v_x_363_);
v___x_368_ = lean_apply_2(v_h__1_364_, v_fst_366_, v_snd_367_);
return v___x_368_;
}
else
{
lean_object* v_head_369_; lean_object* v_tail_370_; lean_object* v_fst_371_; lean_object* v_snd_372_; lean_object* v___x_373_; 
lean_dec(v_h__1_364_);
v_head_369_ = lean_ctor_get(v_x_362_, 0);
lean_inc(v_head_369_);
v_tail_370_ = lean_ctor_get(v_x_362_, 1);
lean_inc(v_tail_370_);
lean_dec_ref_known(v_x_362_, 2);
v_fst_371_ = lean_ctor_get(v_x_363_, 0);
lean_inc(v_fst_371_);
v_snd_372_ = lean_ctor_get(v_x_363_, 1);
lean_inc(v_snd_372_);
lean_dec_ref(v_x_363_);
v___x_373_ = lean_apply_4(v_h__2_365_, v_head_369_, v_tail_370_, v_fst_371_, v_snd_372_);
return v___x_373_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_dropLast_match__1_splitter___redArg(lean_object* v_x_374_, lean_object* v_h__1_375_, lean_object* v_h__2_376_, lean_object* v_h__3_377_){
_start:
{
if (lean_obj_tag(v_x_374_) == 0)
{
lean_object* v___x_378_; lean_object* v___x_379_; 
lean_dec(v_h__3_377_);
lean_dec(v_h__2_376_);
v___x_378_ = lean_box(0);
v___x_379_ = lean_apply_1(v_h__1_375_, v___x_378_);
return v___x_379_;
}
else
{
lean_object* v_tail_380_; 
lean_dec(v_h__1_375_);
v_tail_380_ = lean_ctor_get(v_x_374_, 1);
if (lean_obj_tag(v_tail_380_) == 0)
{
lean_object* v_head_381_; lean_object* v___x_382_; 
lean_dec(v_h__3_377_);
v_head_381_ = lean_ctor_get(v_x_374_, 0);
lean_inc(v_head_381_);
lean_dec_ref_known(v_x_374_, 2);
v___x_382_ = lean_apply_1(v_h__2_376_, v_head_381_);
return v___x_382_;
}
else
{
lean_object* v_head_383_; lean_object* v___x_384_; 
lean_inc_ref(v_tail_380_);
lean_dec(v_h__2_376_);
v_head_383_ = lean_ctor_get(v_x_374_, 0);
lean_inc(v_head_383_);
lean_dec_ref_known(v_x_374_, 2);
v___x_384_ = lean_apply_3(v_h__3_377_, v_head_383_, v_tail_380_, lean_box(0));
return v___x_384_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_dropLast_match__1_splitter(lean_object* v_00_u03b1_385_, lean_object* v_motive_386_, lean_object* v_x_387_, lean_object* v_h__1_388_, lean_object* v_h__2_389_, lean_object* v_h__3_390_){
_start:
{
if (lean_obj_tag(v_x_387_) == 0)
{
lean_object* v___x_391_; lean_object* v___x_392_; 
lean_dec(v_h__3_390_);
lean_dec(v_h__2_389_);
v___x_391_ = lean_box(0);
v___x_392_ = lean_apply_1(v_h__1_388_, v___x_391_);
return v___x_392_;
}
else
{
lean_object* v_tail_393_; 
lean_dec(v_h__1_388_);
v_tail_393_ = lean_ctor_get(v_x_387_, 1);
if (lean_obj_tag(v_tail_393_) == 0)
{
lean_object* v_head_394_; lean_object* v___x_395_; 
lean_dec(v_h__3_390_);
v_head_394_ = lean_ctor_get(v_x_387_, 0);
lean_inc(v_head_394_);
lean_dec_ref_known(v_x_387_, 2);
v___x_395_ = lean_apply_1(v_h__2_389_, v_head_394_);
return v___x_395_;
}
else
{
lean_object* v_head_396_; lean_object* v___x_397_; 
lean_inc_ref(v_tail_393_);
lean_dec(v_h__2_389_);
v_head_396_ = lean_ctor_get(v_x_387_, 0);
lean_inc(v_head_396_);
lean_dec_ref_known(v_x_387_, 2);
v___x_397_ = lean_apply_3(v_h__3_390_, v_head_396_, v_tail_393_, lean_box(0));
return v___x_397_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_splitAt_go_match__1_splitter___redArg(lean_object* v_x_398_, lean_object* v_x_399_, lean_object* v_x_400_, lean_object* v_h__1_401_, lean_object* v_h__2_402_, lean_object* v_h__3_403_){
_start:
{
if (lean_obj_tag(v_x_398_) == 0)
{
lean_object* v___x_404_; 
lean_dec(v_h__3_403_);
lean_dec(v_h__2_402_);
v___x_404_ = lean_apply_2(v_h__1_401_, v_x_399_, v_x_400_);
return v___x_404_;
}
else
{
lean_object* v_head_405_; lean_object* v_tail_406_; lean_object* v_zero_407_; uint8_t v_isZero_408_; 
lean_dec(v_h__1_401_);
v_head_405_ = lean_ctor_get(v_x_398_, 0);
v_tail_406_ = lean_ctor_get(v_x_398_, 1);
v_zero_407_ = lean_unsigned_to_nat(0u);
v_isZero_408_ = lean_nat_dec_eq(v_x_399_, v_zero_407_);
if (v_isZero_408_ == 1)
{
lean_object* v___x_409_; 
lean_dec(v_h__2_402_);
v___x_409_ = lean_apply_5(v_h__3_403_, v_x_398_, v_x_399_, v_x_400_, lean_box(0), lean_box(0));
return v___x_409_;
}
else
{
lean_object* v_one_410_; lean_object* v_n_411_; lean_object* v___x_412_; 
lean_inc(v_tail_406_);
lean_inc(v_head_405_);
lean_dec_ref_known(v_x_398_, 2);
lean_dec(v_h__3_403_);
v_one_410_ = lean_unsigned_to_nat(1u);
v_n_411_ = lean_nat_sub(v_x_399_, v_one_410_);
lean_dec(v_x_399_);
v___x_412_ = lean_apply_4(v_h__2_402_, v_head_405_, v_tail_406_, v_n_411_, v_x_400_);
return v___x_412_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Lemmas_0__List_splitAt_go_match__1_splitter(lean_object* v_00_u03b1_413_, lean_object* v_motive_414_, lean_object* v_x_415_, lean_object* v_x_416_, lean_object* v_x_417_, lean_object* v_h__1_418_, lean_object* v_h__2_419_, lean_object* v_h__3_420_){
_start:
{
if (lean_obj_tag(v_x_415_) == 0)
{
lean_object* v___x_421_; 
lean_dec(v_h__3_420_);
lean_dec(v_h__2_419_);
v___x_421_ = lean_apply_2(v_h__1_418_, v_x_416_, v_x_417_);
return v___x_421_;
}
else
{
lean_object* v_head_422_; lean_object* v_tail_423_; lean_object* v_zero_424_; uint8_t v_isZero_425_; 
lean_dec(v_h__1_418_);
v_head_422_ = lean_ctor_get(v_x_415_, 0);
v_tail_423_ = lean_ctor_get(v_x_415_, 1);
v_zero_424_ = lean_unsigned_to_nat(0u);
v_isZero_425_ = lean_nat_dec_eq(v_x_416_, v_zero_424_);
if (v_isZero_425_ == 1)
{
lean_object* v___x_426_; 
lean_dec(v_h__2_419_);
v___x_426_ = lean_apply_5(v_h__3_420_, v_x_415_, v_x_416_, v_x_417_, lean_box(0), lean_box(0));
return v___x_426_;
}
else
{
lean_object* v_one_427_; lean_object* v_n_428_; lean_object* v___x_429_; 
lean_inc(v_tail_423_);
lean_inc(v_head_422_);
lean_dec_ref_known(v_x_415_, 2);
lean_dec(v_h__3_420_);
v_one_427_ = lean_unsigned_to_nat(1u);
v_n_428_ = lean_nat_sub(v_x_416_, v_one_427_);
lean_dec(v_x_416_);
v___x_429_ = lean_apply_4(v_h__2_419_, v_head_422_, v_tail_423_, v_n_428_, v_x_417_);
return v___x_429_;
}
}
}
}
lean_object* runtime_initialize_Init_Data_List_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* runtime_initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Annotated(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BEq(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Instances(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_List_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Annotated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_List_BasicAux(uint8_t builtin);
lean_object* initialize_Init_Data_List_BasicAux(uint8_t builtin);
lean_object* initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* initialize_Init_Grind_Annotated(uint8_t builtin);
lean_object* initialize_Init_Data_BEq(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Instances(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Lemmas(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_List_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Annotated(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Instances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Lemmas(builtin);
}
#ifdef __cplusplus
}
#endif
