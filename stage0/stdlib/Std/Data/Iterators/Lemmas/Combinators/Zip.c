// Lean compiler output
// Module: Std.Data.Iterators.Lemmas.Combinators.Zip
// Imports: public import Std.Data.Iterators.Combinators.Zip public import Std.Data.Iterators.Lemmas.Combinators.Monadic.Zip public import Init.Data.Iterators.Lemmas.Combinators.Take import Init.Data.Iterators.Lemmas.Basic import Init.Data.Iterators.Lemmas.Consumers.Access import Init.Data.Iterators.Lemmas.Consumers.Collect import Init.Data.List.ToArray import Init.Data.List.Zip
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
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_, lean_object* v_h__3_4_){
_start:
{
switch(lean_obj_tag(v_x_1_))
{
case 0:
{
lean_object* v_it_5_; lean_object* v_out_6_; lean_object* v___x_7_; 
lean_dec(v_h__3_4_);
lean_dec(v_h__2_3_);
v_it_5_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_it_5_);
v_out_6_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_out_6_);
lean_dec_ref_known(v_x_1_, 2);
v___x_7_ = lean_apply_3(v_h__1_2_, v_it_5_, v_out_6_, lean_box(0));
return v___x_7_;
}
case 1:
{
lean_object* v_it_8_; lean_object* v___x_9_; 
lean_dec(v_h__3_4_);
lean_dec(v_h__1_2_);
v_it_8_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_it_8_);
lean_dec_ref_known(v_x_1_, 1);
v___x_9_ = lean_apply_2(v_h__2_3_, v_it_8_, lean_box(0));
return v___x_9_;
}
default: 
{
lean_object* v___x_10_; 
lean_dec(v_h__2_3_);
lean_dec(v_h__1_2_);
v___x_10_ = lean_apply_1(v_h__3_4_, lean_box(0));
return v___x_10_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter(lean_object* v_00_u03b1_u2081_11_, lean_object* v_00_u03b2_u2081_12_, lean_object* v_m_13_, lean_object* v_inst_14_, lean_object* v_it_u2081_15_, lean_object* v_motive_16_, lean_object* v_x_17_, lean_object* v_h__1_18_, lean_object* v_h__2_19_, lean_object* v_h__3_20_){
_start:
{
switch(lean_obj_tag(v_x_17_))
{
case 0:
{
lean_object* v_it_21_; lean_object* v_out_22_; lean_object* v___x_23_; 
lean_dec(v_h__3_20_);
lean_dec(v_h__2_19_);
v_it_21_ = lean_ctor_get(v_x_17_, 0);
lean_inc(v_it_21_);
v_out_22_ = lean_ctor_get(v_x_17_, 1);
lean_inc(v_out_22_);
lean_dec_ref_known(v_x_17_, 2);
v___x_23_ = lean_apply_3(v_h__1_18_, v_it_21_, v_out_22_, lean_box(0));
return v___x_23_;
}
case 1:
{
lean_object* v_it_24_; lean_object* v___x_25_; 
lean_dec(v_h__3_20_);
lean_dec(v_h__1_18_);
v_it_24_ = lean_ctor_get(v_x_17_, 0);
lean_inc(v_it_24_);
lean_dec_ref_known(v_x_17_, 1);
v___x_25_ = lean_apply_2(v_h__2_19_, v_it_24_, lean_box(0));
return v___x_25_;
}
default: 
{
lean_object* v___x_26_; 
lean_dec(v_h__2_19_);
lean_dec(v_h__1_18_);
v___x_26_ = lean_apply_1(v_h__3_20_, lean_box(0));
return v___x_26_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___boxed(lean_object* v_00_u03b1_u2081_27_, lean_object* v_00_u03b2_u2081_28_, lean_object* v_m_29_, lean_object* v_inst_30_, lean_object* v_it_u2081_31_, lean_object* v_motive_32_, lean_object* v_x_33_, lean_object* v_h__1_34_, lean_object* v_h__2_35_, lean_object* v_h__3_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter(v_00_u03b1_u2081_27_, v_00_u03b2_u2081_28_, v_m_29_, v_inst_30_, v_it_u2081_31_, v_motive_32_, v_x_33_, v_h__1_34_, v_h__2_35_, v_h__3_36_);
lean_dec(v_it_u2081_31_);
lean_dec(v_inst_30_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter___redArg(lean_object* v_x_38_, lean_object* v_h__1_39_, lean_object* v_h__2_40_, lean_object* v_h__3_41_){
_start:
{
switch(lean_obj_tag(v_x_38_))
{
case 0:
{
lean_object* v_it_42_; lean_object* v_out_43_; lean_object* v___x_44_; 
lean_dec(v_h__3_41_);
lean_dec(v_h__2_40_);
v_it_42_ = lean_ctor_get(v_x_38_, 0);
lean_inc(v_it_42_);
v_out_43_ = lean_ctor_get(v_x_38_, 1);
lean_inc(v_out_43_);
lean_dec_ref_known(v_x_38_, 2);
v___x_44_ = lean_apply_3(v_h__1_39_, v_it_42_, v_out_43_, lean_box(0));
return v___x_44_;
}
case 1:
{
lean_object* v_it_45_; lean_object* v___x_46_; 
lean_dec(v_h__3_41_);
lean_dec(v_h__1_39_);
v_it_45_ = lean_ctor_get(v_x_38_, 0);
lean_inc(v_it_45_);
lean_dec_ref_known(v_x_38_, 1);
v___x_46_ = lean_apply_2(v_h__2_40_, v_it_45_, lean_box(0));
return v___x_46_;
}
default: 
{
lean_object* v___x_47_; 
lean_dec(v_h__2_40_);
lean_dec(v_h__1_39_);
v___x_47_ = lean_apply_1(v_h__3_41_, lean_box(0));
return v___x_47_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter(lean_object* v_00_u03b1_u2081_48_, lean_object* v_00_u03b2_u2081_49_, lean_object* v_inst_50_, lean_object* v_it_u2081_51_, lean_object* v_motive_52_, lean_object* v_x_53_, lean_object* v_h__1_54_, lean_object* v_h__2_55_, lean_object* v_h__3_56_){
_start:
{
switch(lean_obj_tag(v_x_53_))
{
case 0:
{
lean_object* v_it_57_; lean_object* v_out_58_; lean_object* v___x_59_; 
lean_dec(v_h__3_56_);
lean_dec(v_h__2_55_);
v_it_57_ = lean_ctor_get(v_x_53_, 0);
lean_inc(v_it_57_);
v_out_58_ = lean_ctor_get(v_x_53_, 1);
lean_inc(v_out_58_);
lean_dec_ref_known(v_x_53_, 2);
v___x_59_ = lean_apply_3(v_h__1_54_, v_it_57_, v_out_58_, lean_box(0));
return v___x_59_;
}
case 1:
{
lean_object* v_it_60_; lean_object* v___x_61_; 
lean_dec(v_h__3_56_);
lean_dec(v_h__1_54_);
v_it_60_ = lean_ctor_get(v_x_53_, 0);
lean_inc(v_it_60_);
lean_dec_ref_known(v_x_53_, 1);
v___x_61_ = lean_apply_2(v_h__2_55_, v_it_60_, lean_box(0));
return v___x_61_;
}
default: 
{
lean_object* v___x_62_; 
lean_dec(v_h__2_55_);
lean_dec(v_h__1_54_);
v___x_62_ = lean_apply_1(v_h__3_56_, lean_box(0));
return v___x_62_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter___boxed(lean_object* v_00_u03b1_u2081_63_, lean_object* v_00_u03b2_u2081_64_, lean_object* v_inst_65_, lean_object* v_it_u2081_66_, lean_object* v_motive_67_, lean_object* v_x_68_, lean_object* v_h__1_69_, lean_object* v_h__2_70_, lean_object* v_h__3_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__1_splitter(v_00_u03b1_u2081_63_, v_00_u03b2_u2081_64_, v_inst_65_, v_it_u2081_66_, v_motive_67_, v_x_68_, v_h__1_69_, v_h__2_70_, v_h__3_71_);
lean_dec(v_it_u2081_66_);
lean_dec(v_inst_65_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter___redArg(lean_object* v_x_73_, lean_object* v_h__1_74_, lean_object* v_h__2_75_, lean_object* v_h__3_76_){
_start:
{
switch(lean_obj_tag(v_x_73_))
{
case 0:
{
lean_object* v_it_77_; lean_object* v_out_78_; lean_object* v___x_79_; 
lean_dec(v_h__3_76_);
lean_dec(v_h__2_75_);
v_it_77_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_it_77_);
v_out_78_ = lean_ctor_get(v_x_73_, 1);
lean_inc(v_out_78_);
lean_dec_ref_known(v_x_73_, 2);
v___x_79_ = lean_apply_3(v_h__1_74_, v_it_77_, v_out_78_, lean_box(0));
return v___x_79_;
}
case 1:
{
lean_object* v_it_80_; lean_object* v___x_81_; 
lean_dec(v_h__3_76_);
lean_dec(v_h__1_74_);
v_it_80_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_it_80_);
lean_dec_ref_known(v_x_73_, 1);
v___x_81_ = lean_apply_2(v_h__2_75_, v_it_80_, lean_box(0));
return v___x_81_;
}
default: 
{
lean_object* v___x_82_; 
lean_dec(v_h__2_75_);
lean_dec(v_h__1_74_);
v___x_82_ = lean_apply_1(v_h__3_76_, lean_box(0));
return v___x_82_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter(lean_object* v_00_u03b1_83_, lean_object* v_00_u03b2_84_, lean_object* v_inst_85_, lean_object* v_it_86_, lean_object* v_motive_87_, lean_object* v_x_88_, lean_object* v_h__1_89_, lean_object* v_h__2_90_, lean_object* v_h__3_91_){
_start:
{
switch(lean_obj_tag(v_x_88_))
{
case 0:
{
lean_object* v_it_92_; lean_object* v_out_93_; lean_object* v___x_94_; 
lean_dec(v_h__3_91_);
lean_dec(v_h__2_90_);
v_it_92_ = lean_ctor_get(v_x_88_, 0);
lean_inc(v_it_92_);
v_out_93_ = lean_ctor_get(v_x_88_, 1);
lean_inc(v_out_93_);
lean_dec_ref_known(v_x_88_, 2);
v___x_94_ = lean_apply_3(v_h__1_89_, v_it_92_, v_out_93_, lean_box(0));
return v___x_94_;
}
case 1:
{
lean_object* v_it_95_; lean_object* v___x_96_; 
lean_dec(v_h__3_91_);
lean_dec(v_h__1_89_);
v_it_95_ = lean_ctor_get(v_x_88_, 0);
lean_inc(v_it_95_);
lean_dec_ref_known(v_x_88_, 1);
v___x_96_ = lean_apply_2(v_h__2_90_, v_it_95_, lean_box(0));
return v___x_96_;
}
default: 
{
lean_object* v___x_97_; 
lean_dec(v_h__2_90_);
lean_dec(v_h__1_89_);
v___x_97_ = lean_apply_1(v_h__3_91_, lean_box(0));
return v___x_97_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter___boxed(lean_object* v_00_u03b1_98_, lean_object* v_00_u03b2_99_, lean_object* v_inst_100_, lean_object* v_it_101_, lean_object* v_motive_102_, lean_object* v_x_103_, lean_object* v_h__1_104_, lean_object* v_h__2_105_, lean_object* v_h__3_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__3_splitter(v_00_u03b1_98_, v_00_u03b2_99_, v_inst_100_, v_it_101_, v_motive_102_, v_x_103_, v_h__1_104_, v_h__2_105_, v_h__3_106_);
lean_dec(v_it_101_);
lean_dec(v_inst_100_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___redArg(lean_object* v_n_108_, lean_object* v_recur_109_, lean_object* v_h__1_110_, lean_object* v_h__2_111_){
_start:
{
lean_object* v_zero_112_; uint8_t v_isZero_113_; 
v_zero_112_ = lean_unsigned_to_nat(0u);
v_isZero_113_ = lean_nat_dec_eq(v_n_108_, v_zero_112_);
if (v_isZero_113_ == 1)
{
lean_object* v___x_114_; 
lean_dec(v_h__2_111_);
v___x_114_ = lean_apply_1(v_h__1_110_, v_recur_109_);
return v___x_114_;
}
else
{
lean_object* v_one_115_; lean_object* v_n_116_; lean_object* v___x_117_; 
lean_dec(v_h__1_110_);
v_one_115_ = lean_unsigned_to_nat(1u);
v_n_116_ = lean_nat_sub(v_n_108_, v_one_115_);
v___x_117_ = lean_apply_2(v_h__2_111_, v_n_116_, v_recur_109_);
return v___x_117_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___redArg___boxed(lean_object* v_n_118_, lean_object* v_recur_119_, lean_object* v_h__1_120_, lean_object* v_h__2_121_){
_start:
{
lean_object* v_res_122_; 
v_res_122_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___redArg(v_n_118_, v_recur_119_, v_h__1_120_, v_h__2_121_);
lean_dec(v_n_118_);
return v_res_122_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter(lean_object* v_00_u03b1_123_, lean_object* v_00_u03b2_124_, lean_object* v_inst_125_, lean_object* v_it_126_, lean_object* v_motive_127_, lean_object* v_n_128_, lean_object* v_recur_129_, lean_object* v_h__1_130_, lean_object* v_h__2_131_){
_start:
{
lean_object* v_zero_132_; uint8_t v_isZero_133_; 
v_zero_132_ = lean_unsigned_to_nat(0u);
v_isZero_133_ = lean_nat_dec_eq(v_n_128_, v_zero_132_);
if (v_isZero_133_ == 1)
{
lean_object* v___x_134_; 
lean_dec(v_h__2_131_);
v___x_134_ = lean_apply_1(v_h__1_130_, v_recur_129_);
return v___x_134_;
}
else
{
lean_object* v_one_135_; lean_object* v_n_136_; lean_object* v___x_137_; 
lean_dec(v_h__1_130_);
v_one_135_ = lean_unsigned_to_nat(1u);
v_n_136_ = lean_nat_sub(v_n_128_, v_one_135_);
v___x_137_ = lean_apply_2(v_h__2_131_, v_n_136_, v_recur_129_);
return v___x_137_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter___boxed(lean_object* v_00_u03b1_138_, lean_object* v_00_u03b2_139_, lean_object* v_inst_140_, lean_object* v_it_141_, lean_object* v_motive_142_, lean_object* v_n_143_, lean_object* v_recur_144_, lean_object* v_h__1_145_, lean_object* v_h__2_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f_match__1_splitter(v_00_u03b1_138_, v_00_u03b2_139_, v_inst_140_, v_it_141_, v_motive_142_, v_n_143_, v_recur_144_, v_h__1_145_, v_h__2_146_);
lean_dec(v_n_143_);
lean_dec(v_it_141_);
lean_dec(v_inst_140_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter___redArg(lean_object* v_memo_148_, lean_object* v_h__1_149_, lean_object* v_h__2_150_){
_start:
{
if (lean_obj_tag(v_memo_148_) == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; 
lean_dec(v_h__2_150_);
v___x_151_ = lean_box(0);
v___x_152_ = lean_apply_1(v_h__1_149_, v___x_151_);
return v___x_152_;
}
else
{
lean_object* v_val_153_; lean_object* v___x_154_; 
lean_dec(v_h__1_149_);
v_val_153_ = lean_ctor_get(v_memo_148_, 0);
lean_inc(v_val_153_);
lean_dec_ref_known(v_memo_148_, 1);
v___x_154_ = lean_apply_1(v_h__2_150_, v_val_153_);
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter(lean_object* v_00_u03b1_u2081_155_, lean_object* v_00_u03b2_u2081_156_, lean_object* v_inst_157_, lean_object* v_motive_158_, lean_object* v_memo_159_, lean_object* v_h__1_160_, lean_object* v_h__2_161_){
_start:
{
if (lean_obj_tag(v_memo_159_) == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v_h__2_161_);
v___x_162_ = lean_box(0);
v___x_163_ = lean_apply_1(v_h__1_160_, v___x_162_);
return v___x_163_;
}
else
{
lean_object* v_val_164_; lean_object* v___x_165_; 
lean_dec(v_h__1_160_);
v_val_164_ = lean_ctor_get(v_memo_159_, 0);
lean_inc(v_val_164_);
lean_dec_ref_known(v_memo_159_, 1);
v___x_165_ = lean_apply_1(v_h__2_161_, v_val_164_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter___boxed(lean_object* v_00_u03b1_u2081_166_, lean_object* v_00_u03b2_u2081_167_, lean_object* v_inst_168_, lean_object* v_motive_169_, lean_object* v_memo_170_, lean_object* v_h__1_171_, lean_object* v_h__2_172_){
_start:
{
lean_object* v_res_173_; 
v_res_173_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_step__intermediateZip_match__3_splitter(v_00_u03b1_u2081_166_, v_00_u03b2_u2081_167_, v_inst_168_, v_motive_169_, v_memo_170_, v_h__1_171_, v_h__2_172_);
lean_dec(v_inst_168_);
return v_res_173_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___redArg(lean_object* v_n_174_, lean_object* v_h__1_175_, lean_object* v_h__2_176_){
_start:
{
lean_object* v_zero_177_; uint8_t v_isZero_178_; 
v_zero_177_ = lean_unsigned_to_nat(0u);
v_isZero_178_ = lean_nat_dec_eq(v_n_174_, v_zero_177_);
if (v_isZero_178_ == 1)
{
lean_object* v___x_179_; lean_object* v___x_180_; 
lean_dec(v_h__2_176_);
v___x_179_ = lean_box(0);
v___x_180_ = lean_apply_1(v_h__1_175_, v___x_179_);
return v___x_180_;
}
else
{
lean_object* v_one_181_; lean_object* v_n_182_; lean_object* v___x_183_; 
lean_dec(v_h__1_175_);
v_one_181_ = lean_unsigned_to_nat(1u);
v_n_182_ = lean_nat_sub(v_n_174_, v_one_181_);
v___x_183_ = lean_apply_1(v_h__2_176_, v_n_182_);
return v___x_183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___redArg___boxed(lean_object* v_n_184_, lean_object* v_h__1_185_, lean_object* v_h__2_186_){
_start:
{
lean_object* v_res_187_; 
v_res_187_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___redArg(v_n_184_, v_h__1_185_, v_h__2_186_);
lean_dec(v_n_184_);
return v_res_187_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter(lean_object* v_motive_188_, lean_object* v_n_189_, lean_object* v_h__1_190_, lean_object* v_h__2_191_){
_start:
{
lean_object* v_zero_192_; uint8_t v_isZero_193_; 
v_zero_192_ = lean_unsigned_to_nat(0u);
v_isZero_193_ = lean_nat_dec_eq(v_n_189_, v_zero_192_);
if (v_isZero_193_ == 1)
{
lean_object* v___x_194_; lean_object* v___x_195_; 
lean_dec(v_h__2_191_);
v___x_194_ = lean_box(0);
v___x_195_ = lean_apply_1(v_h__1_190_, v___x_194_);
return v___x_195_;
}
else
{
lean_object* v_one_196_; lean_object* v_n_197_; lean_object* v___x_198_; 
lean_dec(v_h__1_190_);
v_one_196_ = lean_unsigned_to_nat(1u);
v_n_197_ = lean_nat_sub(v_n_189_, v_one_196_);
v___x_198_ = lean_apply_1(v_h__2_191_, v_n_197_);
return v___x_198_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter___boxed(lean_object* v_motive_199_, lean_object* v_n_200_, lean_object* v_h__1_201_, lean_object* v_h__2_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__intermediateZip_match__1_splitter(v_motive_199_, v_n_200_, v_h__1_201_, v_h__2_202_);
lean_dec(v_n_200_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___redArg(lean_object* v_n_204_, lean_object* v_h__1_205_, lean_object* v_h__2_206_){
_start:
{
lean_object* v_zero_207_; uint8_t v_isZero_208_; 
v_zero_207_ = lean_unsigned_to_nat(0u);
v_isZero_208_ = lean_nat_dec_eq(v_n_204_, v_zero_207_);
if (v_isZero_208_ == 1)
{
lean_object* v___x_209_; lean_object* v___x_210_; 
lean_dec(v_h__2_206_);
v___x_209_ = lean_box(0);
v___x_210_ = lean_apply_1(v_h__1_205_, v___x_209_);
return v___x_210_;
}
else
{
lean_object* v_one_211_; lean_object* v_n_212_; lean_object* v___x_213_; 
lean_dec(v_h__1_205_);
v_one_211_ = lean_unsigned_to_nat(1u);
v_n_212_ = lean_nat_sub(v_n_204_, v_one_211_);
v___x_213_ = lean_apply_1(v_h__2_206_, v_n_212_);
return v___x_213_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___redArg___boxed(lean_object* v_n_214_, lean_object* v_h__1_215_, lean_object* v_h__2_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___redArg(v_n_214_, v_h__1_215_, v_h__2_216_);
lean_dec(v_n_214_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter(lean_object* v_motive_218_, lean_object* v_n_219_, lean_object* v_h__1_220_, lean_object* v_h__2_221_){
_start:
{
lean_object* v_zero_222_; uint8_t v_isZero_223_; 
v_zero_222_ = lean_unsigned_to_nat(0u);
v_isZero_223_ = lean_nat_dec_eq(v_n_219_, v_zero_222_);
if (v_isZero_223_ == 1)
{
lean_object* v___x_224_; lean_object* v___x_225_; 
lean_dec(v_h__2_221_);
v___x_224_ = lean_box(0);
v___x_225_ = lean_apply_1(v_h__1_220_, v___x_224_);
return v___x_225_;
}
else
{
lean_object* v_one_226_; lean_object* v_n_227_; lean_object* v___x_228_; 
lean_dec(v_h__1_220_);
v_one_226_ = lean_unsigned_to_nat(1u);
v_n_227_ = lean_nat_sub(v_n_219_, v_one_226_);
v___x_228_ = lean_apply_1(v_h__2_221_, v_n_227_);
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter___boxed(lean_object* v_motive_229_, lean_object* v_n_230_, lean_object* v_h__1_231_, lean_object* v_h__2_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Zip_0__Std_Iter_atIdxSlow_x3f__eq__match_match__1_splitter(v_motive_229_, v_n_230_, v_h__1_231_, v_h__2_232_);
lean_dec(v_n_230_);
return v_res_233_;
}
}
lean_object* runtime_initialize_Std_Data_Iterators_Combinators_Zip(uint8_t builtin);
lean_object* runtime_initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Take(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Access(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_ToArray(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Zip(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_Iterators_Lemmas_Combinators_Zip(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_Iterators_Combinators_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Take(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_ToArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_Iterators_Lemmas_Combinators_Zip(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_Iterators_Combinators_Zip(uint8_t builtin);
lean_object* initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_Take(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Access(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_List_ToArray(uint8_t builtin);
lean_object* initialize_Init_Data_List_Zip(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_Iterators_Lemmas_Combinators_Zip(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_Iterators_Combinators_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Combinators_Take(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Access(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_ToArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Iterators_Lemmas_Combinators_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_Iterators_Lemmas_Combinators_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_Iterators_Lemmas_Combinators_Zip(builtin);
}
#ifdef __cplusplus
}
#endif
