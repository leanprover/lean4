// Lean compiler output
// Module: Init.Data.Iterators.Lemmas.Combinators.FlatMap
// Imports: import Init.Data.Iterators.Lemmas.Combinators.FilterMap public import Init.Data.Iterators.Combinators.FlatMap import all Init.Data.Iterators.Combinators.FlatMap public import Init.Data.Iterators.Combinators.FilterMap public import Init.Data.Iterators.Consumers.Collect import Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap import Init.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap import Init.Data.List.Monadic import Init.Data.Option.Lemmas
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_, lean_object* v_h__3_4_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter(lean_object* v_00_u03b1_11_, lean_object* v_00_u03b2_12_, lean_object* v_inst_13_, lean_object* v_it_14_, lean_object* v_motive_15_, lean_object* v_x_16_, lean_object* v_h__1_17_, lean_object* v_h__2_18_, lean_object* v_h__3_19_){
_start:
{
switch(lean_obj_tag(v_x_16_))
{
case 0:
{
lean_object* v_it_20_; lean_object* v_out_21_; lean_object* v___x_22_; 
lean_dec(v_h__3_19_);
lean_dec(v_h__2_18_);
v_it_20_ = lean_ctor_get(v_x_16_, 0);
lean_inc(v_it_20_);
v_out_21_ = lean_ctor_get(v_x_16_, 1);
lean_inc(v_out_21_);
lean_dec_ref_known(v_x_16_, 2);
v___x_22_ = lean_apply_3(v_h__1_17_, v_it_20_, v_out_21_, lean_box(0));
return v___x_22_;
}
case 1:
{
lean_object* v_it_23_; lean_object* v___x_24_; 
lean_dec(v_h__3_19_);
lean_dec(v_h__1_17_);
v_it_23_ = lean_ctor_get(v_x_16_, 0);
lean_inc(v_it_23_);
lean_dec_ref_known(v_x_16_, 1);
v___x_24_ = lean_apply_2(v_h__2_18_, v_it_23_, lean_box(0));
return v___x_24_;
}
default: 
{
lean_object* v___x_25_; 
lean_dec(v_h__2_18_);
lean_dec(v_h__1_17_);
v___x_25_ = lean_apply_1(v_h__3_19_, lean_box(0));
return v___x_25_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter___boxed(lean_object* v_00_u03b1_26_, lean_object* v_00_u03b2_27_, lean_object* v_inst_28_, lean_object* v_it_29_, lean_object* v_motive_30_, lean_object* v_x_31_, lean_object* v_h__1_32_, lean_object* v_h__2_33_, lean_object* v_h__3_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__filterMapWithPostcondition_match__3_splitter(v_00_u03b1_26_, v_00_u03b2_27_, v_inst_28_, v_it_29_, v_motive_30_, v_x_31_, v_h__1_32_, v_h__2_33_, v_h__3_34_);
lean_dec(v_it_29_);
lean_dec(v_inst_28_);
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___redArg(lean_object* v_x_36_, lean_object* v_h__1_37_, lean_object* v_h__2_38_, lean_object* v_h__3_39_){
_start:
{
switch(lean_obj_tag(v_x_36_))
{
case 0:
{
lean_object* v_it_40_; lean_object* v_out_41_; lean_object* v___x_42_; 
lean_dec(v_h__3_39_);
lean_dec(v_h__2_38_);
v_it_40_ = lean_ctor_get(v_x_36_, 0);
lean_inc(v_it_40_);
v_out_41_ = lean_ctor_get(v_x_36_, 1);
lean_inc(v_out_41_);
lean_dec_ref_known(v_x_36_, 2);
v___x_42_ = lean_apply_3(v_h__1_37_, v_it_40_, v_out_41_, lean_box(0));
return v___x_42_;
}
case 1:
{
lean_object* v_it_43_; lean_object* v___x_44_; 
lean_dec(v_h__3_39_);
lean_dec(v_h__1_37_);
v_it_43_ = lean_ctor_get(v_x_36_, 0);
lean_inc(v_it_43_);
lean_dec_ref_known(v_x_36_, 1);
v___x_44_ = lean_apply_2(v_h__2_38_, v_it_43_, lean_box(0));
return v___x_44_;
}
default: 
{
lean_object* v___x_45_; 
lean_dec(v_h__2_38_);
lean_dec(v_h__1_37_);
v___x_45_ = lean_apply_1(v_h__3_39_, lean_box(0));
return v___x_45_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter(lean_object* v_00_u03b1_46_, lean_object* v_00_u03b2_47_, lean_object* v_m_48_, lean_object* v_inst_49_, lean_object* v_it_u2081_50_, lean_object* v_motive_51_, lean_object* v_x_52_, lean_object* v_h__1_53_, lean_object* v_h__2_54_, lean_object* v_h__3_55_){
_start:
{
switch(lean_obj_tag(v_x_52_))
{
case 0:
{
lean_object* v_it_56_; lean_object* v_out_57_; lean_object* v___x_58_; 
lean_dec(v_h__3_55_);
lean_dec(v_h__2_54_);
v_it_56_ = lean_ctor_get(v_x_52_, 0);
lean_inc(v_it_56_);
v_out_57_ = lean_ctor_get(v_x_52_, 1);
lean_inc(v_out_57_);
lean_dec_ref_known(v_x_52_, 2);
v___x_58_ = lean_apply_3(v_h__1_53_, v_it_56_, v_out_57_, lean_box(0));
return v___x_58_;
}
case 1:
{
lean_object* v_it_59_; lean_object* v___x_60_; 
lean_dec(v_h__3_55_);
lean_dec(v_h__1_53_);
v_it_59_ = lean_ctor_get(v_x_52_, 0);
lean_inc(v_it_59_);
lean_dec_ref_known(v_x_52_, 1);
v___x_60_ = lean_apply_2(v_h__2_54_, v_it_59_, lean_box(0));
return v___x_60_;
}
default: 
{
lean_object* v___x_61_; 
lean_dec(v_h__2_54_);
lean_dec(v_h__1_53_);
v___x_61_ = lean_apply_1(v_h__3_55_, lean_box(0));
return v___x_61_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___boxed(lean_object* v_00_u03b1_62_, lean_object* v_00_u03b2_63_, lean_object* v_m_64_, lean_object* v_inst_65_, lean_object* v_it_u2081_66_, lean_object* v_motive_67_, lean_object* v_x_68_, lean_object* v_h__1_69_, lean_object* v_h__2_70_, lean_object* v_h__3_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter(v_00_u03b1_62_, v_00_u03b2_63_, v_m_64_, v_inst_65_, v_it_u2081_66_, v_motive_67_, v_x_68_, v_h__1_69_, v_h__2_70_, v_h__3_71_);
lean_dec(v_it_u2081_66_);
lean_dec(v_inst_65_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter___redArg(lean_object* v_x_73_, lean_object* v_h__1_74_, lean_object* v_h__2_75_, lean_object* v_h__3_76_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter(lean_object* v_00_u03b1_83_, lean_object* v_00_u03b2_84_, lean_object* v_inst_85_, lean_object* v_it_u2081_86_, lean_object* v_motive_87_, lean_object* v_x_88_, lean_object* v_h__1_89_, lean_object* v_h__2_90_, lean_object* v_h__3_91_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter___boxed(lean_object* v_00_u03b1_98_, lean_object* v_00_u03b2_99_, lean_object* v_inst_100_, lean_object* v_it_u2081_101_, lean_object* v_motive_102_, lean_object* v_x_103_, lean_object* v_h__1_104_, lean_object* v_h__2_105_, lean_object* v_h__3_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__1_splitter(v_00_u03b1_98_, v_00_u03b2_99_, v_inst_100_, v_it_u2081_101_, v_motive_102_, v_x_103_, v_h__1_104_, v_h__2_105_, v_h__3_106_);
lean_dec(v_it_u2081_101_);
lean_dec(v_inst_100_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter___redArg(lean_object* v_x_108_, lean_object* v_h__1_109_, lean_object* v_h__2_110_, lean_object* v_h__3_111_){
_start:
{
switch(lean_obj_tag(v_x_108_))
{
case 0:
{
lean_object* v_it_112_; lean_object* v_out_113_; lean_object* v___x_114_; 
lean_dec(v_h__3_111_);
lean_dec(v_h__2_110_);
v_it_112_ = lean_ctor_get(v_x_108_, 0);
lean_inc(v_it_112_);
v_out_113_ = lean_ctor_get(v_x_108_, 1);
lean_inc(v_out_113_);
lean_dec_ref_known(v_x_108_, 2);
v___x_114_ = lean_apply_3(v_h__1_109_, v_it_112_, v_out_113_, lean_box(0));
return v___x_114_;
}
case 1:
{
lean_object* v_it_115_; lean_object* v___x_116_; 
lean_dec(v_h__3_111_);
lean_dec(v_h__1_109_);
v_it_115_ = lean_ctor_get(v_x_108_, 0);
lean_inc(v_it_115_);
lean_dec_ref_known(v_x_108_, 1);
v___x_116_ = lean_apply_2(v_h__2_110_, v_it_115_, lean_box(0));
return v___x_116_;
}
default: 
{
lean_object* v___x_117_; 
lean_dec(v_h__2_110_);
lean_dec(v_h__1_109_);
v___x_117_ = lean_apply_1(v_h__3_111_, lean_box(0));
return v___x_117_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter(lean_object* v_00_u03b1_u2082_118_, lean_object* v_00_u03b3_119_, lean_object* v_m_120_, lean_object* v_inst_121_, lean_object* v_it_u2082_122_, lean_object* v_motive_123_, lean_object* v_x_124_, lean_object* v_h__1_125_, lean_object* v_h__2_126_, lean_object* v_h__3_127_){
_start:
{
switch(lean_obj_tag(v_x_124_))
{
case 0:
{
lean_object* v_it_128_; lean_object* v_out_129_; lean_object* v___x_130_; 
lean_dec(v_h__3_127_);
lean_dec(v_h__2_126_);
v_it_128_ = lean_ctor_get(v_x_124_, 0);
lean_inc(v_it_128_);
v_out_129_ = lean_ctor_get(v_x_124_, 1);
lean_inc(v_out_129_);
lean_dec_ref_known(v_x_124_, 2);
v___x_130_ = lean_apply_3(v_h__1_125_, v_it_128_, v_out_129_, lean_box(0));
return v___x_130_;
}
case 1:
{
lean_object* v_it_131_; lean_object* v___x_132_; 
lean_dec(v_h__3_127_);
lean_dec(v_h__1_125_);
v_it_131_ = lean_ctor_get(v_x_124_, 0);
lean_inc(v_it_131_);
lean_dec_ref_known(v_x_124_, 1);
v___x_132_ = lean_apply_2(v_h__2_126_, v_it_131_, lean_box(0));
return v___x_132_;
}
default: 
{
lean_object* v___x_133_; 
lean_dec(v_h__2_126_);
lean_dec(v_h__1_125_);
v___x_133_ = lean_apply_1(v_h__3_127_, lean_box(0));
return v___x_133_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter___boxed(lean_object* v_00_u03b1_u2082_134_, lean_object* v_00_u03b3_135_, lean_object* v_m_136_, lean_object* v_inst_137_, lean_object* v_it_u2082_138_, lean_object* v_motive_139_, lean_object* v_x_140_, lean_object* v_h__1_141_, lean_object* v_h__2_142_, lean_object* v_h__3_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_Iter_step__flatMapAfterM_match__3_splitter(v_00_u03b1_u2082_134_, v_00_u03b3_135_, v_m_136_, v_inst_137_, v_it_u2082_138_, v_motive_139_, v_x_140_, v_h__1_141_, v_h__2_142_, v_h__3_143_);
lean_dec(v_it_u2082_138_);
lean_dec(v_inst_137_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__3_splitter___redArg(lean_object* v_it_u2082_145_, lean_object* v_h__1_146_, lean_object* v_h__2_147_){
_start:
{
if (lean_obj_tag(v_it_u2082_145_) == 0)
{
lean_object* v___x_148_; lean_object* v___x_149_; 
lean_dec(v_h__2_147_);
v___x_148_ = lean_box(0);
v___x_149_ = lean_apply_1(v_h__1_146_, v___x_148_);
return v___x_149_;
}
else
{
lean_object* v_val_150_; lean_object* v___x_151_; 
lean_dec(v_h__1_146_);
v_val_150_ = lean_ctor_get(v_it_u2082_145_, 0);
lean_inc(v_val_150_);
lean_dec_ref_known(v_it_u2082_145_, 1);
v___x_151_ = lean_apply_1(v_h__2_147_, v_val_150_);
return v___x_151_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_FlatMap_0__Std_IterM_step__flatMapAfterM_match__3_splitter(lean_object* v_00_u03b1_u2082_152_, lean_object* v_00_u03b3_153_, lean_object* v_m_154_, lean_object* v_motive_155_, lean_object* v_it_u2082_156_, lean_object* v_h__1_157_, lean_object* v_h__2_158_){
_start:
{
if (lean_obj_tag(v_it_u2082_156_) == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; 
lean_dec(v_h__2_158_);
v___x_159_ = lean_box(0);
v___x_160_ = lean_apply_1(v_h__1_157_, v___x_159_);
return v___x_160_;
}
else
{
lean_object* v_val_161_; lean_object* v___x_162_; 
lean_dec(v_h__1_157_);
v_val_161_ = lean_ctor_get(v_it_u2082_156_, 0);
lean_inc(v_val_161_);
lean_dec_ref_known(v_it_u2082_156_, 1);
v___x_162_ = lean_apply_1(v_h__2_158_, v_val_161_);
return v___x_162_;
}
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_FlatMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_FlatMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FlatMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Lemmas_Combinators_FlatMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_FlatMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_FlatMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(uint8_t builtin);
lean_object* initialize_Init_Data_List_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_FlatMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Lemmas_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Lemmas_Combinators_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Lemmas_Combinators_FlatMap(builtin);
}
#ifdef __cplusplus
}
#endif
