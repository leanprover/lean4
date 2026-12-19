// Lean compiler output
// Module: Init.Data.Iterators.Lemmas.Combinators.Monadic.FlatMap
// Imports: import Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap public import Init.Data.Iterators.Combinators.Monadic.FlatMap import all Init.Data.Iterators.Combinators.Monadic.FlatMap public import Init.Data.Iterators.Consumers.Monadic.Collect import Init.Data.Array.Lemmas import Init.Data.Iterators.Lemmas.Consumers.Monadic import Init.Data.Iterators.Lemmas.Monadic.Basic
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_, lean_object* v_h__3_4_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter(lean_object* v_00_u03b1_11_, lean_object* v_00_u03b2_12_, lean_object* v_m_13_, lean_object* v_inst_14_, lean_object* v_it_15_, lean_object* v_motive_16_, lean_object* v_x_17_, lean_object* v_h__1_18_, lean_object* v_h__2_19_, lean_object* v_h__3_20_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___boxed(lean_object* v_00_u03b1_27_, lean_object* v_00_u03b2_28_, lean_object* v_m_29_, lean_object* v_inst_30_, lean_object* v_it_31_, lean_object* v_motive_32_, lean_object* v_x_33_, lean_object* v_h__1_34_, lean_object* v_h__2_35_, lean_object* v_h__3_36_){
_start:
{
lean_object* v_res_37_; 
v_res_37_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter(v_00_u03b1_27_, v_00_u03b2_28_, v_m_29_, v_inst_30_, v_it_31_, v_motive_32_, v_x_33_, v_h__1_34_, v_h__2_35_, v_h__3_36_);
lean_dec(v_it_31_);
lean_dec(v_inst_30_);
return v_res_37_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter___redArg(lean_object* v_x_38_, lean_object* v_h__1_39_, lean_object* v_h__2_40_, lean_object* v_h__3_41_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter(lean_object* v_00_u03b1_48_, lean_object* v_00_u03b1_u2082_49_, lean_object* v_00_u03b2_50_, lean_object* v_m_51_, lean_object* v_inst_52_, lean_object* v_it_u2081_53_, lean_object* v_motive_54_, lean_object* v_x_55_, lean_object* v_h__1_56_, lean_object* v_h__2_57_, lean_object* v_h__3_58_){
_start:
{
switch(lean_obj_tag(v_x_55_))
{
case 0:
{
lean_object* v_it_59_; lean_object* v_out_60_; lean_object* v___x_61_; 
lean_dec(v_h__3_58_);
lean_dec(v_h__2_57_);
v_it_59_ = lean_ctor_get(v_x_55_, 0);
lean_inc(v_it_59_);
v_out_60_ = lean_ctor_get(v_x_55_, 1);
lean_inc(v_out_60_);
lean_dec_ref_known(v_x_55_, 2);
v___x_61_ = lean_apply_3(v_h__1_56_, v_it_59_, v_out_60_, lean_box(0));
return v___x_61_;
}
case 1:
{
lean_object* v_it_62_; lean_object* v___x_63_; 
lean_dec(v_h__3_58_);
lean_dec(v_h__1_56_);
v_it_62_ = lean_ctor_get(v_x_55_, 0);
lean_inc(v_it_62_);
lean_dec_ref_known(v_x_55_, 1);
v___x_63_ = lean_apply_2(v_h__2_57_, v_it_62_, lean_box(0));
return v___x_63_;
}
default: 
{
lean_object* v___x_64_; 
lean_dec(v_h__2_57_);
lean_dec(v_h__1_56_);
v___x_64_ = lean_apply_1(v_h__3_58_, lean_box(0));
return v___x_64_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter___boxed(lean_object* v_00_u03b1_65_, lean_object* v_00_u03b1_u2082_66_, lean_object* v_00_u03b2_67_, lean_object* v_m_68_, lean_object* v_inst_69_, lean_object* v_it_u2081_70_, lean_object* v_motive_71_, lean_object* v_x_72_, lean_object* v_h__1_73_, lean_object* v_h__2_74_, lean_object* v_h__3_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__1_splitter(v_00_u03b1_65_, v_00_u03b1_u2082_66_, v_00_u03b2_67_, v_m_68_, v_inst_69_, v_it_u2081_70_, v_motive_71_, v_x_72_, v_h__1_73_, v_h__2_74_, v_h__3_75_);
lean_dec(v_it_u2081_70_);
lean_dec(v_inst_69_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter___redArg(lean_object* v_x_77_, lean_object* v_h__1_78_, lean_object* v_h__2_79_, lean_object* v_h__3_80_){
_start:
{
switch(lean_obj_tag(v_x_77_))
{
case 0:
{
lean_object* v_it_81_; lean_object* v_out_82_; lean_object* v___x_83_; 
lean_dec(v_h__3_80_);
lean_dec(v_h__2_79_);
v_it_81_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_it_81_);
v_out_82_ = lean_ctor_get(v_x_77_, 1);
lean_inc(v_out_82_);
lean_dec_ref_known(v_x_77_, 2);
v___x_83_ = lean_apply_3(v_h__1_78_, v_it_81_, v_out_82_, lean_box(0));
return v___x_83_;
}
case 1:
{
lean_object* v_it_84_; lean_object* v___x_85_; 
lean_dec(v_h__3_80_);
lean_dec(v_h__1_78_);
v_it_84_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_it_84_);
lean_dec_ref_known(v_x_77_, 1);
v___x_85_ = lean_apply_2(v_h__2_79_, v_it_84_, lean_box(0));
return v___x_85_;
}
default: 
{
lean_object* v___x_86_; 
lean_dec(v_h__2_79_);
lean_dec(v_h__1_78_);
v___x_86_ = lean_apply_1(v_h__3_80_, lean_box(0));
return v___x_86_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter(lean_object* v_00_u03b1_u2082_87_, lean_object* v_00_u03b2_88_, lean_object* v_m_89_, lean_object* v_inst_90_, lean_object* v_it_u2082_91_, lean_object* v_motive_92_, lean_object* v_x_93_, lean_object* v_h__1_94_, lean_object* v_h__2_95_, lean_object* v_h__3_96_){
_start:
{
switch(lean_obj_tag(v_x_93_))
{
case 0:
{
lean_object* v_it_97_; lean_object* v_out_98_; lean_object* v___x_99_; 
lean_dec(v_h__3_96_);
lean_dec(v_h__2_95_);
v_it_97_ = lean_ctor_get(v_x_93_, 0);
lean_inc(v_it_97_);
v_out_98_ = lean_ctor_get(v_x_93_, 1);
lean_inc(v_out_98_);
lean_dec_ref_known(v_x_93_, 2);
v___x_99_ = lean_apply_3(v_h__1_94_, v_it_97_, v_out_98_, lean_box(0));
return v___x_99_;
}
case 1:
{
lean_object* v_it_100_; lean_object* v___x_101_; 
lean_dec(v_h__3_96_);
lean_dec(v_h__1_94_);
v_it_100_ = lean_ctor_get(v_x_93_, 0);
lean_inc(v_it_100_);
lean_dec_ref_known(v_x_93_, 1);
v___x_101_ = lean_apply_2(v_h__2_95_, v_it_100_, lean_box(0));
return v___x_101_;
}
default: 
{
lean_object* v___x_102_; 
lean_dec(v_h__2_95_);
lean_dec(v_h__1_94_);
v___x_102_ = lean_apply_1(v_h__3_96_, lean_box(0));
return v___x_102_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter___boxed(lean_object* v_00_u03b1_u2082_103_, lean_object* v_00_u03b2_104_, lean_object* v_m_105_, lean_object* v_inst_106_, lean_object* v_it_u2082_107_, lean_object* v_motive_108_, lean_object* v_x_109_, lean_object* v_h__1_110_, lean_object* v_h__2_111_, lean_object* v_h__3_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__3_splitter(v_00_u03b1_u2082_103_, v_00_u03b2_104_, v_m_105_, v_inst_106_, v_it_u2082_107_, v_motive_108_, v_x_109_, v_h__1_110_, v_h__2_111_, v_h__3_112_);
lean_dec(v_it_u2082_107_);
lean_dec(v_inst_106_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___redArg(lean_object* v_x_114_, lean_object* v_h__1_115_, lean_object* v_h__2_116_, lean_object* v_h__3_117_){
_start:
{
switch(lean_obj_tag(v_x_114_))
{
case 0:
{
lean_object* v_it_118_; lean_object* v_out_119_; lean_object* v___x_120_; 
lean_dec(v_h__3_117_);
lean_dec(v_h__2_116_);
v_it_118_ = lean_ctor_get(v_x_114_, 0);
lean_inc(v_it_118_);
v_out_119_ = lean_ctor_get(v_x_114_, 1);
lean_inc(v_out_119_);
lean_dec_ref_known(v_x_114_, 2);
v___x_120_ = lean_apply_3(v_h__1_115_, v_it_118_, v_out_119_, lean_box(0));
return v___x_120_;
}
case 1:
{
lean_object* v_it_121_; lean_object* v___x_122_; 
lean_dec(v_h__3_117_);
lean_dec(v_h__1_115_);
v_it_121_ = lean_ctor_get(v_x_114_, 0);
lean_inc(v_it_121_);
lean_dec_ref_known(v_x_114_, 1);
v___x_122_ = lean_apply_2(v_h__2_116_, v_it_121_, lean_box(0));
return v___x_122_;
}
default: 
{
lean_object* v___x_123_; 
lean_dec(v_h__2_116_);
lean_dec(v_h__1_115_);
v___x_123_ = lean_apply_1(v_h__3_117_, lean_box(0));
return v___x_123_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter(lean_object* v_00_u03b1_124_, lean_object* v_00_u03b2_125_, lean_object* v_m_126_, lean_object* v_inst_127_, lean_object* v_it_u2081_128_, lean_object* v_motive_129_, lean_object* v_x_130_, lean_object* v_h__1_131_, lean_object* v_h__2_132_, lean_object* v_h__3_133_){
_start:
{
switch(lean_obj_tag(v_x_130_))
{
case 0:
{
lean_object* v_it_134_; lean_object* v_out_135_; lean_object* v___x_136_; 
lean_dec(v_h__3_133_);
lean_dec(v_h__2_132_);
v_it_134_ = lean_ctor_get(v_x_130_, 0);
lean_inc(v_it_134_);
v_out_135_ = lean_ctor_get(v_x_130_, 1);
lean_inc(v_out_135_);
lean_dec_ref_known(v_x_130_, 2);
v___x_136_ = lean_apply_3(v_h__1_131_, v_it_134_, v_out_135_, lean_box(0));
return v___x_136_;
}
case 1:
{
lean_object* v_it_137_; lean_object* v___x_138_; 
lean_dec(v_h__3_133_);
lean_dec(v_h__1_131_);
v_it_137_ = lean_ctor_get(v_x_130_, 0);
lean_inc(v_it_137_);
lean_dec_ref_known(v_x_130_, 1);
v___x_138_ = lean_apply_2(v_h__2_132_, v_it_137_, lean_box(0));
return v___x_138_;
}
default: 
{
lean_object* v___x_139_; 
lean_dec(v_h__2_132_);
lean_dec(v_h__1_131_);
v___x_139_ = lean_apply_1(v_h__3_133_, lean_box(0));
return v___x_139_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter___boxed(lean_object* v_00_u03b1_140_, lean_object* v_00_u03b2_141_, lean_object* v_m_142_, lean_object* v_inst_143_, lean_object* v_it_u2081_144_, lean_object* v_motive_145_, lean_object* v_x_146_, lean_object* v_h__1_147_, lean_object* v_h__2_148_, lean_object* v_h__3_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flatMapAfterM_match__1_splitter(v_00_u03b1_140_, v_00_u03b2_141_, v_m_142_, v_inst_143_, v_it_u2081_144_, v_motive_145_, v_x_146_, v_h__1_147_, v_h__2_148_, v_h__3_149_);
lean_dec(v_it_u2081_144_);
lean_dec(v_inst_143_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__5_splitter___redArg(lean_object* v_it_u2082_151_, lean_object* v_h__1_152_, lean_object* v_h__2_153_){
_start:
{
if (lean_obj_tag(v_it_u2082_151_) == 0)
{
lean_object* v___x_154_; lean_object* v___x_155_; 
lean_dec(v_h__2_153_);
v___x_154_ = lean_box(0);
v___x_155_ = lean_apply_1(v_h__1_152_, v___x_154_);
return v___x_155_;
}
else
{
lean_object* v_val_156_; lean_object* v___x_157_; 
lean_dec(v_h__1_152_);
v_val_156_ = lean_ctor_get(v_it_u2082_151_, 0);
lean_inc(v_val_156_);
lean_dec_ref_known(v_it_u2082_151_, 1);
v___x_157_ = lean_apply_1(v_h__2_153_, v_val_156_);
return v___x_157_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap_0__Std_IterM_step__flattenAfter_match__5_splitter(lean_object* v_00_u03b1_u2082_158_, lean_object* v_00_u03b2_159_, lean_object* v_m_160_, lean_object* v_motive_161_, lean_object* v_it_u2082_162_, lean_object* v_h__1_163_, lean_object* v_h__2_164_){
_start:
{
if (lean_obj_tag(v_it_u2082_162_) == 0)
{
lean_object* v___x_165_; lean_object* v___x_166_; 
lean_dec(v_h__2_164_);
v___x_165_ = lean_box(0);
v___x_166_ = lean_apply_1(v_h__1_163_, v___x_165_);
return v___x_166_;
}
else
{
lean_object* v_val_167_; lean_object* v___x_168_; 
lean_dec(v_h__1_163_);
v_val_167_ = lean_ctor_get(v_it_u2082_162_, 0);
lean_inc(v_val_167_);
lean_dec_ref_known(v_it_u2082_162_, 1);
v___x_168_ = lean_apply_1(v_h__2_164_, v_val_167_);
return v___x_168_;
}
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FlatMap(builtin);
}
#ifdef __cplusplus
}
#endif
