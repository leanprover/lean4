// Lean compiler output
// Module: Init.Data.Iterators.Lemmas.Consumers.Loop
// Imports: import all Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop import all Init.Data.Iterators.Consumers.Loop import all Init.Data.Iterators.Consumers.Monadic.Collect import Init.Data.Array.Monadic public import Init.Data.Iterators.Consumers.Collect public import Init.Data.Iterators.Consumers.Loop public import Init.Data.List.Monadic import Init.Data.Iterators.Lemmas.Basic import Init.Data.Iterators.Lemmas.Consumers.Collect import Init.Data.List.Find import Init.Data.Option.Lemmas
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_toArray__eq__match__step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_toArray__eq__match__step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterStep_successor_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterStep_successor_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_length__eq__match__step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_length__eq__match__step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__List_findSomeM_x3f__cons_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__List_findSomeM_x3f__cons_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f__eq__match__step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f__eq__match__step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_, lean_object* v_h__3_4_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter(lean_object* v_00_u03b1_11_, lean_object* v_00_u03b2_12_, lean_object* v_inst_13_, lean_object* v_it_14_, lean_object* v_motive_15_, lean_object* v_x_16_, lean_object* v_h__1_17_, lean_object* v_h__2_18_, lean_object* v_h__3_19_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter___boxed(lean_object* v_00_u03b1_26_, lean_object* v_00_u03b2_27_, lean_object* v_inst_28_, lean_object* v_it_29_, lean_object* v_motive_30_, lean_object* v_x_31_, lean_object* v_h__1_32_, lean_object* v_h__2_33_, lean_object* v_h__3_34_){
_start:
{
lean_object* v_res_35_; 
v_res_35_ = l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_forIn_x27__eq__match__step_match__3_splitter(v_00_u03b1_26_, v_00_u03b2_27_, v_inst_28_, v_it_29_, v_motive_30_, v_x_31_, v_h__1_32_, v_h__2_33_, v_h__3_34_);
lean_dec(v_it_29_);
lean_dec(v_inst_28_);
return v_res_35_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___redArg(lean_object* v_x_36_, lean_object* v_h__1_37_, lean_object* v_h__2_38_, lean_object* v_h__3_39_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter(lean_object* v_00_u03b1_46_, lean_object* v_00_u03b2_47_, lean_object* v_m_48_, lean_object* v_inst_49_, lean_object* v_it_50_, lean_object* v_motive_51_, lean_object* v_x_52_, lean_object* v_h__1_53_, lean_object* v_h__2_54_, lean_object* v_h__3_55_){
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___boxed(lean_object* v_00_u03b1_62_, lean_object* v_00_u03b2_63_, lean_object* v_m_64_, lean_object* v_inst_65_, lean_object* v_it_66_, lean_object* v_motive_67_, lean_object* v_x_68_, lean_object* v_h__1_69_, lean_object* v_h__2_70_, lean_object* v_h__3_71_){
_start:
{
lean_object* v_res_72_; 
v_res_72_ = l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter(v_00_u03b1_62_, v_00_u03b2_63_, v_m_64_, v_inst_65_, v_it_66_, v_motive_67_, v_x_68_, v_h__1_69_, v_h__2_70_, v_h__3_71_);
lean_dec(v_it_66_);
lean_dec(v_inst_65_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter___redArg(lean_object* v_____do__lift_73_, lean_object* v_h__1_74_, lean_object* v_h__2_75_){
_start:
{
if (lean_obj_tag(v_____do__lift_73_) == 0)
{
lean_object* v_a_76_; lean_object* v___x_77_; 
lean_dec(v_h__1_74_);
v_a_76_ = lean_ctor_get(v_____do__lift_73_, 0);
lean_inc(v_a_76_);
lean_dec_ref_known(v_____do__lift_73_, 1);
v___x_77_ = lean_apply_2(v_h__2_75_, v_a_76_, lean_box(0));
return v___x_77_;
}
else
{
lean_object* v_a_78_; lean_object* v___x_79_; 
lean_dec(v_h__2_75_);
v_a_78_ = lean_ctor_get(v_____do__lift_73_, 0);
lean_inc(v_a_78_);
lean_dec_ref_known(v_____do__lift_73_, 1);
v___x_79_ = lean_apply_2(v_h__1_74_, v_a_78_, lean_box(0));
return v___x_79_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter(lean_object* v_00_u03b2_80_, lean_object* v_00_u03b3_81_, lean_object* v_init_82_, lean_object* v_PlausibleForInStep_83_, lean_object* v_out_84_, lean_object* v_motive_85_, lean_object* v_____do__lift_86_, lean_object* v_h__1_87_, lean_object* v_h__2_88_){
_start:
{
if (lean_obj_tag(v_____do__lift_86_) == 0)
{
lean_object* v_a_89_; lean_object* v___x_90_; 
lean_dec(v_h__1_87_);
v_a_89_ = lean_ctor_get(v_____do__lift_86_, 0);
lean_inc(v_a_89_);
lean_dec_ref_known(v_____do__lift_86_, 1);
v___x_90_ = lean_apply_2(v_h__2_88_, v_a_89_, lean_box(0));
return v___x_90_;
}
else
{
lean_object* v_a_91_; lean_object* v___x_92_; 
lean_dec(v_h__2_88_);
v_a_91_ = lean_ctor_get(v_____do__lift_86_, 0);
lean_inc(v_a_91_);
lean_dec_ref_known(v_____do__lift_86_, 1);
v___x_92_ = lean_apply_2(v_h__1_87_, v_a_91_, lean_box(0));
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter___boxed(lean_object* v_00_u03b2_93_, lean_object* v_00_u03b3_94_, lean_object* v_init_95_, lean_object* v_PlausibleForInStep_96_, lean_object* v_out_97_, lean_object* v_motive_98_, lean_object* v_____do__lift_99_, lean_object* v_h__1_100_, lean_object* v_h__2_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__1_splitter(v_00_u03b2_93_, v_00_u03b3_94_, v_init_95_, v_PlausibleForInStep_96_, v_out_97_, v_motive_98_, v_____do__lift_99_, v_h__1_100_, v_h__2_101_);
lean_dec(v_out_97_);
lean_dec(v_init_95_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_toArray__eq__match__step_match__1_splitter___redArg(lean_object* v_x_103_, lean_object* v_h__1_104_, lean_object* v_h__2_105_, lean_object* v_h__3_106_){
_start:
{
switch(lean_obj_tag(v_x_103_))
{
case 0:
{
lean_object* v_it_107_; lean_object* v_out_108_; lean_object* v___x_109_; 
lean_dec(v_h__3_106_);
lean_dec(v_h__2_105_);
v_it_107_ = lean_ctor_get(v_x_103_, 0);
lean_inc(v_it_107_);
v_out_108_ = lean_ctor_get(v_x_103_, 1);
lean_inc(v_out_108_);
lean_dec_ref_known(v_x_103_, 2);
v___x_109_ = lean_apply_2(v_h__1_104_, v_it_107_, v_out_108_);
return v___x_109_;
}
case 1:
{
lean_object* v_it_110_; lean_object* v___x_111_; 
lean_dec(v_h__3_106_);
lean_dec(v_h__1_104_);
v_it_110_ = lean_ctor_get(v_x_103_, 0);
lean_inc(v_it_110_);
lean_dec_ref_known(v_x_103_, 1);
v___x_111_ = lean_apply_1(v_h__2_105_, v_it_110_);
return v___x_111_;
}
default: 
{
lean_object* v___x_112_; lean_object* v___x_113_; 
lean_dec(v_h__2_105_);
lean_dec(v_h__1_104_);
v___x_112_ = lean_box(0);
v___x_113_ = lean_apply_1(v_h__3_106_, v___x_112_);
return v___x_113_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_toArray__eq__match__step_match__1_splitter(lean_object* v_00_u03b1_114_, lean_object* v_00_u03b2_115_, lean_object* v_motive_116_, lean_object* v_x_117_, lean_object* v_h__1_118_, lean_object* v_h__2_119_, lean_object* v_h__3_120_){
_start:
{
switch(lean_obj_tag(v_x_117_))
{
case 0:
{
lean_object* v_it_121_; lean_object* v_out_122_; lean_object* v___x_123_; 
lean_dec(v_h__3_120_);
lean_dec(v_h__2_119_);
v_it_121_ = lean_ctor_get(v_x_117_, 0);
lean_inc(v_it_121_);
v_out_122_ = lean_ctor_get(v_x_117_, 1);
lean_inc(v_out_122_);
lean_dec_ref_known(v_x_117_, 2);
v___x_123_ = lean_apply_2(v_h__1_118_, v_it_121_, v_out_122_);
return v___x_123_;
}
case 1:
{
lean_object* v_it_124_; lean_object* v___x_125_; 
lean_dec(v_h__3_120_);
lean_dec(v_h__1_118_);
v_it_124_ = lean_ctor_get(v_x_117_, 0);
lean_inc(v_it_124_);
lean_dec_ref_known(v_x_117_, 1);
v___x_125_ = lean_apply_1(v_h__2_119_, v_it_124_);
return v___x_125_;
}
default: 
{
lean_object* v___x_126_; lean_object* v___x_127_; 
lean_dec(v_h__2_119_);
lean_dec(v_h__1_118_);
v___x_126_ = lean_box(0);
v___x_127_ = lean_apply_1(v_h__3_120_, v___x_126_);
return v___x_127_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterStep_successor_match__1_splitter___redArg(lean_object* v_x_128_, lean_object* v_h__1_129_, lean_object* v_h__2_130_, lean_object* v_h__3_131_){
_start:
{
switch(lean_obj_tag(v_x_128_))
{
case 0:
{
lean_object* v_it_132_; lean_object* v_out_133_; lean_object* v___x_134_; 
lean_dec(v_h__3_131_);
lean_dec(v_h__2_130_);
v_it_132_ = lean_ctor_get(v_x_128_, 0);
lean_inc(v_it_132_);
v_out_133_ = lean_ctor_get(v_x_128_, 1);
lean_inc(v_out_133_);
lean_dec_ref_known(v_x_128_, 2);
v___x_134_ = lean_apply_2(v_h__1_129_, v_it_132_, v_out_133_);
return v___x_134_;
}
case 1:
{
lean_object* v_it_135_; lean_object* v___x_136_; 
lean_dec(v_h__3_131_);
lean_dec(v_h__1_129_);
v_it_135_ = lean_ctor_get(v_x_128_, 0);
lean_inc(v_it_135_);
lean_dec_ref_known(v_x_128_, 1);
v___x_136_ = lean_apply_1(v_h__2_130_, v_it_135_);
return v___x_136_;
}
default: 
{
lean_object* v___x_137_; lean_object* v___x_138_; 
lean_dec(v_h__2_130_);
lean_dec(v_h__1_129_);
v___x_137_ = lean_box(0);
v___x_138_ = lean_apply_1(v_h__3_131_, v___x_137_);
return v___x_138_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_IterStep_successor_match__1_splitter(lean_object* v_00_u03b1_139_, lean_object* v_00_u03b2_140_, lean_object* v_motive_141_, lean_object* v_x_142_, lean_object* v_h__1_143_, lean_object* v_h__2_144_, lean_object* v_h__3_145_){
_start:
{
switch(lean_obj_tag(v_x_142_))
{
case 0:
{
lean_object* v_it_146_; lean_object* v_out_147_; lean_object* v___x_148_; 
lean_dec(v_h__3_145_);
lean_dec(v_h__2_144_);
v_it_146_ = lean_ctor_get(v_x_142_, 0);
lean_inc(v_it_146_);
v_out_147_ = lean_ctor_get(v_x_142_, 1);
lean_inc(v_out_147_);
lean_dec_ref_known(v_x_142_, 2);
v___x_148_ = lean_apply_2(v_h__1_143_, v_it_146_, v_out_147_);
return v___x_148_;
}
case 1:
{
lean_object* v_it_149_; lean_object* v___x_150_; 
lean_dec(v_h__3_145_);
lean_dec(v_h__1_143_);
v_it_149_ = lean_ctor_get(v_x_142_, 0);
lean_inc(v_it_149_);
lean_dec_ref_known(v_x_142_, 1);
v___x_150_ = lean_apply_1(v_h__2_144_, v_it_149_);
return v___x_150_;
}
default: 
{
lean_object* v___x_151_; lean_object* v___x_152_; 
lean_dec(v_h__2_144_);
lean_dec(v_h__1_143_);
v___x_151_ = lean_box(0);
v___x_152_ = lean_apply_1(v_h__3_145_, v___x_151_);
return v___x_152_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_length__eq__match__step_match__1_splitter___redArg(lean_object* v_x_153_, lean_object* v_h__1_154_, lean_object* v_h__2_155_, lean_object* v_h__3_156_){
_start:
{
switch(lean_obj_tag(v_x_153_))
{
case 0:
{
lean_object* v_it_157_; lean_object* v_out_158_; lean_object* v___x_159_; 
lean_dec(v_h__3_156_);
lean_dec(v_h__2_155_);
v_it_157_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_it_157_);
v_out_158_ = lean_ctor_get(v_x_153_, 1);
lean_inc(v_out_158_);
lean_dec_ref_known(v_x_153_, 2);
v___x_159_ = lean_apply_2(v_h__1_154_, v_it_157_, v_out_158_);
return v___x_159_;
}
case 1:
{
lean_object* v_it_160_; lean_object* v___x_161_; 
lean_dec(v_h__3_156_);
lean_dec(v_h__1_154_);
v_it_160_ = lean_ctor_get(v_x_153_, 0);
lean_inc(v_it_160_);
lean_dec_ref_known(v_x_153_, 1);
v___x_161_ = lean_apply_1(v_h__2_155_, v_it_160_);
return v___x_161_;
}
default: 
{
lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v_h__2_155_);
lean_dec(v_h__1_154_);
v___x_162_ = lean_box(0);
v___x_163_ = lean_apply_1(v_h__3_156_, v___x_162_);
return v___x_163_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_length__eq__match__step_match__1_splitter(lean_object* v_00_u03b1_164_, lean_object* v_00_u03b2_165_, lean_object* v_motive_166_, lean_object* v_x_167_, lean_object* v_h__1_168_, lean_object* v_h__2_169_, lean_object* v_h__3_170_){
_start:
{
switch(lean_obj_tag(v_x_167_))
{
case 0:
{
lean_object* v_it_171_; lean_object* v_out_172_; lean_object* v___x_173_; 
lean_dec(v_h__3_170_);
lean_dec(v_h__2_169_);
v_it_171_ = lean_ctor_get(v_x_167_, 0);
lean_inc(v_it_171_);
v_out_172_ = lean_ctor_get(v_x_167_, 1);
lean_inc(v_out_172_);
lean_dec_ref_known(v_x_167_, 2);
v___x_173_ = lean_apply_2(v_h__1_168_, v_it_171_, v_out_172_);
return v___x_173_;
}
case 1:
{
lean_object* v_it_174_; lean_object* v___x_175_; 
lean_dec(v_h__3_170_);
lean_dec(v_h__1_168_);
v_it_174_ = lean_ctor_get(v_x_167_, 0);
lean_inc(v_it_174_);
lean_dec_ref_known(v_x_167_, 1);
v___x_175_ = lean_apply_1(v_h__2_169_, v_it_174_);
return v___x_175_;
}
default: 
{
lean_object* v___x_176_; lean_object* v___x_177_; 
lean_dec(v_h__2_169_);
lean_dec(v_h__1_168_);
v___x_176_ = lean_box(0);
v___x_177_ = lean_apply_1(v_h__3_170_, v___x_176_);
return v___x_177_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f_match__1_splitter___redArg(lean_object* v_____do__lift_178_, lean_object* v_h__1_179_, lean_object* v_h__2_180_){
_start:
{
if (lean_obj_tag(v_____do__lift_178_) == 0)
{
lean_object* v___x_181_; lean_object* v___x_182_; 
lean_dec(v_h__2_180_);
v___x_181_ = lean_box(0);
v___x_182_ = lean_apply_1(v_h__1_179_, v___x_181_);
return v___x_182_;
}
else
{
lean_object* v_val_183_; lean_object* v___x_184_; 
lean_dec(v_h__1_179_);
v_val_183_ = lean_ctor_get(v_____do__lift_178_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v_____do__lift_178_, 1);
v___x_184_ = lean_apply_1(v_h__2_180_, v_val_183_);
return v___x_184_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f_match__1_splitter(lean_object* v_00_u03b3_185_, lean_object* v_motive_186_, lean_object* v_____do__lift_187_, lean_object* v_h__1_188_, lean_object* v_h__2_189_){
_start:
{
if (lean_obj_tag(v_____do__lift_187_) == 0)
{
lean_object* v___x_190_; lean_object* v___x_191_; 
lean_dec(v_h__2_189_);
v___x_190_ = lean_box(0);
v___x_191_ = lean_apply_1(v_h__1_188_, v___x_190_);
return v___x_191_;
}
else
{
lean_object* v_val_192_; lean_object* v___x_193_; 
lean_dec(v_h__1_188_);
v_val_192_ = lean_ctor_get(v_____do__lift_187_, 0);
lean_inc(v_val_192_);
lean_dec_ref_known(v_____do__lift_187_, 1);
v___x_193_ = lean_apply_1(v_h__2_189_, v_val_192_);
return v___x_193_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__List_findSomeM_x3f__cons_match__1_splitter___redArg(lean_object* v_____do__lift_194_, lean_object* v_h__1_195_, lean_object* v_h__2_196_){
_start:
{
if (lean_obj_tag(v_____do__lift_194_) == 0)
{
lean_object* v___x_197_; lean_object* v___x_198_; 
lean_dec(v_h__1_195_);
v___x_197_ = lean_box(0);
v___x_198_ = lean_apply_1(v_h__2_196_, v___x_197_);
return v___x_198_;
}
else
{
lean_object* v_val_199_; lean_object* v___x_200_; 
lean_dec(v_h__2_196_);
v_val_199_ = lean_ctor_get(v_____do__lift_194_, 0);
lean_inc(v_val_199_);
lean_dec_ref_known(v_____do__lift_194_, 1);
v___x_200_ = lean_apply_1(v_h__1_195_, v_val_199_);
return v___x_200_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__List_findSomeM_x3f__cons_match__1_splitter(lean_object* v_00_u03b2_201_, lean_object* v_motive_202_, lean_object* v_____do__lift_203_, lean_object* v_h__1_204_, lean_object* v_h__2_205_){
_start:
{
if (lean_obj_tag(v_____do__lift_203_) == 0)
{
lean_object* v___x_206_; lean_object* v___x_207_; 
lean_dec(v_h__1_204_);
v___x_206_ = lean_box(0);
v___x_207_ = lean_apply_1(v_h__2_205_, v___x_206_);
return v___x_207_;
}
else
{
lean_object* v_val_208_; lean_object* v___x_209_; 
lean_dec(v_h__2_205_);
v_val_208_ = lean_ctor_get(v_____do__lift_203_, 0);
lean_inc(v_val_208_);
lean_dec_ref_known(v_____do__lift_203_, 1);
v___x_209_ = lean_apply_1(v_h__1_204_, v_val_208_);
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f__eq__match__step_match__1_splitter___redArg(lean_object* v_____do__lift_210_, lean_object* v_h__1_211_, lean_object* v_h__2_212_){
_start:
{
if (lean_obj_tag(v_____do__lift_210_) == 0)
{
lean_object* v___x_213_; lean_object* v___x_214_; 
lean_dec(v_h__2_212_);
v___x_213_ = lean_box(0);
v___x_214_ = lean_apply_1(v_h__1_211_, v___x_213_);
return v___x_214_;
}
else
{
lean_object* v_val_215_; lean_object* v___x_216_; 
lean_dec(v_h__1_211_);
v_val_215_ = lean_ctor_get(v_____do__lift_210_, 0);
lean_inc(v_val_215_);
lean_dec_ref_known(v_____do__lift_210_, 1);
v___x_216_ = lean_apply_1(v_h__2_212_, v_val_215_);
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Consumers_Loop_0__Std_Iter_findSomeM_x3f__eq__match__step_match__1_splitter(lean_object* v_00_u03b3_217_, lean_object* v_motive_218_, lean_object* v_____do__lift_219_, lean_object* v_h__1_220_, lean_object* v_h__2_221_){
_start:
{
if (lean_obj_tag(v_____do__lift_219_) == 0)
{
lean_object* v___x_222_; lean_object* v___x_223_; 
lean_dec(v_h__2_221_);
v___x_222_ = lean_box(0);
v___x_223_ = lean_apply_1(v_h__1_220_, v___x_222_);
return v___x_223_;
}
else
{
lean_object* v_val_224_; lean_object* v___x_225_; 
lean_dec(v_h__1_220_);
v_val_224_ = lean_ctor_get(v_____do__lift_219_, 0);
lean_inc(v_val_224_);
lean_dec_ref_known(v_____do__lift_219_, 1);
v___x_225_ = lean_apply_1(v_h__2_221_, v_val_224_);
return v___x_225_;
}
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Find(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_List_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_List_Find(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Find(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Lemmas_Consumers_Loop(builtin);
}
#ifdef __cplusplus
}
#endif
