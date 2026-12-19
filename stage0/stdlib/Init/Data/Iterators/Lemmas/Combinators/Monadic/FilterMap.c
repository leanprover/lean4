// Lean compiler output
// Module: Init.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap
// Imports: public import Init.Data.Iterators.Combinators.Monadic.FilterMap import all Init.Data.Iterators.Consumers.Monadic.Collect import Init.Data.Array.Monadic public import Init.Data.Iterators.Consumers.Monadic.Collect public import Init.Data.List.Control import Init.Data.Bool import Init.Data.Iterators.Lemmas.Consumers.Monadic.Collect import Init.Data.Iterators.Lemmas.Consumers.Monadic.Loop import Init.Data.Iterators.Lemmas.Monadic.Basic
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
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___redArg(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_subtypeCasesOn_x27___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_subtypeCasesOn_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_toList__filterMapWithPostcondition__filterMapWithPostcondition_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_toList__filterMapWithPostcondition__filterMapWithPostcondition_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__List_filterMap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__List_filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn_x27__eq__match__step_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn_x27__eq__match__step_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_foldM__filterMapWithPostcondition_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_foldM__filterMapWithPostcondition_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn__filterMapWithPostcondition_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn__filterMapWithPostcondition_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter___redArg(lean_object* v_____do__lift_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_){
_start:
{
if (lean_obj_tag(v_____do__lift_1_) == 0)
{
lean_object* v___x_4_; 
lean_dec(v_h__2_3_);
v___x_4_ = lean_apply_1(v_h__1_2_, lean_box(0));
return v___x_4_;
}
else
{
lean_object* v_val_5_; lean_object* v___x_6_; 
lean_dec(v_h__1_2_);
v_val_5_ = lean_ctor_get(v_____do__lift_1_, 0);
lean_inc(v_val_5_);
lean_dec_ref_known(v_____do__lift_1_, 1);
v___x_6_ = lean_apply_2(v_h__2_3_, v_val_5_, lean_box(0));
return v___x_6_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter(lean_object* v_00_u03b2_7_, lean_object* v_00_u03b3_8_, lean_object* v_n_9_, lean_object* v_f_10_, lean_object* v_out_11_, lean_object* v_motive_12_, lean_object* v_____do__lift_13_, lean_object* v_h__1_14_, lean_object* v_h__2_15_){
_start:
{
if (lean_obj_tag(v_____do__lift_13_) == 0)
{
lean_object* v___x_16_; 
lean_dec(v_h__2_15_);
v___x_16_ = lean_apply_1(v_h__1_14_, lean_box(0));
return v___x_16_;
}
else
{
lean_object* v_val_17_; lean_object* v___x_18_; 
lean_dec(v_h__1_14_);
v_val_17_ = lean_ctor_get(v_____do__lift_13_, 0);
lean_inc(v_val_17_);
lean_dec_ref_known(v_____do__lift_13_, 1);
v___x_18_ = lean_apply_2(v_h__2_15_, v_val_17_, lean_box(0));
return v___x_18_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter___boxed(lean_object* v_00_u03b2_19_, lean_object* v_00_u03b3_20_, lean_object* v_n_21_, lean_object* v_f_22_, lean_object* v_out_23_, lean_object* v_motive_24_, lean_object* v_____do__lift_25_, lean_object* v_h__1_26_, lean_object* v_h__2_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Iterators_Types_FilterMap_instIterator_match__1_splitter(v_00_u03b2_19_, v_00_u03b3_20_, v_n_21_, v_f_22_, v_out_23_, v_motive_24_, v_____do__lift_25_, v_h__1_26_, v_h__2_27_);
lean_dec(v_out_23_);
lean_dec(v_f_22_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter___redArg(lean_object* v_____do__lift_29_, lean_object* v_h__1_30_, lean_object* v_h__2_31_){
_start:
{
if (lean_obj_tag(v_____do__lift_29_) == 0)
{
lean_object* v___x_32_; 
lean_dec(v_h__2_31_);
v___x_32_ = lean_apply_1(v_h__1_30_, lean_box(0));
return v___x_32_;
}
else
{
lean_object* v_val_33_; lean_object* v___x_34_; 
lean_dec(v_h__1_30_);
v_val_33_ = lean_ctor_get(v_____do__lift_29_, 0);
lean_inc(v_val_33_);
lean_dec_ref_known(v_____do__lift_29_, 1);
v___x_34_ = lean_apply_2(v_h__2_31_, v_val_33_, lean_box(0));
return v___x_34_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter(lean_object* v_00_u03b2_35_, lean_object* v_00_u03b2_x27_36_, lean_object* v_n_37_, lean_object* v_f_38_, lean_object* v_out_39_, lean_object* v_motive_40_, lean_object* v_____do__lift_41_, lean_object* v_h__1_42_, lean_object* v_h__2_43_){
_start:
{
if (lean_obj_tag(v_____do__lift_41_) == 0)
{
lean_object* v___x_44_; 
lean_dec(v_h__2_43_);
v___x_44_ = lean_apply_1(v_h__1_42_, lean_box(0));
return v___x_44_;
}
else
{
lean_object* v_val_45_; lean_object* v___x_46_; 
lean_dec(v_h__1_42_);
v_val_45_ = lean_ctor_get(v_____do__lift_41_, 0);
lean_inc(v_val_45_);
lean_dec_ref_known(v_____do__lift_41_, 1);
v___x_46_ = lean_apply_2(v_h__2_43_, v_val_45_, lean_box(0));
return v___x_46_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter___boxed(lean_object* v_00_u03b2_47_, lean_object* v_00_u03b2_x27_48_, lean_object* v_n_49_, lean_object* v_f_50_, lean_object* v_out_51_, lean_object* v_motive_52_, lean_object* v_____do__lift_53_, lean_object* v_h__1_54_, lean_object* v_h__2_55_){
_start:
{
lean_object* v_res_56_; 
v_res_56_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__1_splitter(v_00_u03b2_47_, v_00_u03b2_x27_48_, v_n_49_, v_f_50_, v_out_51_, v_motive_52_, v_____do__lift_53_, v_h__1_54_, v_h__2_55_);
lean_dec(v_out_51_);
lean_dec(v_f_50_);
return v_res_56_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___redArg(uint8_t v_____do__lift_57_, lean_object* v_h__1_58_, lean_object* v_h__2_59_){
_start:
{
if (v_____do__lift_57_ == 0)
{
lean_object* v___x_60_; 
lean_dec(v_h__2_59_);
v___x_60_ = lean_apply_1(v_h__1_58_, lean_box(0));
return v___x_60_;
}
else
{
lean_object* v___x_61_; 
lean_dec(v_h__1_58_);
v___x_61_ = lean_apply_1(v_h__2_59_, lean_box(0));
return v___x_61_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___redArg___boxed(lean_object* v_____do__lift_62_, lean_object* v_h__1_63_, lean_object* v_h__2_64_){
_start:
{
uint8_t v_____do__lift_23__boxed_65_; lean_object* v_res_66_; 
v_____do__lift_23__boxed_65_ = lean_unbox(v_____do__lift_62_);
v_res_66_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___redArg(v_____do__lift_23__boxed_65_, v_h__1_63_, v_h__2_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter(lean_object* v_00_u03b2_67_, lean_object* v_n_68_, lean_object* v_f_69_, lean_object* v_out_70_, lean_object* v_motive_71_, uint8_t v_____do__lift_72_, lean_object* v_h__1_73_, lean_object* v_h__2_74_){
_start:
{
if (v_____do__lift_72_ == 0)
{
lean_object* v___x_75_; 
lean_dec(v_h__2_74_);
v___x_75_ = lean_apply_1(v_h__1_73_, lean_box(0));
return v___x_75_;
}
else
{
lean_object* v___x_76_; 
lean_dec(v_h__1_73_);
v___x_76_ = lean_apply_1(v_h__2_74_, lean_box(0));
return v___x_76_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter___boxed(lean_object* v_00_u03b2_77_, lean_object* v_n_78_, lean_object* v_f_79_, lean_object* v_out_80_, lean_object* v_motive_81_, lean_object* v_____do__lift_82_, lean_object* v_h__1_83_, lean_object* v_h__2_84_){
_start:
{
uint8_t v_____do__lift_30__boxed_85_; lean_object* v_res_86_; 
v_____do__lift_30__boxed_85_ = lean_unbox(v_____do__lift_82_);
v_res_86_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterWithPostcondition_match__1_splitter(v_00_u03b2_77_, v_n_78_, v_f_79_, v_out_80_, v_motive_81_, v_____do__lift_30__boxed_85_, v_h__1_83_, v_h__2_84_);
lean_dec(v_out_80_);
lean_dec(v_f_79_);
return v_res_86_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___redArg(uint8_t v_____do__lift_87_, lean_object* v_h__1_88_, lean_object* v_h__2_89_){
_start:
{
if (v_____do__lift_87_ == 0)
{
lean_object* v___x_90_; 
lean_dec(v_h__2_89_);
v___x_90_ = lean_apply_1(v_h__1_88_, lean_box(0));
return v___x_90_;
}
else
{
lean_object* v___x_91_; 
lean_dec(v_h__1_88_);
v___x_91_ = lean_apply_1(v_h__2_89_, lean_box(0));
return v___x_91_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___redArg___boxed(lean_object* v_____do__lift_92_, lean_object* v_h__1_93_, lean_object* v_h__2_94_){
_start:
{
uint8_t v_____do__lift_25__boxed_95_; lean_object* v_res_96_; 
v_____do__lift_25__boxed_95_ = lean_unbox(v_____do__lift_92_);
v_res_96_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___redArg(v_____do__lift_25__boxed_95_, v_h__1_93_, v_h__2_94_);
return v_res_96_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter(lean_object* v_00_u03b2_97_, lean_object* v_n_98_, lean_object* v_f_99_, lean_object* v_inst_100_, lean_object* v_out_101_, lean_object* v_motive_102_, uint8_t v_____do__lift_103_, lean_object* v_h__1_104_, lean_object* v_h__2_105_){
_start:
{
if (v_____do__lift_103_ == 0)
{
lean_object* v___x_106_; 
lean_dec(v_h__2_105_);
v___x_106_ = lean_apply_1(v_h__1_104_, lean_box(0));
return v___x_106_;
}
else
{
lean_object* v___x_107_; 
lean_dec(v_h__1_104_);
v___x_107_ = lean_apply_1(v_h__2_105_, lean_box(0));
return v___x_107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter___boxed(lean_object* v_00_u03b2_108_, lean_object* v_n_109_, lean_object* v_f_110_, lean_object* v_inst_111_, lean_object* v_out_112_, lean_object* v_motive_113_, lean_object* v_____do__lift_114_, lean_object* v_h__1_115_, lean_object* v_h__2_116_){
_start:
{
uint8_t v_____do__lift_33__boxed_117_; lean_object* v_res_118_; 
v_____do__lift_33__boxed_117_ = lean_unbox(v_____do__lift_114_);
v_res_118_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterM_match__1_splitter(v_00_u03b2_108_, v_n_109_, v_f_110_, v_inst_111_, v_out_112_, v_motive_113_, v_____do__lift_33__boxed_117_, v_h__1_115_, v_h__2_116_);
lean_dec(v_out_112_);
lean_dec(v_inst_111_);
lean_dec(v_f_110_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___redArg(lean_object* v_x_119_, lean_object* v_h__1_120_, lean_object* v_h__2_121_, lean_object* v_h__3_122_){
_start:
{
switch(lean_obj_tag(v_x_119_))
{
case 0:
{
lean_object* v_it_123_; lean_object* v_out_124_; lean_object* v___x_125_; 
lean_dec(v_h__3_122_);
lean_dec(v_h__2_121_);
v_it_123_ = lean_ctor_get(v_x_119_, 0);
lean_inc(v_it_123_);
v_out_124_ = lean_ctor_get(v_x_119_, 1);
lean_inc(v_out_124_);
lean_dec_ref_known(v_x_119_, 2);
v___x_125_ = lean_apply_3(v_h__1_120_, v_it_123_, v_out_124_, lean_box(0));
return v___x_125_;
}
case 1:
{
lean_object* v_it_126_; lean_object* v___x_127_; 
lean_dec(v_h__3_122_);
lean_dec(v_h__1_120_);
v_it_126_ = lean_ctor_get(v_x_119_, 0);
lean_inc(v_it_126_);
lean_dec_ref_known(v_x_119_, 1);
v___x_127_ = lean_apply_2(v_h__2_121_, v_it_126_, lean_box(0));
return v___x_127_;
}
default: 
{
lean_object* v___x_128_; 
lean_dec(v_h__2_121_);
lean_dec(v_h__1_120_);
v___x_128_ = lean_apply_1(v_h__3_122_, lean_box(0));
return v___x_128_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter(lean_object* v_00_u03b1_129_, lean_object* v_00_u03b2_130_, lean_object* v_m_131_, lean_object* v_inst_132_, lean_object* v_it_133_, lean_object* v_motive_134_, lean_object* v_x_135_, lean_object* v_h__1_136_, lean_object* v_h__2_137_, lean_object* v_h__3_138_){
_start:
{
switch(lean_obj_tag(v_x_135_))
{
case 0:
{
lean_object* v_it_139_; lean_object* v_out_140_; lean_object* v___x_141_; 
lean_dec(v_h__3_138_);
lean_dec(v_h__2_137_);
v_it_139_ = lean_ctor_get(v_x_135_, 0);
lean_inc(v_it_139_);
v_out_140_ = lean_ctor_get(v_x_135_, 1);
lean_inc(v_out_140_);
lean_dec_ref_known(v_x_135_, 2);
v___x_141_ = lean_apply_3(v_h__1_136_, v_it_139_, v_out_140_, lean_box(0));
return v___x_141_;
}
case 1:
{
lean_object* v_it_142_; lean_object* v___x_143_; 
lean_dec(v_h__3_138_);
lean_dec(v_h__1_136_);
v_it_142_ = lean_ctor_get(v_x_135_, 0);
lean_inc(v_it_142_);
lean_dec_ref_known(v_x_135_, 1);
v___x_143_ = lean_apply_2(v_h__2_137_, v_it_142_, lean_box(0));
return v___x_143_;
}
default: 
{
lean_object* v___x_144_; 
lean_dec(v_h__2_137_);
lean_dec(v_h__1_136_);
v___x_144_ = lean_apply_1(v_h__3_138_, lean_box(0));
return v___x_144_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter___boxed(lean_object* v_00_u03b1_145_, lean_object* v_00_u03b2_146_, lean_object* v_m_147_, lean_object* v_inst_148_, lean_object* v_it_149_, lean_object* v_motive_150_, lean_object* v_x_151_, lean_object* v_h__1_152_, lean_object* v_h__2_153_, lean_object* v_h__3_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapWithPostcondition_match__3_splitter(v_00_u03b1_145_, v_00_u03b2_146_, v_m_147_, v_inst_148_, v_it_149_, v_motive_150_, v_x_151_, v_h__1_152_, v_h__2_153_, v_h__3_154_);
lean_dec(v_it_149_);
lean_dec(v_inst_148_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMap_match__1_splitter___redArg(lean_object* v_x_156_, lean_object* v_h__1_157_, lean_object* v_h__2_158_){
_start:
{
if (lean_obj_tag(v_x_156_) == 0)
{
lean_object* v___x_159_; 
lean_dec(v_h__2_158_);
v___x_159_ = lean_apply_1(v_h__1_157_, lean_box(0));
return v___x_159_;
}
else
{
lean_object* v_val_160_; lean_object* v___x_161_; 
lean_dec(v_h__1_157_);
v_val_160_ = lean_ctor_get(v_x_156_, 0);
lean_inc(v_val_160_);
lean_dec_ref_known(v_x_156_, 1);
v___x_161_ = lean_apply_2(v_h__2_158_, v_val_160_, lean_box(0));
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMap_match__1_splitter(lean_object* v_00_u03b2_x27_162_, lean_object* v_motive_163_, lean_object* v_x_164_, lean_object* v_h__1_165_, lean_object* v_h__2_166_){
_start:
{
if (lean_obj_tag(v_x_164_) == 0)
{
lean_object* v___x_167_; 
lean_dec(v_h__2_166_);
v___x_167_ = lean_apply_1(v_h__1_165_, lean_box(0));
return v___x_167_;
}
else
{
lean_object* v_val_168_; lean_object* v___x_169_; 
lean_dec(v_h__1_165_);
v_val_168_ = lean_ctor_get(v_x_164_, 0);
lean_inc(v_val_168_);
lean_dec_ref_known(v_x_164_, 1);
v___x_169_ = lean_apply_2(v_h__2_166_, v_val_168_, lean_box(0));
return v___x_169_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_subtypeCasesOn_x27___redArg(lean_object* v_t_170_, lean_object* v_mk_171_){
_start:
{
lean_object* v___x_172_; 
v___x_172_ = lean_apply_2(v_mk_171_, v_t_170_, lean_box(0));
return v___x_172_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_subtypeCasesOn_x27(lean_object* v_00_u03b1_173_, lean_object* v_p_174_, lean_object* v_motive_175_, lean_object* v_t_176_, lean_object* v_mk_177_){
_start:
{
lean_object* v___x_178_; 
v___x_178_ = lean_apply_2(v_mk_177_, v_t_176_, lean_box(0));
return v___x_178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27___redArg(lean_object* v_t_179_, lean_object* v_n_180_, lean_object* v_s_181_){
_start:
{
if (lean_obj_tag(v_t_179_) == 0)
{
lean_object* v___x_182_; 
lean_dec(v_s_181_);
v___x_182_ = lean_apply_1(v_n_180_, lean_box(0));
return v___x_182_;
}
else
{
lean_object* v_val_183_; lean_object* v___x_184_; 
lean_dec(v_n_180_);
v_val_183_ = lean_ctor_get(v_t_179_, 0);
lean_inc(v_val_183_);
lean_dec_ref_known(v_t_179_, 1);
v___x_184_ = lean_apply_2(v_s_181_, v_val_183_, lean_box(0));
return v___x_184_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27(lean_object* v_00_u03b1_185_, lean_object* v_t_186_, lean_object* v_00_u03b2_187_, lean_object* v_n_188_, lean_object* v_s_189_){
_start:
{
lean_object* v___x_190_; 
v___x_190_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27___redArg(v_t_186_, v_n_188_, v_s_189_);
return v___x_190_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27_match__1_splitter___redArg(lean_object* v_t_191_, lean_object* v_n_192_, lean_object* v_s_193_, lean_object* v_h__1_194_, lean_object* v_h__2_195_){
_start:
{
if (lean_obj_tag(v_t_191_) == 0)
{
lean_object* v___x_196_; 
lean_dec(v_h__1_194_);
v___x_196_ = lean_apply_2(v_h__2_195_, v_n_192_, v_s_193_);
return v___x_196_;
}
else
{
lean_object* v_val_197_; lean_object* v___x_198_; 
lean_dec(v_h__2_195_);
v_val_197_ = lean_ctor_get(v_t_191_, 0);
lean_inc(v_val_197_);
lean_dec_ref_known(v_t_191_, 1);
v___x_198_ = lean_apply_3(v_h__1_194_, v_val_197_, v_n_192_, v_s_193_);
return v___x_198_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_Internal_optionPelim_x27_match__1_splitter(lean_object* v_00_u03b1_199_, lean_object* v_00_u03b2_200_, lean_object* v_motive_201_, lean_object* v_t_202_, lean_object* v_n_203_, lean_object* v_s_204_, lean_object* v_h__1_205_, lean_object* v_h__2_206_){
_start:
{
if (lean_obj_tag(v_t_202_) == 0)
{
lean_object* v___x_207_; 
lean_dec(v_h__1_205_);
v___x_207_ = lean_apply_2(v_h__2_206_, v_n_203_, v_s_204_);
return v___x_207_;
}
else
{
lean_object* v_val_208_; lean_object* v___x_209_; 
lean_dec(v_h__2_206_);
v_val_208_ = lean_ctor_get(v_t_202_, 0);
lean_inc(v_val_208_);
lean_dec_ref_known(v_t_202_, 1);
v___x_209_ = lean_apply_3(v_h__1_205_, v_val_208_, v_n_203_, v_s_204_);
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter___redArg(lean_object* v_____do__lift_210_, lean_object* v_h__1_211_, lean_object* v_h__2_212_){
_start:
{
if (lean_obj_tag(v_____do__lift_210_) == 0)
{
lean_object* v___x_213_; 
lean_dec(v_h__2_212_);
v___x_213_ = lean_apply_1(v_h__1_211_, lean_box(0));
return v___x_213_;
}
else
{
lean_object* v_val_214_; lean_object* v___x_215_; 
lean_dec(v_h__1_211_);
v_val_214_ = lean_ctor_get(v_____do__lift_210_, 0);
lean_inc(v_val_214_);
lean_dec_ref_known(v_____do__lift_210_, 1);
v___x_215_ = lean_apply_2(v_h__2_212_, v_val_214_, lean_box(0));
return v___x_215_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter(lean_object* v_00_u03b2_216_, lean_object* v_00_u03b2_x27_217_, lean_object* v_n_218_, lean_object* v_f_219_, lean_object* v_inst_220_, lean_object* v_out_221_, lean_object* v_motive_222_, lean_object* v_____do__lift_223_, lean_object* v_h__1_224_, lean_object* v_h__2_225_){
_start:
{
if (lean_obj_tag(v_____do__lift_223_) == 0)
{
lean_object* v___x_226_; 
lean_dec(v_h__2_225_);
v___x_226_ = lean_apply_1(v_h__1_224_, lean_box(0));
return v___x_226_;
}
else
{
lean_object* v_val_227_; lean_object* v___x_228_; 
lean_dec(v_h__1_224_);
v_val_227_ = lean_ctor_get(v_____do__lift_223_, 0);
lean_inc(v_val_227_);
lean_dec_ref_known(v_____do__lift_223_, 1);
v___x_228_ = lean_apply_2(v_h__2_225_, v_val_227_, lean_box(0));
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter___boxed(lean_object* v_00_u03b2_229_, lean_object* v_00_u03b2_x27_230_, lean_object* v_n_231_, lean_object* v_f_232_, lean_object* v_inst_233_, lean_object* v_out_234_, lean_object* v_motive_235_, lean_object* v_____do__lift_236_, lean_object* v_h__1_237_, lean_object* v_h__2_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_step__filterMapM_match__1_splitter(v_00_u03b2_229_, v_00_u03b2_x27_230_, v_n_231_, v_f_232_, v_inst_233_, v_out_234_, v_motive_235_, v_____do__lift_236_, v_h__1_237_, v_h__2_238_);
lean_dec(v_out_234_);
lean_dec(v_inst_233_);
lean_dec(v_f_232_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_toList__filterMapWithPostcondition__filterMapWithPostcondition_match__1_splitter___redArg(lean_object* v_____do__lift_240_, lean_object* v_h__1_241_, lean_object* v_h__2_242_){
_start:
{
if (lean_obj_tag(v_____do__lift_240_) == 0)
{
lean_object* v___x_243_; lean_object* v___x_244_; 
lean_dec(v_h__2_242_);
v___x_243_ = lean_box(0);
v___x_244_ = lean_apply_1(v_h__1_241_, v___x_243_);
return v___x_244_;
}
else
{
lean_object* v_val_245_; lean_object* v___x_246_; 
lean_dec(v_h__1_241_);
v_val_245_ = lean_ctor_get(v_____do__lift_240_, 0);
lean_inc(v_val_245_);
lean_dec_ref_known(v_____do__lift_240_, 1);
v___x_246_ = lean_apply_1(v_h__2_242_, v_val_245_);
return v___x_246_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_toList__filterMapWithPostcondition__filterMapWithPostcondition_match__1_splitter(lean_object* v_00_u03b3_247_, lean_object* v_motive_248_, lean_object* v_____do__lift_249_, lean_object* v_h__1_250_, lean_object* v_h__2_251_){
_start:
{
if (lean_obj_tag(v_____do__lift_249_) == 0)
{
lean_object* v___x_252_; lean_object* v___x_253_; 
lean_dec(v_h__2_251_);
v___x_252_ = lean_box(0);
v___x_253_ = lean_apply_1(v_h__1_250_, v___x_252_);
return v___x_253_;
}
else
{
lean_object* v_val_254_; lean_object* v___x_255_; 
lean_dec(v_h__1_250_);
v_val_254_ = lean_ctor_get(v_____do__lift_249_, 0);
lean_inc(v_val_254_);
lean_dec_ref_known(v_____do__lift_249_, 1);
v___x_255_ = lean_apply_1(v_h__2_251_, v_val_254_);
return v___x_255_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__List_filterMap_match__1_splitter___redArg(lean_object* v_x_256_, lean_object* v_h__1_257_, lean_object* v_h__2_258_){
_start:
{
if (lean_obj_tag(v_x_256_) == 0)
{
lean_object* v___x_259_; lean_object* v___x_260_; 
lean_dec(v_h__2_258_);
v___x_259_ = lean_box(0);
v___x_260_ = lean_apply_1(v_h__1_257_, v___x_259_);
return v___x_260_;
}
else
{
lean_object* v_val_261_; lean_object* v___x_262_; 
lean_dec(v_h__1_257_);
v_val_261_ = lean_ctor_get(v_x_256_, 0);
lean_inc(v_val_261_);
lean_dec_ref_known(v_x_256_, 1);
v___x_262_ = lean_apply_1(v_h__2_258_, v_val_261_);
return v___x_262_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__List_filterMap_match__1_splitter(lean_object* v_00_u03b2_263_, lean_object* v_motive_264_, lean_object* v_x_265_, lean_object* v_h__1_266_, lean_object* v_h__2_267_){
_start:
{
if (lean_obj_tag(v_x_265_) == 0)
{
lean_object* v___x_268_; lean_object* v___x_269_; 
lean_dec(v_h__2_267_);
v___x_268_ = lean_box(0);
v___x_269_ = lean_apply_1(v_h__1_266_, v___x_268_);
return v___x_269_;
}
else
{
lean_object* v_val_270_; lean_object* v___x_271_; 
lean_dec(v_h__1_266_);
v_val_270_ = lean_ctor_get(v_x_265_, 0);
lean_inc(v_val_270_);
lean_dec_ref_known(v_x_265_, 1);
v___x_271_ = lean_apply_1(v_h__2_267_, v_val_270_);
return v___x_271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___redArg(lean_object* v_x_272_, lean_object* v_h__1_273_, lean_object* v_h__2_274_, lean_object* v_h__3_275_){
_start:
{
switch(lean_obj_tag(v_x_272_))
{
case 0:
{
lean_object* v_it_276_; lean_object* v_out_277_; lean_object* v___x_278_; 
lean_dec(v_h__3_275_);
lean_dec(v_h__2_274_);
v_it_276_ = lean_ctor_get(v_x_272_, 0);
lean_inc(v_it_276_);
v_out_277_ = lean_ctor_get(v_x_272_, 1);
lean_inc(v_out_277_);
lean_dec_ref_known(v_x_272_, 2);
v___x_278_ = lean_apply_3(v_h__1_273_, v_it_276_, v_out_277_, lean_box(0));
return v___x_278_;
}
case 1:
{
lean_object* v_it_279_; lean_object* v___x_280_; 
lean_dec(v_h__3_275_);
lean_dec(v_h__1_273_);
v_it_279_ = lean_ctor_get(v_x_272_, 0);
lean_inc(v_it_279_);
lean_dec_ref_known(v_x_272_, 1);
v___x_280_ = lean_apply_2(v_h__2_274_, v_it_279_, lean_box(0));
return v___x_280_;
}
default: 
{
lean_object* v___x_281_; 
lean_dec(v_h__2_274_);
lean_dec(v_h__1_273_);
v___x_281_ = lean_apply_1(v_h__3_275_, lean_box(0));
return v___x_281_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter(lean_object* v_00_u03b1_282_, lean_object* v_00_u03b2_283_, lean_object* v_m_284_, lean_object* v_inst_285_, lean_object* v_it_286_, lean_object* v_motive_287_, lean_object* v_x_288_, lean_object* v_h__1_289_, lean_object* v_h__2_290_, lean_object* v_h__3_291_){
_start:
{
switch(lean_obj_tag(v_x_288_))
{
case 0:
{
lean_object* v_it_292_; lean_object* v_out_293_; lean_object* v___x_294_; 
lean_dec(v_h__3_291_);
lean_dec(v_h__2_290_);
v_it_292_ = lean_ctor_get(v_x_288_, 0);
lean_inc(v_it_292_);
v_out_293_ = lean_ctor_get(v_x_288_, 1);
lean_inc(v_out_293_);
lean_dec_ref_known(v_x_288_, 2);
v___x_294_ = lean_apply_3(v_h__1_289_, v_it_292_, v_out_293_, lean_box(0));
return v___x_294_;
}
case 1:
{
lean_object* v_it_295_; lean_object* v___x_296_; 
lean_dec(v_h__3_291_);
lean_dec(v_h__1_289_);
v_it_295_ = lean_ctor_get(v_x_288_, 0);
lean_inc(v_it_295_);
lean_dec_ref_known(v_x_288_, 1);
v___x_296_ = lean_apply_2(v_h__2_290_, v_it_295_, lean_box(0));
return v___x_296_;
}
default: 
{
lean_object* v___x_297_; 
lean_dec(v_h__2_290_);
lean_dec(v_h__1_289_);
v___x_297_ = lean_apply_1(v_h__3_291_, lean_box(0));
return v___x_297_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter___boxed(lean_object* v_00_u03b1_298_, lean_object* v_00_u03b2_299_, lean_object* v_m_300_, lean_object* v_inst_301_, lean_object* v_it_302_, lean_object* v_motive_303_, lean_object* v_x_304_, lean_object* v_h__1_305_, lean_object* v_h__2_306_, lean_object* v_h__3_307_){
_start:
{
lean_object* v_res_308_; 
v_res_308_ = l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_DefaultConsumers_forIn_x27__eq__match__step_match__3_splitter(v_00_u03b1_298_, v_00_u03b2_299_, v_m_300_, v_inst_301_, v_it_302_, v_motive_303_, v_x_304_, v_h__1_305_, v_h__2_306_, v_h__3_307_);
lean_dec(v_it_302_);
lean_dec(v_inst_301_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn_x27__eq__match__step_match__1_splitter___redArg(lean_object* v_____do__lift_309_, lean_object* v_h__1_310_, lean_object* v_h__2_311_){
_start:
{
if (lean_obj_tag(v_____do__lift_309_) == 0)
{
lean_object* v_a_312_; lean_object* v___x_313_; 
lean_dec(v_h__1_310_);
v_a_312_ = lean_ctor_get(v_____do__lift_309_, 0);
lean_inc(v_a_312_);
lean_dec_ref_known(v_____do__lift_309_, 1);
v___x_313_ = lean_apply_1(v_h__2_311_, v_a_312_);
return v___x_313_;
}
else
{
lean_object* v_a_314_; lean_object* v___x_315_; 
lean_dec(v_h__2_311_);
v_a_314_ = lean_ctor_get(v_____do__lift_309_, 0);
lean_inc(v_a_314_);
lean_dec_ref_known(v_____do__lift_309_, 1);
v___x_315_ = lean_apply_1(v_h__1_310_, v_a_314_);
return v___x_315_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn_x27__eq__match__step_match__1_splitter(lean_object* v_00_u03b3_316_, lean_object* v_motive_317_, lean_object* v_____do__lift_318_, lean_object* v_h__1_319_, lean_object* v_h__2_320_){
_start:
{
if (lean_obj_tag(v_____do__lift_318_) == 0)
{
lean_object* v_a_321_; lean_object* v___x_322_; 
lean_dec(v_h__1_319_);
v_a_321_ = lean_ctor_get(v_____do__lift_318_, 0);
lean_inc(v_a_321_);
lean_dec_ref_known(v_____do__lift_318_, 1);
v___x_322_ = lean_apply_1(v_h__2_320_, v_a_321_);
return v___x_322_;
}
else
{
lean_object* v_a_323_; lean_object* v___x_324_; 
lean_dec(v_h__2_320_);
v_a_323_ = lean_ctor_get(v_____do__lift_318_, 0);
lean_inc(v_a_323_);
lean_dec_ref_known(v_____do__lift_318_, 1);
v___x_324_ = lean_apply_1(v_h__1_319_, v_a_323_);
return v___x_324_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_foldM__filterMapWithPostcondition_match__1_splitter___redArg(lean_object* v_____x_325_, lean_object* v_h__1_326_, lean_object* v_h__2_327_){
_start:
{
if (lean_obj_tag(v_____x_325_) == 0)
{
lean_object* v___x_328_; 
lean_dec(v_h__1_326_);
v___x_328_ = lean_apply_2(v_h__2_327_, v_____x_325_, lean_box(0));
return v___x_328_;
}
else
{
lean_object* v_val_329_; lean_object* v___x_330_; 
lean_dec(v_h__2_327_);
v_val_329_ = lean_ctor_get(v_____x_325_, 0);
lean_inc(v_val_329_);
lean_dec_ref_known(v_____x_325_, 1);
v___x_330_ = lean_apply_1(v_h__1_326_, v_val_329_);
return v___x_330_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_foldM__filterMapWithPostcondition_match__1_splitter(lean_object* v_00_u03b3_331_, lean_object* v_motive_332_, lean_object* v_____x_333_, lean_object* v_h__1_334_, lean_object* v_h__2_335_){
_start:
{
if (lean_obj_tag(v_____x_333_) == 0)
{
lean_object* v___x_336_; 
lean_dec(v_h__1_334_);
v___x_336_ = lean_apply_2(v_h__2_335_, v_____x_333_, lean_box(0));
return v___x_336_;
}
else
{
lean_object* v_val_337_; lean_object* v___x_338_; 
lean_dec(v_h__2_335_);
v_val_337_ = lean_ctor_get(v_____x_333_, 0);
lean_inc(v_val_337_);
lean_dec_ref_known(v_____x_333_, 1);
v___x_338_ = lean_apply_1(v_h__1_334_, v_val_337_);
return v___x_338_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn__filterMapWithPostcondition_match__1_splitter___redArg(lean_object* v_____do__lift_339_, lean_object* v_h__1_340_, lean_object* v_h__2_341_){
_start:
{
if (lean_obj_tag(v_____do__lift_339_) == 0)
{
lean_object* v___x_342_; lean_object* v___x_343_; 
lean_dec(v_h__1_340_);
v___x_342_ = lean_box(0);
v___x_343_ = lean_apply_1(v_h__2_341_, v___x_342_);
return v___x_343_;
}
else
{
lean_object* v_val_344_; lean_object* v___x_345_; 
lean_dec(v_h__2_341_);
v_val_344_ = lean_ctor_get(v_____do__lift_339_, 0);
lean_inc(v_val_344_);
lean_dec_ref_known(v_____do__lift_339_, 1);
v___x_345_ = lean_apply_1(v_h__1_340_, v_val_344_);
return v___x_345_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap_0__Std_IterM_forIn__filterMapWithPostcondition_match__1_splitter(lean_object* v_00_u03b2_u2082_346_, lean_object* v_motive_347_, lean_object* v_____do__lift_348_, lean_object* v_h__1_349_, lean_object* v_h__2_350_){
_start:
{
if (lean_obj_tag(v_____do__lift_348_) == 0)
{
lean_object* v___x_351_; lean_object* v___x_352_; 
lean_dec(v_h__1_349_);
v___x_351_ = lean_box(0);
v___x_352_ = lean_apply_1(v_h__2_350_, v___x_351_);
return v___x_352_;
}
else
{
lean_object* v_val_353_; lean_object* v___x_354_; 
lean_dec(v_h__2_350_);
v_val_353_ = lean_ctor_get(v_____do__lift_348_, 0);
lean_inc(v_val_353_);
lean_dec_ref_known(v_____do__lift_348_, 1);
v___x_354_ = lean_apply_1(v_h__1_349_, v_val_353_);
return v___x_354_;
}
}
}
lean_object* runtime_initialize_Init_Data_Iterators_Combinators_Monadic_FilterMap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Iterators_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Iterators_Combinators_Monadic_FilterMap(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Array_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_List_Control(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Collect(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Iterators_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Array_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Control(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Collect(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic_Loop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Monadic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Iterators_Lemmas_Combinators_Monadic_FilterMap(builtin);
}
#ifdef __cplusplus
}
#endif
