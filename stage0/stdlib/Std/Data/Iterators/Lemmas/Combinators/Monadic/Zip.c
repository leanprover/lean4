// Lean compiler output
// Module: Std.Data.Iterators.Lemmas.Combinators.Monadic.Zip
// Imports: public import Std.Data.Iterators.Combinators.Monadic.Zip public import Init.Data.Iterators.Lemmas.Consumers.Monadic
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
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_h__1_2_, lean_object* v_h__2_3_, lean_object* v_h__3_4_){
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
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter(lean_object* v_m_11_, lean_object* v_00_u03b1_u2081_12_, lean_object* v_00_u03b2_u2081_13_, lean_object* v_inst_14_, lean_object* v_00_u03b1_u2082_15_, lean_object* v_00_u03b2_u2082_16_, lean_object* v_it_17_, lean_object* v_motive_18_, lean_object* v_x_19_, lean_object* v_h__1_20_, lean_object* v_h__2_21_, lean_object* v_h__3_22_){
_start:
{
switch(lean_obj_tag(v_x_19_))
{
case 0:
{
lean_object* v_it_23_; lean_object* v_out_24_; lean_object* v___x_25_; 
lean_dec(v_h__3_22_);
lean_dec(v_h__2_21_);
v_it_23_ = lean_ctor_get(v_x_19_, 0);
lean_inc(v_it_23_);
v_out_24_ = lean_ctor_get(v_x_19_, 1);
lean_inc(v_out_24_);
lean_dec_ref_known(v_x_19_, 2);
v___x_25_ = lean_apply_3(v_h__1_20_, v_it_23_, v_out_24_, lean_box(0));
return v___x_25_;
}
case 1:
{
lean_object* v_it_26_; lean_object* v___x_27_; 
lean_dec(v_h__3_22_);
lean_dec(v_h__1_20_);
v_it_26_ = lean_ctor_get(v_x_19_, 0);
lean_inc(v_it_26_);
lean_dec_ref_known(v_x_19_, 1);
v___x_27_ = lean_apply_2(v_h__2_21_, v_it_26_, lean_box(0));
return v___x_27_;
}
default: 
{
lean_object* v___x_28_; 
lean_dec(v_h__2_21_);
lean_dec(v_h__1_20_);
v___x_28_ = lean_apply_1(v_h__3_22_, lean_box(0));
return v___x_28_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter___boxed(lean_object* v_m_29_, lean_object* v_00_u03b1_u2081_30_, lean_object* v_00_u03b2_u2081_31_, lean_object* v_inst_32_, lean_object* v_00_u03b1_u2082_33_, lean_object* v_00_u03b2_u2082_34_, lean_object* v_it_35_, lean_object* v_motive_36_, lean_object* v_x_37_, lean_object* v_h__1_38_, lean_object* v_h__2_39_, lean_object* v_h__3_40_){
_start:
{
lean_object* v_res_41_; 
v_res_41_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__1_splitter(v_m_29_, v_00_u03b1_u2081_30_, v_00_u03b2_u2081_31_, v_inst_32_, v_00_u03b1_u2082_33_, v_00_u03b2_u2082_34_, v_it_35_, v_motive_36_, v_x_37_, v_h__1_38_, v_h__2_39_, v_h__3_40_);
lean_dec_ref(v_it_35_);
lean_dec(v_inst_32_);
return v_res_41_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter___redArg(lean_object* v_x_42_, lean_object* v_h__1_43_, lean_object* v_h__2_44_, lean_object* v_h__3_45_){
_start:
{
switch(lean_obj_tag(v_x_42_))
{
case 0:
{
lean_object* v_it_46_; lean_object* v_out_47_; lean_object* v___x_48_; 
lean_dec(v_h__3_45_);
lean_dec(v_h__2_44_);
v_it_46_ = lean_ctor_get(v_x_42_, 0);
lean_inc(v_it_46_);
v_out_47_ = lean_ctor_get(v_x_42_, 1);
lean_inc(v_out_47_);
lean_dec_ref_known(v_x_42_, 2);
v___x_48_ = lean_apply_3(v_h__1_43_, v_it_46_, v_out_47_, lean_box(0));
return v___x_48_;
}
case 1:
{
lean_object* v_it_49_; lean_object* v___x_50_; 
lean_dec(v_h__3_45_);
lean_dec(v_h__1_43_);
v_it_49_ = lean_ctor_get(v_x_42_, 0);
lean_inc(v_it_49_);
lean_dec_ref_known(v_x_42_, 1);
v___x_50_ = lean_apply_2(v_h__2_44_, v_it_49_, lean_box(0));
return v___x_50_;
}
default: 
{
lean_object* v___x_51_; 
lean_dec(v_h__2_44_);
lean_dec(v_h__1_43_);
v___x_51_ = lean_apply_1(v_h__3_45_, lean_box(0));
return v___x_51_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter(lean_object* v_m_52_, lean_object* v_00_u03b1_u2081_53_, lean_object* v_00_u03b2_u2081_54_, lean_object* v_inst_55_, lean_object* v_00_u03b1_u2082_56_, lean_object* v_00_u03b2_u2082_57_, lean_object* v_inst_58_, lean_object* v_it_59_, lean_object* v_motive_60_, lean_object* v_x_61_, lean_object* v_h__1_62_, lean_object* v_h__2_63_, lean_object* v_h__3_64_){
_start:
{
switch(lean_obj_tag(v_x_61_))
{
case 0:
{
lean_object* v_it_65_; lean_object* v_out_66_; lean_object* v___x_67_; 
lean_dec(v_h__3_64_);
lean_dec(v_h__2_63_);
v_it_65_ = lean_ctor_get(v_x_61_, 0);
lean_inc(v_it_65_);
v_out_66_ = lean_ctor_get(v_x_61_, 1);
lean_inc(v_out_66_);
lean_dec_ref_known(v_x_61_, 2);
v___x_67_ = lean_apply_3(v_h__1_62_, v_it_65_, v_out_66_, lean_box(0));
return v___x_67_;
}
case 1:
{
lean_object* v_it_68_; lean_object* v___x_69_; 
lean_dec(v_h__3_64_);
lean_dec(v_h__1_62_);
v_it_68_ = lean_ctor_get(v_x_61_, 0);
lean_inc(v_it_68_);
lean_dec_ref_known(v_x_61_, 1);
v___x_69_ = lean_apply_2(v_h__2_63_, v_it_68_, lean_box(0));
return v___x_69_;
}
default: 
{
lean_object* v___x_70_; 
lean_dec(v_h__2_63_);
lean_dec(v_h__1_62_);
v___x_70_ = lean_apply_1(v_h__3_64_, lean_box(0));
return v___x_70_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter___boxed(lean_object* v_m_71_, lean_object* v_00_u03b1_u2081_72_, lean_object* v_00_u03b2_u2081_73_, lean_object* v_inst_74_, lean_object* v_00_u03b1_u2082_75_, lean_object* v_00_u03b2_u2082_76_, lean_object* v_inst_77_, lean_object* v_it_78_, lean_object* v_motive_79_, lean_object* v_x_80_, lean_object* v_h__1_81_, lean_object* v_h__2_82_, lean_object* v_h__3_83_){
_start:
{
lean_object* v_res_84_; 
v_res_84_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__3_splitter(v_m_71_, v_00_u03b1_u2081_72_, v_00_u03b2_u2081_73_, v_inst_74_, v_00_u03b1_u2082_75_, v_00_u03b2_u2082_76_, v_inst_77_, v_it_78_, v_motive_79_, v_x_80_, v_h__1_81_, v_h__2_82_, v_h__3_83_);
lean_dec_ref(v_it_78_);
lean_dec(v_inst_77_);
lean_dec(v_inst_74_);
return v_res_84_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___redArg(lean_object* v_x_85_, lean_object* v_h__1_86_, lean_object* v_h__2_87_, lean_object* v_h__3_88_){
_start:
{
switch(lean_obj_tag(v_x_85_))
{
case 0:
{
lean_object* v_it_89_; lean_object* v_out_90_; lean_object* v___x_91_; 
lean_dec(v_h__3_88_);
lean_dec(v_h__2_87_);
v_it_89_ = lean_ctor_get(v_x_85_, 0);
lean_inc(v_it_89_);
v_out_90_ = lean_ctor_get(v_x_85_, 1);
lean_inc(v_out_90_);
lean_dec_ref_known(v_x_85_, 2);
v___x_91_ = lean_apply_3(v_h__1_86_, v_it_89_, v_out_90_, lean_box(0));
return v___x_91_;
}
case 1:
{
lean_object* v_it_92_; lean_object* v___x_93_; 
lean_dec(v_h__3_88_);
lean_dec(v_h__1_86_);
v_it_92_ = lean_ctor_get(v_x_85_, 0);
lean_inc(v_it_92_);
lean_dec_ref_known(v_x_85_, 1);
v___x_93_ = lean_apply_2(v_h__2_87_, v_it_92_, lean_box(0));
return v___x_93_;
}
default: 
{
lean_object* v___x_94_; 
lean_dec(v_h__2_87_);
lean_dec(v_h__1_86_);
v___x_94_ = lean_apply_1(v_h__3_88_, lean_box(0));
return v___x_94_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter(lean_object* v_00_u03b1_u2081_95_, lean_object* v_00_u03b2_u2081_96_, lean_object* v_m_97_, lean_object* v_inst_98_, lean_object* v_it_u2081_99_, lean_object* v_motive_100_, lean_object* v_x_101_, lean_object* v_h__1_102_, lean_object* v_h__2_103_, lean_object* v_h__3_104_){
_start:
{
switch(lean_obj_tag(v_x_101_))
{
case 0:
{
lean_object* v_it_105_; lean_object* v_out_106_; lean_object* v___x_107_; 
lean_dec(v_h__3_104_);
lean_dec(v_h__2_103_);
v_it_105_ = lean_ctor_get(v_x_101_, 0);
lean_inc(v_it_105_);
v_out_106_ = lean_ctor_get(v_x_101_, 1);
lean_inc(v_out_106_);
lean_dec_ref_known(v_x_101_, 2);
v___x_107_ = lean_apply_3(v_h__1_102_, v_it_105_, v_out_106_, lean_box(0));
return v___x_107_;
}
case 1:
{
lean_object* v_it_108_; lean_object* v___x_109_; 
lean_dec(v_h__3_104_);
lean_dec(v_h__1_102_);
v_it_108_ = lean_ctor_get(v_x_101_, 0);
lean_inc(v_it_108_);
lean_dec_ref_known(v_x_101_, 1);
v___x_109_ = lean_apply_2(v_h__2_103_, v_it_108_, lean_box(0));
return v___x_109_;
}
default: 
{
lean_object* v___x_110_; 
lean_dec(v_h__2_103_);
lean_dec(v_h__1_102_);
v___x_110_ = lean_apply_1(v_h__3_104_, lean_box(0));
return v___x_110_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter___boxed(lean_object* v_00_u03b1_u2081_111_, lean_object* v_00_u03b2_u2081_112_, lean_object* v_m_113_, lean_object* v_inst_114_, lean_object* v_it_u2081_115_, lean_object* v_motive_116_, lean_object* v_x_117_, lean_object* v_h__1_118_, lean_object* v_h__2_119_, lean_object* v_h__3_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_IterM_step__intermediateZip_match__1_splitter(v_00_u03b1_u2081_111_, v_00_u03b2_u2081_112_, v_m_113_, v_inst_114_, v_it_u2081_115_, v_motive_116_, v_x_117_, v_h__1_118_, v_h__2_119_, v_h__3_120_);
lean_dec(v_it_u2081_115_);
lean_dec(v_inst_114_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter___redArg(lean_object* v_x_122_, lean_object* v_h__1_123_, lean_object* v_h__2_124_){
_start:
{
if (lean_obj_tag(v_x_122_) == 0)
{
lean_object* v___x_125_; 
lean_dec(v_h__2_124_);
v___x_125_ = lean_apply_1(v_h__1_123_, lean_box(0));
return v___x_125_;
}
else
{
lean_object* v_val_126_; lean_object* v___x_127_; 
lean_dec(v_h__1_123_);
v_val_126_ = lean_ctor_get(v_x_122_, 0);
lean_inc(v_val_126_);
lean_dec_ref_known(v_x_122_, 1);
v___x_127_ = lean_apply_2(v_h__2_124_, v_val_126_, lean_box(0));
return v___x_127_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter(lean_object* v_m_128_, lean_object* v_00_u03b1_u2081_129_, lean_object* v_00_u03b2_u2081_130_, lean_object* v_inst_131_, lean_object* v_motive_132_, lean_object* v_x_133_, lean_object* v_h__1_134_, lean_object* v_h__2_135_){
_start:
{
if (lean_obj_tag(v_x_133_) == 0)
{
lean_object* v___x_136_; 
lean_dec(v_h__2_135_);
v___x_136_ = lean_apply_1(v_h__1_134_, lean_box(0));
return v___x_136_;
}
else
{
lean_object* v_val_137_; lean_object* v___x_138_; 
lean_dec(v_h__1_134_);
v_val_137_ = lean_ctor_get(v_x_133_, 0);
lean_inc(v_val_137_);
lean_dec_ref_known(v_x_133_, 1);
v___x_138_ = lean_apply_2(v_h__2_135_, v_val_137_, lean_box(0));
return v___x_138_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter___boxed(lean_object* v_m_139_, lean_object* v_00_u03b1_u2081_140_, lean_object* v_00_u03b2_u2081_141_, lean_object* v_inst_142_, lean_object* v_motive_143_, lean_object* v_x_144_, lean_object* v_h__1_145_, lean_object* v_h__2_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l___private_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip_0__Std_Iterators_Types_Zip_instIterator_match__5_splitter(v_m_139_, v_00_u03b1_u2081_140_, v_00_u03b2_u2081_141_, v_inst_142_, v_motive_143_, v_x_144_, v_h__1_145_, v_h__2_146_);
lean_dec(v_inst_142_);
return v_res_147_;
}
}
lean_object* runtime_initialize_Std_Data_Iterators_Combinators_Monadic_Zip(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Data_Iterators_Combinators_Monadic_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Data_Iterators_Combinators_Monadic_Zip(uint8_t builtin);
lean_object* initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Data_Iterators_Combinators_Monadic_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Iterators_Lemmas_Consumers_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Data_Iterators_Lemmas_Combinators_Monadic_Zip(builtin);
}
#ifdef __cplusplus
}
#endif
