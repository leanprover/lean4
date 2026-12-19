// Lean compiler output
// Module: Init.Data.List.Sublist
// Imports: public import Init.BinderPredicates public import Init.Ext public import Init.PropLemmas import Init.Data.Bool import Init.Data.List.Lemmas import Init.Data.List.TakeDrop import Init.TacticsExtra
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
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isSuffixOf___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isInfixOf__internal___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isSublist___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_List_isPrefixOf___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isPrefixOf_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isPrefixOf_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_filterMap_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_filterMap_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isSublist_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isSublist_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableSublistOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableSublistOfDecidableEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableSublistOfDecidableEq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableSublistOfDecidableEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_dropLast_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_dropLast_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableIsPrefixOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableIsPrefixOfDecidableEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableIsPrefixOfDecidableEq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableIsPrefixOfDecidableEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableIsSuffixOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableIsSuffixOfDecidableEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableIsSuffixOfDecidableEq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableIsSuffixOfDecidableEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_getLast_x3f_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_getLast_x3f_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableIsInfixOfDecidableEq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableIsInfixOfDecidableEq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_instDecidableIsInfixOfDecidableEq(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_instDecidableIsInfixOfDecidableEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isPrefixOf_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_x_2_, lean_object* v_h__1_3_, lean_object* v_h__2_4_, lean_object* v_h__3_5_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v___x_6_; 
lean_dec(v_h__3_5_);
lean_dec(v_h__2_4_);
v___x_6_ = lean_apply_1(v_h__1_3_, v_x_2_);
return v___x_6_;
}
else
{
lean_dec(v_h__1_3_);
if (lean_obj_tag(v_x_2_) == 0)
{
lean_object* v___x_7_; 
lean_dec(v_h__3_5_);
v___x_7_ = lean_apply_2(v_h__2_4_, v_x_1_, lean_box(0));
return v___x_7_;
}
else
{
lean_object* v_head_8_; lean_object* v_tail_9_; lean_object* v_head_10_; lean_object* v_tail_11_; lean_object* v___x_12_; 
lean_dec(v_h__2_4_);
v_head_8_ = lean_ctor_get(v_x_1_, 0);
lean_inc(v_head_8_);
v_tail_9_ = lean_ctor_get(v_x_1_, 1);
lean_inc(v_tail_9_);
lean_dec_ref_known(v_x_1_, 2);
v_head_10_ = lean_ctor_get(v_x_2_, 0);
lean_inc(v_head_10_);
v_tail_11_ = lean_ctor_get(v_x_2_, 1);
lean_inc(v_tail_11_);
lean_dec_ref_known(v_x_2_, 2);
v___x_12_ = lean_apply_4(v_h__3_5_, v_head_8_, v_tail_9_, v_head_10_, v_tail_11_);
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isPrefixOf_match__1_splitter(lean_object* v_00_u03b1_13_, lean_object* v_motive_14_, lean_object* v_x_15_, lean_object* v_x_16_, lean_object* v_h__1_17_, lean_object* v_h__2_18_, lean_object* v_h__3_19_){
_start:
{
if (lean_obj_tag(v_x_15_) == 0)
{
lean_object* v___x_20_; 
lean_dec(v_h__3_19_);
lean_dec(v_h__2_18_);
v___x_20_ = lean_apply_1(v_h__1_17_, v_x_16_);
return v___x_20_;
}
else
{
lean_dec(v_h__1_17_);
if (lean_obj_tag(v_x_16_) == 0)
{
lean_object* v___x_21_; 
lean_dec(v_h__3_19_);
v___x_21_ = lean_apply_2(v_h__2_18_, v_x_15_, lean_box(0));
return v___x_21_;
}
else
{
lean_object* v_head_22_; lean_object* v_tail_23_; lean_object* v_head_24_; lean_object* v_tail_25_; lean_object* v___x_26_; 
lean_dec(v_h__2_18_);
v_head_22_ = lean_ctor_get(v_x_15_, 0);
lean_inc(v_head_22_);
v_tail_23_ = lean_ctor_get(v_x_15_, 1);
lean_inc(v_tail_23_);
lean_dec_ref_known(v_x_15_, 2);
v_head_24_ = lean_ctor_get(v_x_16_, 0);
lean_inc(v_head_24_);
v_tail_25_ = lean_ctor_get(v_x_16_, 1);
lean_inc(v_tail_25_);
lean_dec_ref_known(v_x_16_, 2);
v___x_26_ = lean_apply_4(v_h__3_19_, v_head_22_, v_tail_23_, v_head_24_, v_tail_25_);
return v___x_26_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_filterMap_match__1_splitter___redArg(lean_object* v_x_27_, lean_object* v_h__1_28_, lean_object* v_h__2_29_){
_start:
{
if (lean_obj_tag(v_x_27_) == 0)
{
lean_object* v___x_30_; lean_object* v___x_31_; 
lean_dec(v_h__2_29_);
v___x_30_ = lean_box(0);
v___x_31_ = lean_apply_1(v_h__1_28_, v___x_30_);
return v___x_31_;
}
else
{
lean_object* v_val_32_; lean_object* v___x_33_; 
lean_dec(v_h__1_28_);
v_val_32_ = lean_ctor_get(v_x_27_, 0);
lean_inc(v_val_32_);
lean_dec_ref_known(v_x_27_, 1);
v___x_33_ = lean_apply_1(v_h__2_29_, v_val_32_);
return v___x_33_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_filterMap_match__1_splitter(lean_object* v_00_u03b2_34_, lean_object* v_motive_35_, lean_object* v_x_36_, lean_object* v_h__1_37_, lean_object* v_h__2_38_){
_start:
{
if (lean_obj_tag(v_x_36_) == 0)
{
lean_object* v___x_39_; lean_object* v___x_40_; 
lean_dec(v_h__2_38_);
v___x_39_ = lean_box(0);
v___x_40_ = lean_apply_1(v_h__1_37_, v___x_39_);
return v___x_40_;
}
else
{
lean_object* v_val_41_; lean_object* v___x_42_; 
lean_dec(v_h__1_37_);
v_val_41_ = lean_ctor_get(v_x_36_, 0);
lean_inc(v_val_41_);
lean_dec_ref_known(v_x_36_, 1);
v___x_42_ = lean_apply_1(v_h__2_38_, v_val_41_);
return v___x_42_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___redArg(lean_object* v_x_43_, lean_object* v_x_44_, lean_object* v_h__1_45_, lean_object* v_h__2_46_){
_start:
{
lean_object* v_zero_47_; uint8_t v_isZero_48_; 
v_zero_47_ = lean_unsigned_to_nat(0u);
v_isZero_48_ = lean_nat_dec_eq(v_x_43_, v_zero_47_);
if (v_isZero_48_ == 1)
{
lean_object* v___x_49_; 
lean_dec(v_h__2_46_);
v___x_49_ = lean_apply_1(v_h__1_45_, v_x_44_);
return v___x_49_;
}
else
{
lean_object* v_one_50_; lean_object* v_n_51_; lean_object* v___x_52_; 
lean_dec(v_h__1_45_);
v_one_50_ = lean_unsigned_to_nat(1u);
v_n_51_ = lean_nat_sub(v_x_43_, v_one_50_);
v___x_52_ = lean_apply_2(v_h__2_46_, v_n_51_, v_x_44_);
return v___x_52_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___redArg___boxed(lean_object* v_x_53_, lean_object* v_x_54_, lean_object* v_h__1_55_, lean_object* v_h__2_56_){
_start:
{
lean_object* v_res_57_; 
v_res_57_ = l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___redArg(v_x_53_, v_x_54_, v_h__1_55_, v_h__2_56_);
lean_dec(v_x_53_);
return v_res_57_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter(lean_object* v_00_u03b1_58_, lean_object* v_motive_59_, lean_object* v_x_60_, lean_object* v_x_61_, lean_object* v_h__1_62_, lean_object* v_h__2_63_){
_start:
{
lean_object* v_zero_64_; uint8_t v_isZero_65_; 
v_zero_64_ = lean_unsigned_to_nat(0u);
v_isZero_65_ = lean_nat_dec_eq(v_x_60_, v_zero_64_);
if (v_isZero_65_ == 1)
{
lean_object* v___x_66_; 
lean_dec(v_h__2_63_);
v___x_66_ = lean_apply_1(v_h__1_62_, v_x_61_);
return v___x_66_;
}
else
{
lean_object* v_one_67_; lean_object* v_n_68_; lean_object* v___x_69_; 
lean_dec(v_h__1_62_);
v_one_67_ = lean_unsigned_to_nat(1u);
v_n_68_ = lean_nat_sub(v_x_60_, v_one_67_);
v___x_69_ = lean_apply_2(v_h__2_63_, v_n_68_, v_x_61_);
return v___x_69_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter___boxed(lean_object* v_00_u03b1_70_, lean_object* v_motive_71_, lean_object* v_x_72_, lean_object* v_x_73_, lean_object* v_h__1_74_, lean_object* v_h__2_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l___private_Init_Data_List_Sublist_0__List_replicate_match__1_splitter(v_00_u03b1_70_, v_motive_71_, v_x_72_, v_x_73_, v_h__1_74_, v_h__2_75_);
lean_dec(v_x_72_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isSublist_match__1_splitter___redArg(lean_object* v_x_77_, lean_object* v_x_78_, lean_object* v_h__1_79_, lean_object* v_h__2_80_, lean_object* v_h__3_81_){
_start:
{
if (lean_obj_tag(v_x_77_) == 0)
{
lean_object* v___x_82_; 
lean_dec(v_h__3_81_);
lean_dec(v_h__2_80_);
v___x_82_ = lean_apply_1(v_h__1_79_, v_x_78_);
return v___x_82_;
}
else
{
lean_dec(v_h__1_79_);
if (lean_obj_tag(v_x_78_) == 0)
{
lean_object* v___x_83_; 
lean_dec(v_h__3_81_);
v___x_83_ = lean_apply_2(v_h__2_80_, v_x_77_, lean_box(0));
return v___x_83_;
}
else
{
lean_object* v_head_84_; lean_object* v_tail_85_; lean_object* v_head_86_; lean_object* v_tail_87_; lean_object* v___x_88_; 
lean_dec(v_h__2_80_);
v_head_84_ = lean_ctor_get(v_x_77_, 0);
lean_inc(v_head_84_);
v_tail_85_ = lean_ctor_get(v_x_77_, 1);
lean_inc(v_tail_85_);
lean_dec_ref_known(v_x_77_, 2);
v_head_86_ = lean_ctor_get(v_x_78_, 0);
lean_inc(v_head_86_);
v_tail_87_ = lean_ctor_get(v_x_78_, 1);
lean_inc(v_tail_87_);
lean_dec_ref_known(v_x_78_, 2);
v___x_88_ = lean_apply_4(v_h__3_81_, v_head_84_, v_tail_85_, v_head_86_, v_tail_87_);
return v___x_88_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_isSublist_match__1_splitter(lean_object* v_00_u03b1_89_, lean_object* v_motive_90_, lean_object* v_x_91_, lean_object* v_x_92_, lean_object* v_h__1_93_, lean_object* v_h__2_94_, lean_object* v_h__3_95_){
_start:
{
if (lean_obj_tag(v_x_91_) == 0)
{
lean_object* v___x_96_; 
lean_dec(v_h__3_95_);
lean_dec(v_h__2_94_);
v___x_96_ = lean_apply_1(v_h__1_93_, v_x_92_);
return v___x_96_;
}
else
{
lean_dec(v_h__1_93_);
if (lean_obj_tag(v_x_92_) == 0)
{
lean_object* v___x_97_; 
lean_dec(v_h__3_95_);
v___x_97_ = lean_apply_2(v_h__2_94_, v_x_91_, lean_box(0));
return v___x_97_;
}
else
{
lean_object* v_head_98_; lean_object* v_tail_99_; lean_object* v_head_100_; lean_object* v_tail_101_; lean_object* v___x_102_; 
lean_dec(v_h__2_94_);
v_head_98_ = lean_ctor_get(v_x_91_, 0);
lean_inc(v_head_98_);
v_tail_99_ = lean_ctor_get(v_x_91_, 1);
lean_inc(v_tail_99_);
lean_dec_ref_known(v_x_91_, 2);
v_head_100_ = lean_ctor_get(v_x_92_, 0);
lean_inc(v_head_100_);
v_tail_101_ = lean_ctor_get(v_x_92_, 1);
lean_inc(v_tail_101_);
lean_dec_ref_known(v_x_92_, 2);
v___x_102_ = lean_apply_4(v_h__3_95_, v_head_98_, v_tail_99_, v_head_100_, v_tail_101_);
return v___x_102_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_instDecidableSublistOfDecidableEq___redArg(lean_object* v_inst_103_, lean_object* v_l_u2081_104_, lean_object* v_l_u2082_105_){
_start:
{
lean_object* v___f_106_; uint8_t v___x_107_; 
v___f_106_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_106_, 0, v_inst_103_);
v___x_107_ = l_List_isSublist___redArg(v___f_106_, v_l_u2081_104_, v_l_u2082_105_);
return v___x_107_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableSublistOfDecidableEq___redArg___boxed(lean_object* v_inst_108_, lean_object* v_l_u2081_109_, lean_object* v_l_u2082_110_){
_start:
{
uint8_t v_res_111_; lean_object* v_r_112_; 
v_res_111_ = l_List_instDecidableSublistOfDecidableEq___redArg(v_inst_108_, v_l_u2081_109_, v_l_u2082_110_);
v_r_112_ = lean_box(v_res_111_);
return v_r_112_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableSublistOfDecidableEq(lean_object* v_00_u03b1_113_, lean_object* v_inst_114_, lean_object* v_l_u2081_115_, lean_object* v_l_u2082_116_){
_start:
{
uint8_t v___x_117_; 
v___x_117_ = l_List_instDecidableSublistOfDecidableEq___redArg(v_inst_114_, v_l_u2081_115_, v_l_u2082_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableSublistOfDecidableEq___boxed(lean_object* v_00_u03b1_118_, lean_object* v_inst_119_, lean_object* v_l_u2081_120_, lean_object* v_l_u2082_121_){
_start:
{
uint8_t v_res_122_; lean_object* v_r_123_; 
v_res_122_ = l_List_instDecidableSublistOfDecidableEq(v_00_u03b1_118_, v_inst_119_, v_l_u2081_120_, v_l_u2082_121_);
v_r_123_ = lean_box(v_res_122_);
return v_r_123_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_dropLast_match__1_splitter___redArg(lean_object* v_x_124_, lean_object* v_h__1_125_, lean_object* v_h__2_126_, lean_object* v_h__3_127_){
_start:
{
if (lean_obj_tag(v_x_124_) == 0)
{
lean_object* v___x_128_; lean_object* v___x_129_; 
lean_dec(v_h__3_127_);
lean_dec(v_h__2_126_);
v___x_128_ = lean_box(0);
v___x_129_ = lean_apply_1(v_h__1_125_, v___x_128_);
return v___x_129_;
}
else
{
lean_object* v_tail_130_; 
lean_dec(v_h__1_125_);
v_tail_130_ = lean_ctor_get(v_x_124_, 1);
if (lean_obj_tag(v_tail_130_) == 0)
{
lean_object* v_head_131_; lean_object* v___x_132_; 
lean_dec(v_h__3_127_);
v_head_131_ = lean_ctor_get(v_x_124_, 0);
lean_inc(v_head_131_);
lean_dec_ref_known(v_x_124_, 2);
v___x_132_ = lean_apply_1(v_h__2_126_, v_head_131_);
return v___x_132_;
}
else
{
lean_object* v_head_133_; lean_object* v___x_134_; 
lean_inc_ref(v_tail_130_);
lean_dec(v_h__2_126_);
v_head_133_ = lean_ctor_get(v_x_124_, 0);
lean_inc(v_head_133_);
lean_dec_ref_known(v_x_124_, 2);
v___x_134_ = lean_apply_3(v_h__3_127_, v_head_133_, v_tail_130_, lean_box(0));
return v___x_134_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_dropLast_match__1_splitter(lean_object* v_00_u03b1_135_, lean_object* v_motive_136_, lean_object* v_x_137_, lean_object* v_h__1_138_, lean_object* v_h__2_139_, lean_object* v_h__3_140_){
_start:
{
if (lean_obj_tag(v_x_137_) == 0)
{
lean_object* v___x_141_; lean_object* v___x_142_; 
lean_dec(v_h__3_140_);
lean_dec(v_h__2_139_);
v___x_141_ = lean_box(0);
v___x_142_ = lean_apply_1(v_h__1_138_, v___x_141_);
return v___x_142_;
}
else
{
lean_object* v_tail_143_; 
lean_dec(v_h__1_138_);
v_tail_143_ = lean_ctor_get(v_x_137_, 1);
if (lean_obj_tag(v_tail_143_) == 0)
{
lean_object* v_head_144_; lean_object* v___x_145_; 
lean_dec(v_h__3_140_);
v_head_144_ = lean_ctor_get(v_x_137_, 0);
lean_inc(v_head_144_);
lean_dec_ref_known(v_x_137_, 2);
v___x_145_ = lean_apply_1(v_h__2_139_, v_head_144_);
return v___x_145_;
}
else
{
lean_object* v_head_146_; lean_object* v___x_147_; 
lean_inc_ref(v_tail_143_);
lean_dec(v_h__2_139_);
v_head_146_ = lean_ctor_get(v_x_137_, 0);
lean_inc(v_head_146_);
lean_dec_ref_known(v_x_137_, 2);
v___x_147_ = lean_apply_3(v_h__3_140_, v_head_146_, v_tail_143_, lean_box(0));
return v___x_147_;
}
}
}
}
LEAN_EXPORT uint8_t l_List_instDecidableIsPrefixOfDecidableEq___redArg(lean_object* v_inst_148_, lean_object* v_l_u2081_149_, lean_object* v_l_u2082_150_){
_start:
{
lean_object* v___f_151_; uint8_t v___x_152_; 
v___f_151_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_151_, 0, v_inst_148_);
v___x_152_ = l_List_isPrefixOf___redArg(v___f_151_, v_l_u2081_149_, v_l_u2082_150_);
return v___x_152_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableIsPrefixOfDecidableEq___redArg___boxed(lean_object* v_inst_153_, lean_object* v_l_u2081_154_, lean_object* v_l_u2082_155_){
_start:
{
uint8_t v_res_156_; lean_object* v_r_157_; 
v_res_156_ = l_List_instDecidableIsPrefixOfDecidableEq___redArg(v_inst_153_, v_l_u2081_154_, v_l_u2082_155_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableIsPrefixOfDecidableEq(lean_object* v_00_u03b1_158_, lean_object* v_inst_159_, lean_object* v_l_u2081_160_, lean_object* v_l_u2082_161_){
_start:
{
uint8_t v___x_162_; 
v___x_162_ = l_List_instDecidableIsPrefixOfDecidableEq___redArg(v_inst_159_, v_l_u2081_160_, v_l_u2082_161_);
return v___x_162_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableIsPrefixOfDecidableEq___boxed(lean_object* v_00_u03b1_163_, lean_object* v_inst_164_, lean_object* v_l_u2081_165_, lean_object* v_l_u2082_166_){
_start:
{
uint8_t v_res_167_; lean_object* v_r_168_; 
v_res_167_ = l_List_instDecidableIsPrefixOfDecidableEq(v_00_u03b1_163_, v_inst_164_, v_l_u2081_165_, v_l_u2082_166_);
v_r_168_ = lean_box(v_res_167_);
return v_r_168_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableIsSuffixOfDecidableEq___redArg(lean_object* v_inst_169_, lean_object* v_l_u2081_170_, lean_object* v_l_u2082_171_){
_start:
{
lean_object* v___f_172_; uint8_t v___x_173_; 
v___f_172_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_172_, 0, v_inst_169_);
v___x_173_ = l_List_isSuffixOf___redArg(v___f_172_, v_l_u2081_170_, v_l_u2082_171_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableIsSuffixOfDecidableEq___redArg___boxed(lean_object* v_inst_174_, lean_object* v_l_u2081_175_, lean_object* v_l_u2082_176_){
_start:
{
uint8_t v_res_177_; lean_object* v_r_178_; 
v_res_177_ = l_List_instDecidableIsSuffixOfDecidableEq___redArg(v_inst_174_, v_l_u2081_175_, v_l_u2082_176_);
v_r_178_ = lean_box(v_res_177_);
return v_r_178_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableIsSuffixOfDecidableEq(lean_object* v_00_u03b1_179_, lean_object* v_inst_180_, lean_object* v_l_u2081_181_, lean_object* v_l_u2082_182_){
_start:
{
uint8_t v___x_183_; 
v___x_183_ = l_List_instDecidableIsSuffixOfDecidableEq___redArg(v_inst_180_, v_l_u2081_181_, v_l_u2082_182_);
return v___x_183_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableIsSuffixOfDecidableEq___boxed(lean_object* v_00_u03b1_184_, lean_object* v_inst_185_, lean_object* v_l_u2081_186_, lean_object* v_l_u2082_187_){
_start:
{
uint8_t v_res_188_; lean_object* v_r_189_; 
v_res_188_ = l_List_instDecidableIsSuffixOfDecidableEq(v_00_u03b1_184_, v_inst_185_, v_l_u2081_186_, v_l_u2082_187_);
v_r_189_ = lean_box(v_res_188_);
return v_r_189_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_getLast_x3f_match__1_splitter___redArg(lean_object* v_x_190_, lean_object* v_h__1_191_, lean_object* v_h__2_192_){
_start:
{
if (lean_obj_tag(v_x_190_) == 0)
{
lean_object* v___x_193_; lean_object* v___x_194_; 
lean_dec(v_h__2_192_);
v___x_193_ = lean_box(0);
v___x_194_ = lean_apply_1(v_h__1_191_, v___x_193_);
return v___x_194_;
}
else
{
lean_object* v_head_195_; lean_object* v_tail_196_; lean_object* v___x_197_; 
lean_dec(v_h__1_191_);
v_head_195_ = lean_ctor_get(v_x_190_, 0);
lean_inc(v_head_195_);
v_tail_196_ = lean_ctor_get(v_x_190_, 1);
lean_inc(v_tail_196_);
lean_dec_ref_known(v_x_190_, 2);
v___x_197_ = lean_apply_2(v_h__2_192_, v_head_195_, v_tail_196_);
return v___x_197_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Sublist_0__List_getLast_x3f_match__1_splitter(lean_object* v_00_u03b1_198_, lean_object* v_motive_199_, lean_object* v_x_200_, lean_object* v_h__1_201_, lean_object* v_h__2_202_){
_start:
{
if (lean_obj_tag(v_x_200_) == 0)
{
lean_object* v___x_203_; lean_object* v___x_204_; 
lean_dec(v_h__2_202_);
v___x_203_ = lean_box(0);
v___x_204_ = lean_apply_1(v_h__1_201_, v___x_203_);
return v___x_204_;
}
else
{
lean_object* v_head_205_; lean_object* v_tail_206_; lean_object* v___x_207_; 
lean_dec(v_h__1_201_);
v_head_205_ = lean_ctor_get(v_x_200_, 0);
lean_inc(v_head_205_);
v_tail_206_ = lean_ctor_get(v_x_200_, 1);
lean_inc(v_tail_206_);
lean_dec_ref_known(v_x_200_, 2);
v___x_207_ = lean_apply_2(v_h__2_202_, v_head_205_, v_tail_206_);
return v___x_207_;
}
}
}
LEAN_EXPORT uint8_t l_List_instDecidableIsInfixOfDecidableEq___redArg(lean_object* v_inst_208_, lean_object* v_l_u2081_209_, lean_object* v_l_u2082_210_){
_start:
{
lean_object* v___f_211_; uint8_t v___x_212_; 
v___f_211_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_211_, 0, v_inst_208_);
v___x_212_ = l_List_isInfixOf__internal___redArg(v___f_211_, v_l_u2081_209_, v_l_u2082_210_);
return v___x_212_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableIsInfixOfDecidableEq___redArg___boxed(lean_object* v_inst_213_, lean_object* v_l_u2081_214_, lean_object* v_l_u2082_215_){
_start:
{
uint8_t v_res_216_; lean_object* v_r_217_; 
v_res_216_ = l_List_instDecidableIsInfixOfDecidableEq___redArg(v_inst_213_, v_l_u2081_214_, v_l_u2082_215_);
v_r_217_ = lean_box(v_res_216_);
return v_r_217_;
}
}
LEAN_EXPORT uint8_t l_List_instDecidableIsInfixOfDecidableEq(lean_object* v_00_u03b1_218_, lean_object* v_inst_219_, lean_object* v_l_u2081_220_, lean_object* v_l_u2082_221_){
_start:
{
uint8_t v___x_222_; 
v___x_222_ = l_List_instDecidableIsInfixOfDecidableEq___redArg(v_inst_219_, v_l_u2081_220_, v_l_u2082_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l_List_instDecidableIsInfixOfDecidableEq___boxed(lean_object* v_00_u03b1_223_, lean_object* v_inst_224_, lean_object* v_l_u2081_225_, lean_object* v_l_u2082_226_){
_start:
{
uint8_t v_res_227_; lean_object* v_r_228_; 
v_res_227_ = l_List_instDecidableIsInfixOfDecidableEq(v_00_u03b1_223_, v_inst_224_, v_l_u2081_225_, v_l_u2082_226_);
v_r_228_ = lean_box(v_res_227_);
return v_r_228_;
}
}
lean_object* runtime_initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* runtime_initialize_Init_Ext(uint8_t builtin);
lean_object* runtime_initialize_Init_PropLemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Bool(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_List_Sublist(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_List_Sublist(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* initialize_Init_Ext(uint8_t builtin);
lean_object* initialize_Init_PropLemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Bool(uint8_t builtin);
lean_object* initialize_Init_Data_List_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_List_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_List_Sublist(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Ext(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Bool(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_List_Sublist(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_List_Sublist(builtin);
}
#ifdef __cplusplus
}
#endif
