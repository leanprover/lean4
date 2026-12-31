// Lean compiler output
// Module: Lean.Compiler.LCNF.DeclHash
// Imports: public import Lean.Compiler.LCNF.Basic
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
uint64_t l_Lean_instHashableFVarId_hash(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint64_t l_Lean_Compiler_LCNF_instHashableLetValue_hash(uint8_t, lean_object*);
uint64_t l_Lean_Compiler_LCNF_instHashableArg_hash___redArg(lean_object*);
uint64_t l_Lean_Compiler_LCNF_instHashableCtorInfo_hash(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t l_Lean_instHashableExternAttrData_hash(lean_object*);
uint64_t l_Lean_Compiler_instHashableInlineAttributeKind_hash(uint8_t);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableParam___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_instHashableParam___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_instHashableParam___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_instHashableParam___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg();
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___boxed(lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashParams___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashParams___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashParams(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashParams___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashCode(uint8_t, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashAlt(uint8_t, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashAlts_spec__3(uint8_t, lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashAlts(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashAlts___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashAlts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashAlt___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashCode___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1(uint8_t, lean_object*, size_t, size_t, uint64_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableCode___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableCode___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableCode(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableCode___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableDeclValue_hash(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDeclValue_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDeclValue(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDeclValue___boxed(lean_object*);
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableSignature_hash(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableDecl_hash(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDecl_hash___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDecl(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDecl___boxed(lean_object*);
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableParam___redArg___lam__0(lean_object* v_p_1_){
_start:
{
lean_object* v_fvarId_2_; lean_object* v_type_3_; uint64_t v___x_4_; uint64_t v___x_5_; uint64_t v___x_6_; 
v_fvarId_2_ = lean_ctor_get(v_p_1_, 0);
v_type_3_ = lean_ctor_get(v_p_1_, 2);
v___x_4_ = l_Lean_instHashableFVarId_hash(v_fvarId_2_);
v___x_5_ = l_Lean_Expr_hash(v_type_3_);
v___x_6_ = lean_uint64_mix_hash(v___x_4_, v___x_5_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg___lam__0___boxed(lean_object* v_p_7_){
_start:
{
uint64_t v_res_8_; lean_object* v_r_9_; 
v_res_8_ = l_Lean_Compiler_LCNF_instHashableParam___redArg___lam__0(v_p_7_);
lean_dec_ref(v_p_7_);
v_r_9_ = lean_box_uint64(v_res_8_);
return v_r_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg(){
_start:
{
lean_object* v___f_12_; 
v___f_12_ = ((lean_object*)(l_Lean_Compiler_LCNF_instHashableParam___redArg___closed__0));
return v___f_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___redArg___boxed(lean_object* v___dummy_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_Lean_Compiler_LCNF_instHashableParam___redArg();
return v_res_14_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam(uint8_t v_pu_15_){
_start:
{
lean_object* v___f_16_; 
v___f_16_ = ((lean_object*)(l_Lean_Compiler_LCNF_instHashableParam___redArg___closed__0));
return v___f_16_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableParam___boxed(lean_object* v_pu_17_){
_start:
{
uint8_t v_pu_boxed_18_; lean_object* v_res_19_; 
v_pu_boxed_18_ = lean_unbox(v_pu_17_);
v_res_19_ = l_Lean_Compiler_LCNF_instHashableParam(v_pu_boxed_18_);
return v_res_19_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(lean_object* v_as_20_, size_t v_i_21_, size_t v_stop_22_, uint64_t v_b_23_){
_start:
{
uint8_t v___x_24_; 
v___x_24_ = lean_usize_dec_eq(v_i_21_, v_stop_22_);
if (v___x_24_ == 0)
{
lean_object* v___x_25_; lean_object* v_fvarId_26_; lean_object* v_type_27_; uint64_t v___x_28_; uint64_t v___x_29_; uint64_t v___x_30_; uint64_t v___x_31_; size_t v___x_32_; size_t v___x_33_; 
v___x_25_ = lean_array_uget_borrowed(v_as_20_, v_i_21_);
v_fvarId_26_ = lean_ctor_get(v___x_25_, 0);
v_type_27_ = lean_ctor_get(v___x_25_, 2);
v___x_28_ = l_Lean_instHashableFVarId_hash(v_fvarId_26_);
v___x_29_ = l_Lean_Expr_hash(v_type_27_);
v___x_30_ = lean_uint64_mix_hash(v___x_28_, v___x_29_);
v___x_31_ = lean_uint64_mix_hash(v_b_23_, v___x_30_);
v___x_32_ = ((size_t)1ULL);
v___x_33_ = lean_usize_add(v_i_21_, v___x_32_);
v_i_21_ = v___x_33_;
v_b_23_ = v___x_31_;
goto _start;
}
else
{
return v_b_23_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0___boxed(lean_object* v_as_35_, lean_object* v_i_36_, lean_object* v_stop_37_, lean_object* v_b_38_){
_start:
{
size_t v_i_boxed_39_; size_t v_stop_boxed_40_; uint64_t v_b_boxed_41_; uint64_t v_res_42_; lean_object* v_r_43_; 
v_i_boxed_39_ = lean_unbox_usize(v_i_36_);
lean_dec(v_i_36_);
v_stop_boxed_40_ = lean_unbox_usize(v_stop_37_);
lean_dec(v_stop_37_);
v_b_boxed_41_ = lean_unbox_uint64(v_b_38_);
lean_dec_ref(v_b_38_);
v_res_42_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(v_as_35_, v_i_boxed_39_, v_stop_boxed_40_, v_b_boxed_41_);
lean_dec_ref(v_as_35_);
v_r_43_ = lean_box_uint64(v_res_42_);
return v_r_43_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashParams___redArg(lean_object* v_ps_44_){
_start:
{
uint64_t v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v___x_45_ = 7ULL;
v___x_46_ = lean_unsigned_to_nat(0u);
v___x_47_ = lean_array_get_size(v_ps_44_);
v___x_48_ = lean_nat_dec_lt(v___x_46_, v___x_47_);
if (v___x_48_ == 0)
{
return v___x_45_;
}
else
{
size_t v___x_49_; size_t v___x_50_; uint64_t v___x_51_; 
v___x_49_ = ((size_t)0ULL);
v___x_50_ = lean_usize_of_nat(v___x_47_);
v___x_51_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(v_ps_44_, v___x_49_, v___x_50_, v___x_45_);
return v___x_51_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashParams___redArg___boxed(lean_object* v_ps_52_){
_start:
{
uint64_t v_res_53_; lean_object* v_r_54_; 
v_res_53_ = l_Lean_Compiler_LCNF_hashParams___redArg(v_ps_52_);
lean_dec_ref(v_ps_52_);
v_r_54_ = lean_box_uint64(v_res_53_);
return v_r_54_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashParams(uint8_t v_pu_55_, lean_object* v_ps_56_){
_start:
{
uint64_t v___x_57_; 
v___x_57_ = l_Lean_Compiler_LCNF_hashParams___redArg(v_ps_56_);
return v___x_57_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashParams___boxed(lean_object* v_pu_58_, lean_object* v_ps_59_){
_start:
{
uint8_t v_pu_boxed_60_; uint64_t v_res_61_; lean_object* v_r_62_; 
v_pu_boxed_60_ = lean_unbox(v_pu_58_);
v_res_61_ = l_Lean_Compiler_LCNF_hashParams(v_pu_boxed_60_, v_ps_59_);
lean_dec_ref(v_ps_59_);
v_r_62_ = lean_box_uint64(v_res_61_);
return v_r_62_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(lean_object* v_as_63_, size_t v_i_64_, size_t v_stop_65_, uint64_t v_b_66_){
_start:
{
uint8_t v___x_67_; 
v___x_67_ = lean_usize_dec_eq(v_i_64_, v_stop_65_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; uint64_t v___x_69_; uint64_t v___x_70_; size_t v___x_71_; size_t v___x_72_; 
v___x_68_ = lean_array_uget_borrowed(v_as_63_, v_i_64_);
v___x_69_ = l_Lean_Compiler_LCNF_instHashableArg_hash___redArg(v___x_68_);
v___x_70_ = lean_uint64_mix_hash(v_b_66_, v___x_69_);
v___x_71_ = ((size_t)1ULL);
v___x_72_ = lean_usize_add(v_i_64_, v___x_71_);
v_i_64_ = v___x_72_;
v_b_66_ = v___x_70_;
goto _start;
}
else
{
return v_b_66_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg___boxed(lean_object* v_as_74_, lean_object* v_i_75_, lean_object* v_stop_76_, lean_object* v_b_77_){
_start:
{
size_t v_i_boxed_78_; size_t v_stop_boxed_79_; uint64_t v_b_boxed_80_; uint64_t v_res_81_; lean_object* v_r_82_; 
v_i_boxed_78_ = lean_unbox_usize(v_i_75_);
lean_dec(v_i_75_);
v_stop_boxed_79_ = lean_unbox_usize(v_stop_76_);
lean_dec(v_stop_76_);
v_b_boxed_80_ = lean_unbox_uint64(v_b_77_);
lean_dec_ref(v_b_77_);
v_res_81_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(v_as_74_, v_i_boxed_78_, v_stop_boxed_79_, v_b_boxed_80_);
lean_dec_ref(v_as_74_);
v_r_82_ = lean_box_uint64(v_res_81_);
return v_r_82_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashCode(uint8_t v_pu_83_, lean_object* v_code_84_){
_start:
{
switch(lean_ptr_tag(v_code_84_))
{
case 0:
{
lean_object* v_decl_85_; lean_object* v_k_86_; lean_object* v_fvarId_87_; lean_object* v_type_88_; lean_object* v_value_89_; uint64_t v___x_90_; uint64_t v___x_91_; uint64_t v___x_92_; uint64_t v___x_93_; uint64_t v___x_94_; uint64_t v___x_95_; uint64_t v___x_96_; 
v_decl_85_ = lean_ctor_get(v_code_84_, 0);
v_k_86_ = lean_ctor_get(v_code_84_, 1);
v_fvarId_87_ = lean_ctor_get(v_decl_85_, 0);
v_type_88_ = lean_ctor_get(v_decl_85_, 2);
v_value_89_ = lean_ctor_get(v_decl_85_, 3);
v___x_90_ = l_Lean_instHashableFVarId_hash(v_fvarId_87_);
v___x_91_ = l_Lean_Expr_hash(v_type_88_);
v___x_92_ = lean_uint64_mix_hash(v___x_90_, v___x_91_);
v___x_93_ = l_Lean_Compiler_LCNF_instHashableLetValue_hash(v_pu_83_, v_value_89_);
v___x_94_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_86_);
v___x_95_ = lean_uint64_mix_hash(v___x_93_, v___x_94_);
v___x_96_ = lean_uint64_mix_hash(v___x_92_, v___x_95_);
return v___x_96_;
}
case 3:
{
lean_object* v_fvarId_97_; lean_object* v_args_98_; uint64_t v___x_99_; uint64_t v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; uint8_t v___x_103_; 
v_fvarId_97_ = lean_ctor_get(v_code_84_, 0);
v_args_98_ = lean_ctor_get(v_code_84_, 1);
v___x_99_ = l_Lean_instHashableFVarId_hash(v_fvarId_97_);
v___x_100_ = 7ULL;
v___x_101_ = lean_unsigned_to_nat(0u);
v___x_102_ = lean_array_get_size(v_args_98_);
v___x_103_ = lean_nat_dec_lt(v___x_101_, v___x_102_);
if (v___x_103_ == 0)
{
uint64_t v___x_104_; 
v___x_104_ = lean_uint64_mix_hash(v___x_99_, v___x_100_);
return v___x_104_;
}
else
{
size_t v___x_105_; size_t v___x_106_; uint64_t v___x_107_; uint64_t v___x_108_; 
v___x_105_ = ((size_t)0ULL);
v___x_106_ = lean_usize_of_nat(v___x_102_);
v___x_107_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(v_args_98_, v___x_105_, v___x_106_, v___x_100_);
v___x_108_ = lean_uint64_mix_hash(v___x_99_, v___x_107_);
return v___x_108_;
}
}
case 4:
{
lean_object* v_cases_109_; lean_object* v_resultType_110_; lean_object* v_discr_111_; lean_object* v_alts_112_; uint64_t v___x_113_; uint64_t v___x_114_; uint64_t v___x_115_; uint64_t v___x_116_; uint64_t v___x_117_; 
v_cases_109_ = lean_ctor_get(v_code_84_, 0);
v_resultType_110_ = lean_ctor_get(v_cases_109_, 1);
v_discr_111_ = lean_ctor_get(v_cases_109_, 2);
v_alts_112_ = lean_ctor_get(v_cases_109_, 3);
v___x_113_ = l_Lean_instHashableFVarId_hash(v_discr_111_);
v___x_114_ = l_Lean_Expr_hash(v_resultType_110_);
v___x_115_ = lean_uint64_mix_hash(v___x_113_, v___x_114_);
v___x_116_ = l_Lean_Compiler_LCNF_hashAlts(v_pu_83_, v_alts_112_);
v___x_117_ = lean_uint64_mix_hash(v___x_115_, v___x_116_);
return v___x_117_;
}
case 5:
{
lean_object* v_fvarId_118_; uint64_t v___x_119_; 
v_fvarId_118_ = lean_ctor_get(v_code_84_, 0);
v___x_119_ = l_Lean_instHashableFVarId_hash(v_fvarId_118_);
return v___x_119_;
}
case 6:
{
lean_object* v_type_120_; uint64_t v___x_121_; 
v_type_120_ = lean_ctor_get(v_code_84_, 0);
v___x_121_ = l_Lean_Expr_hash(v_type_120_);
return v___x_121_;
}
case 7:
{
lean_object* v_fvarId_122_; lean_object* v_i_123_; lean_object* v_y_124_; lean_object* v_k_125_; uint64_t v___x_126_; uint64_t v___x_127_; uint64_t v___x_128_; uint64_t v___x_129_; uint64_t v___x_130_; uint64_t v___x_131_; uint64_t v___x_132_; 
v_fvarId_122_ = lean_ctor_get(v_code_84_, 0);
v_i_123_ = lean_ctor_get(v_code_84_, 1);
v_y_124_ = lean_ctor_get(v_code_84_, 2);
v_k_125_ = lean_ctor_get(v_code_84_, 3);
v___x_126_ = l_Lean_instHashableFVarId_hash(v_fvarId_122_);
v___x_127_ = lean_uint64_of_nat(v_i_123_);
v___x_128_ = lean_uint64_mix_hash(v___x_126_, v___x_127_);
v___x_129_ = l_Lean_Compiler_LCNF_instHashableArg_hash___redArg(v_y_124_);
v___x_130_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_125_);
v___x_131_ = lean_uint64_mix_hash(v___x_129_, v___x_130_);
v___x_132_ = lean_uint64_mix_hash(v___x_128_, v___x_131_);
return v___x_132_;
}
case 8:
{
lean_object* v_fvarId_133_; lean_object* v_i_134_; lean_object* v_y_135_; lean_object* v_k_136_; uint64_t v___x_137_; uint64_t v___x_138_; uint64_t v___x_139_; uint64_t v___x_140_; uint64_t v___x_141_; uint64_t v___x_142_; uint64_t v___x_143_; 
v_fvarId_133_ = lean_ctor_get(v_code_84_, 0);
v_i_134_ = lean_ctor_get(v_code_84_, 1);
v_y_135_ = lean_ctor_get(v_code_84_, 2);
v_k_136_ = lean_ctor_get(v_code_84_, 3);
v___x_137_ = l_Lean_instHashableFVarId_hash(v_fvarId_133_);
v___x_138_ = lean_uint64_of_nat(v_i_134_);
v___x_139_ = lean_uint64_mix_hash(v___x_137_, v___x_138_);
v___x_140_ = l_Lean_instHashableFVarId_hash(v_y_135_);
v___x_141_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_136_);
v___x_142_ = lean_uint64_mix_hash(v___x_140_, v___x_141_);
v___x_143_ = lean_uint64_mix_hash(v___x_139_, v___x_142_);
return v___x_143_;
}
case 9:
{
lean_object* v_fvarId_144_; lean_object* v_i_145_; lean_object* v_offset_146_; lean_object* v_y_147_; lean_object* v_ty_148_; lean_object* v_k_149_; uint64_t v___x_150_; uint64_t v___x_151_; uint64_t v___x_152_; uint64_t v___x_153_; uint64_t v___x_154_; uint64_t v___x_155_; uint64_t v___x_156_; uint64_t v___x_157_; uint64_t v___x_158_; uint64_t v___x_159_; uint64_t v___x_160_; 
v_fvarId_144_ = lean_ctor_get(v_code_84_, 0);
v_i_145_ = lean_ctor_get(v_code_84_, 1);
v_offset_146_ = lean_ctor_get(v_code_84_, 2);
v_y_147_ = lean_ctor_get(v_code_84_, 3);
v_ty_148_ = lean_ctor_get(v_code_84_, 4);
v_k_149_ = lean_ctor_get(v_code_84_, 5);
v___x_150_ = l_Lean_instHashableFVarId_hash(v_fvarId_144_);
v___x_151_ = lean_uint64_of_nat(v_i_145_);
v___x_152_ = lean_uint64_mix_hash(v___x_150_, v___x_151_);
v___x_153_ = lean_uint64_of_nat(v_offset_146_);
v___x_154_ = l_Lean_instHashableFVarId_hash(v_y_147_);
v___x_155_ = lean_uint64_mix_hash(v___x_153_, v___x_154_);
v___x_156_ = l_Lean_Expr_hash(v_ty_148_);
v___x_157_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_149_);
v___x_158_ = lean_uint64_mix_hash(v___x_156_, v___x_157_);
v___x_159_ = lean_uint64_mix_hash(v___x_155_, v___x_158_);
v___x_160_ = lean_uint64_mix_hash(v___x_152_, v___x_159_);
return v___x_160_;
}
case 10:
{
lean_object* v_fvarId_161_; lean_object* v_cidx_162_; lean_object* v_k_163_; uint64_t v___x_164_; uint64_t v___x_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v___x_168_; 
v_fvarId_161_ = lean_ctor_get(v_code_84_, 0);
v_cidx_162_ = lean_ctor_get(v_code_84_, 1);
v_k_163_ = lean_ctor_get(v_code_84_, 2);
v___x_164_ = l_Lean_instHashableFVarId_hash(v_fvarId_161_);
v___x_165_ = lean_uint64_of_nat(v_cidx_162_);
v___x_166_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_163_);
v___x_167_ = lean_uint64_mix_hash(v___x_165_, v___x_166_);
v___x_168_ = lean_uint64_mix_hash(v___x_164_, v___x_167_);
return v___x_168_;
}
case 11:
{
lean_object* v_fvarId_169_; lean_object* v_n_170_; uint8_t v_check_171_; uint8_t v_persistent_172_; lean_object* v_k_173_; uint64_t v___x_174_; uint64_t v___x_175_; uint64_t v___x_176_; uint64_t v___y_178_; uint64_t v___y_179_; uint64_t v___y_185_; 
v_fvarId_169_ = lean_ctor_get(v_code_84_, 0);
v_n_170_ = lean_ctor_get(v_code_84_, 1);
v_check_171_ = lean_ctor_get_uint8(v_code_84_, sizeof(void*)*3);
v_persistent_172_ = lean_ctor_get_uint8(v_code_84_, sizeof(void*)*3 + 1);
v_k_173_ = lean_ctor_get(v_code_84_, 2);
v___x_174_ = l_Lean_instHashableFVarId_hash(v_fvarId_169_);
v___x_175_ = lean_uint64_of_nat(v_n_170_);
v___x_176_ = lean_uint64_mix_hash(v___x_174_, v___x_175_);
if (v_persistent_172_ == 0)
{
uint64_t v___x_188_; 
v___x_188_ = 13ULL;
v___y_185_ = v___x_188_;
goto v___jp_184_;
}
else
{
uint64_t v___x_189_; 
v___x_189_ = 11ULL;
v___y_185_ = v___x_189_;
goto v___jp_184_;
}
v___jp_177_:
{
uint64_t v___x_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; 
v___x_180_ = lean_uint64_mix_hash(v___y_178_, v___y_179_);
v___x_181_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_173_);
v___x_182_ = lean_uint64_mix_hash(v___x_180_, v___x_181_);
v___x_183_ = lean_uint64_mix_hash(v___x_176_, v___x_182_);
return v___x_183_;
}
v___jp_184_:
{
if (v_check_171_ == 0)
{
uint64_t v___x_186_; 
v___x_186_ = 13ULL;
v___y_178_ = v___y_185_;
v___y_179_ = v___x_186_;
goto v___jp_177_;
}
else
{
uint64_t v___x_187_; 
v___x_187_ = 11ULL;
v___y_178_ = v___y_185_;
v___y_179_ = v___x_187_;
goto v___jp_177_;
}
}
}
case 12:
{
lean_object* v_fvarId_190_; lean_object* v_n_191_; uint8_t v_check_192_; uint8_t v_persistent_193_; lean_object* v_objs_x3f_194_; lean_object* v_k_195_; uint64_t v___x_196_; uint64_t v___x_197_; uint64_t v___x_198_; uint64_t v___y_200_; uint64_t v___y_201_; uint64_t v___y_207_; uint64_t v___y_208_; uint64_t v___y_216_; 
v_fvarId_190_ = lean_ctor_get(v_code_84_, 0);
v_n_191_ = lean_ctor_get(v_code_84_, 1);
v_check_192_ = lean_ctor_get_uint8(v_code_84_, sizeof(void*)*4);
v_persistent_193_ = lean_ctor_get_uint8(v_code_84_, sizeof(void*)*4 + 1);
v_objs_x3f_194_ = lean_ctor_get(v_code_84_, 2);
v_k_195_ = lean_ctor_get(v_code_84_, 3);
v___x_196_ = l_Lean_instHashableFVarId_hash(v_fvarId_190_);
v___x_197_ = lean_uint64_of_nat(v_n_191_);
v___x_198_ = lean_uint64_mix_hash(v___x_196_, v___x_197_);
if (v_persistent_193_ == 0)
{
uint64_t v___x_219_; 
v___x_219_ = 13ULL;
v___y_216_ = v___x_219_;
goto v___jp_215_;
}
else
{
uint64_t v___x_220_; 
v___x_220_ = 11ULL;
v___y_216_ = v___x_220_;
goto v___jp_215_;
}
v___jp_199_:
{
uint64_t v___x_202_; uint64_t v___x_203_; uint64_t v___x_204_; uint64_t v___x_205_; 
v___x_202_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_195_);
v___x_203_ = lean_uint64_mix_hash(v___y_201_, v___x_202_);
v___x_204_ = lean_uint64_mix_hash(v___y_200_, v___x_203_);
v___x_205_ = lean_uint64_mix_hash(v___x_198_, v___x_204_);
return v___x_205_;
}
v___jp_206_:
{
uint64_t v___x_209_; 
v___x_209_ = lean_uint64_mix_hash(v___y_207_, v___y_208_);
if (!lean_is_scalar(v_objs_x3f_194_))
{
lean_object* v_val_211_; uint64_t v___x_212_; uint64_t v___x_213_; uint64_t v___x_214_; 
v_val_211_ = lean_ctor_get(v_objs_x3f_194_, 0);
v___x_212_ = lean_uint64_of_nat(v_val_211_);
v___x_213_ = 13ULL;
v___x_214_ = lean_uint64_mix_hash(v___x_212_, v___x_213_);
v___y_200_ = v___x_209_;
v___y_201_ = v___x_214_;
goto v___jp_199_;
}
else
{
uint64_t v___x_210_; 
v___x_210_ = 11ULL;
v___y_200_ = v___x_209_;
v___y_201_ = v___x_210_;
goto v___jp_199_;
}
}
v___jp_215_:
{
if (v_check_192_ == 0)
{
uint64_t v___x_217_; 
v___x_217_ = 13ULL;
v___y_207_ = v___y_216_;
v___y_208_ = v___x_217_;
goto v___jp_206_;
}
else
{
uint64_t v___x_218_; 
v___x_218_ = 11ULL;
v___y_207_ = v___y_216_;
v___y_208_ = v___x_218_;
goto v___jp_206_;
}
}
}
case 13:
{
lean_object* v_fvarId_221_; lean_object* v_k_222_; uint64_t v___x_223_; uint64_t v___x_224_; uint64_t v___x_225_; 
v_fvarId_221_ = lean_ctor_get(v_code_84_, 0);
v_k_222_ = lean_ctor_get(v_code_84_, 1);
v___x_223_ = l_Lean_instHashableFVarId_hash(v_fvarId_221_);
v___x_224_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_222_);
v___x_225_ = lean_uint64_mix_hash(v___x_223_, v___x_224_);
return v___x_225_;
}
case 14:
{
lean_object* v_results_226_; lean_object* v_fn_227_; lean_object* v_args_228_; lean_object* v_k_229_; uint64_t v___y_231_; uint64_t v___y_232_; uint64_t v___y_237_; uint64_t v___y_238_; uint64_t v___y_248_; uint64_t v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v_results_226_ = lean_ctor_get(v_code_84_, 0);
v_fn_227_ = lean_ctor_get(v_code_84_, 1);
v_args_228_ = lean_ctor_get(v_code_84_, 2);
v_k_229_ = lean_ctor_get(v_code_84_, 3);
v___x_251_ = 7ULL;
v___x_252_ = lean_unsigned_to_nat(0u);
v___x_253_ = lean_array_get_size(v_results_226_);
v___x_254_ = lean_nat_dec_lt(v___x_252_, v___x_253_);
if (v___x_254_ == 0)
{
v___y_248_ = v___x_251_;
goto v___jp_247_;
}
else
{
size_t v___x_255_; size_t v___x_256_; uint64_t v___x_257_; 
v___x_255_ = ((size_t)0ULL);
v___x_256_ = lean_usize_of_nat(v___x_253_);
v___x_257_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(v_results_226_, v___x_255_, v___x_256_, v___x_251_);
v___y_248_ = v___x_257_;
goto v___jp_247_;
}
v___jp_230_:
{
uint64_t v___x_233_; uint64_t v___x_234_; uint64_t v___x_235_; 
v___x_233_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_229_);
v___x_234_ = lean_uint64_mix_hash(v___y_232_, v___x_233_);
v___x_235_ = lean_uint64_mix_hash(v___y_231_, v___x_234_);
return v___x_235_;
}
v___jp_236_:
{
uint64_t v___x_239_; uint64_t v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_239_ = lean_uint64_mix_hash(v___y_237_, v___y_238_);
v___x_240_ = 7ULL;
v___x_241_ = lean_unsigned_to_nat(0u);
v___x_242_ = lean_array_get_size(v_args_228_);
v___x_243_ = lean_nat_dec_lt(v___x_241_, v___x_242_);
if (v___x_243_ == 0)
{
v___y_231_ = v___x_239_;
v___y_232_ = v___x_240_;
goto v___jp_230_;
}
else
{
size_t v___x_244_; size_t v___x_245_; uint64_t v___x_246_; 
v___x_244_ = ((size_t)0ULL);
v___x_245_ = lean_usize_of_nat(v___x_242_);
v___x_246_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(v_args_228_, v___x_244_, v___x_245_, v___x_240_);
v___y_231_ = v___x_239_;
v___y_232_ = v___x_246_;
goto v___jp_230_;
}
}
v___jp_247_:
{
if (lean_obj_tag(v_fn_227_) == 0)
{
uint64_t v___x_249_; 
v___x_249_ = 1723ULL;
v___y_237_ = v___y_248_;
v___y_238_ = v___x_249_;
goto v___jp_236_;
}
else
{
uint64_t v_hash_250_; 
v_hash_250_ = lean_ctor_get_uint64(v_fn_227_, sizeof(void*)*2);
v___y_237_ = v___y_248_;
v___y_238_ = v_hash_250_;
goto v___jp_236_;
}
}
}
case 15:
{
lean_object* v_args_258_; uint64_t v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; uint8_t v___x_262_; 
v_args_258_ = lean_ctor_get(v_code_84_, 0);
v___x_259_ = 7ULL;
v___x_260_ = lean_unsigned_to_nat(0u);
v___x_261_ = lean_array_get_size(v_args_258_);
v___x_262_ = lean_nat_dec_lt(v___x_260_, v___x_261_);
if (v___x_262_ == 0)
{
return v___x_259_;
}
else
{
size_t v___x_263_; size_t v___x_264_; uint64_t v___x_265_; 
v___x_263_ = ((size_t)0ULL);
v___x_264_ = lean_usize_of_nat(v___x_261_);
v___x_265_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(v_args_258_, v___x_263_, v___x_264_, v___x_259_);
return v___x_265_;
}
}
default: 
{
lean_object* v_decl_266_; lean_object* v_k_267_; lean_object* v_fvarId_268_; lean_object* v_params_269_; lean_object* v_type_270_; lean_object* v_value_271_; uint64_t v___x_272_; uint64_t v___x_273_; uint64_t v___x_274_; uint64_t v___x_275_; uint64_t v___x_276_; uint64_t v___x_277_; uint64_t v___x_278_; uint64_t v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v_decl_266_ = lean_ctor_get(v_code_84_, 0);
v_k_267_ = lean_ctor_get(v_code_84_, 1);
v_fvarId_268_ = lean_ctor_get(v_decl_266_, 0);
v_params_269_ = lean_ctor_get(v_decl_266_, 2);
v_type_270_ = lean_ctor_get(v_decl_266_, 3);
v_value_271_ = lean_ctor_get(v_decl_266_, 4);
v___x_272_ = l_Lean_instHashableFVarId_hash(v_fvarId_268_);
v___x_273_ = l_Lean_Expr_hash(v_type_270_);
v___x_274_ = lean_uint64_mix_hash(v___x_272_, v___x_273_);
v___x_275_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_value_271_);
v___x_276_ = l_Lean_Compiler_LCNF_hashCode(v_pu_83_, v_k_267_);
v___x_277_ = lean_uint64_mix_hash(v___x_275_, v___x_276_);
v___x_278_ = lean_uint64_mix_hash(v___x_274_, v___x_277_);
v___x_279_ = 7ULL;
v___x_280_ = lean_unsigned_to_nat(0u);
v___x_281_ = lean_array_get_size(v_params_269_);
v___x_282_ = lean_nat_dec_lt(v___x_280_, v___x_281_);
if (v___x_282_ == 0)
{
uint64_t v___x_283_; 
v___x_283_ = lean_uint64_mix_hash(v___x_278_, v___x_279_);
return v___x_283_;
}
else
{
size_t v___x_284_; size_t v___x_285_; uint64_t v___x_286_; uint64_t v___x_287_; 
v___x_284_ = ((size_t)0ULL);
v___x_285_ = lean_usize_of_nat(v___x_281_);
v___x_286_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(v_params_269_, v___x_284_, v___x_285_, v___x_279_);
v___x_287_ = lean_uint64_mix_hash(v___x_278_, v___x_286_);
return v___x_287_;
}
}
}
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashAlt(uint8_t v_pu_288_, lean_object* v_alt_289_){
_start:
{
switch(lean_ptr_tag(v_alt_289_))
{
case 0:
{
lean_object* v_ctorName_290_; lean_object* v_params_291_; lean_object* v_code_292_; uint64_t v___y_294_; uint64_t v___y_295_; uint64_t v___y_300_; 
v_ctorName_290_ = lean_ctor_get(v_alt_289_, 0);
v_params_291_ = lean_ctor_get(v_alt_289_, 1);
v_code_292_ = lean_ctor_get(v_alt_289_, 2);
if (lean_obj_tag(v_ctorName_290_) == 0)
{
uint64_t v___x_308_; 
v___x_308_ = 1723ULL;
v___y_300_ = v___x_308_;
goto v___jp_299_;
}
else
{
uint64_t v_hash_309_; 
v_hash_309_ = lean_ctor_get_uint64(v_ctorName_290_, sizeof(void*)*2);
v___y_300_ = v_hash_309_;
goto v___jp_299_;
}
v___jp_293_:
{
uint64_t v___x_296_; uint64_t v___x_297_; uint64_t v___x_298_; 
v___x_296_ = lean_uint64_mix_hash(v___y_294_, v___y_295_);
v___x_297_ = l_Lean_Compiler_LCNF_hashCode(v_pu_288_, v_code_292_);
v___x_298_ = lean_uint64_mix_hash(v___x_296_, v___x_297_);
return v___x_298_;
}
v___jp_299_:
{
uint64_t v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_301_ = 7ULL;
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_array_get_size(v_params_291_);
v___x_304_ = lean_nat_dec_lt(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
v___y_294_ = v___y_300_;
v___y_295_ = v___x_301_;
goto v___jp_293_;
}
else
{
size_t v___x_305_; size_t v___x_306_; uint64_t v___x_307_; 
v___x_305_ = ((size_t)0ULL);
v___x_306_ = lean_usize_of_nat(v___x_303_);
v___x_307_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(v_params_291_, v___x_305_, v___x_306_, v___x_301_);
v___y_294_ = v___y_300_;
v___y_295_ = v___x_307_;
goto v___jp_293_;
}
}
}
case 1:
{
lean_object* v_info_310_; lean_object* v_code_311_; uint64_t v___x_312_; uint64_t v___x_313_; uint64_t v___x_314_; 
v_info_310_ = lean_ctor_get(v_alt_289_, 0);
v_code_311_ = lean_ctor_get(v_alt_289_, 1);
v___x_312_ = l_Lean_Compiler_LCNF_instHashableCtorInfo_hash(v_info_310_);
v___x_313_ = l_Lean_Compiler_LCNF_hashCode(v_pu_288_, v_code_311_);
v___x_314_ = lean_uint64_mix_hash(v___x_312_, v___x_313_);
return v___x_314_;
}
case 2:
{
lean_object* v_code_315_; uint64_t v___x_316_; 
v_code_315_ = lean_ctor_get(v_alt_289_, 0);
v___x_316_ = l_Lean_Compiler_LCNF_hashCode(v_pu_288_, v_code_315_);
return v___x_316_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashAlts_spec__3(uint8_t v_pu_317_, lean_object* v_as_318_, size_t v_i_319_, size_t v_stop_320_, uint64_t v_b_321_){
_start:
{
uint8_t v___x_322_; 
v___x_322_ = lean_usize_dec_eq(v_i_319_, v_stop_320_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; uint64_t v___x_324_; uint64_t v___x_325_; size_t v___x_326_; size_t v___x_327_; 
v___x_323_ = lean_array_uget_borrowed(v_as_318_, v_i_319_);
v___x_324_ = l_Lean_Compiler_LCNF_hashAlt(v_pu_317_, v___x_323_);
v___x_325_ = lean_uint64_mix_hash(v_b_321_, v___x_324_);
v___x_326_ = ((size_t)1ULL);
v___x_327_ = lean_usize_add(v_i_319_, v___x_326_);
v_i_319_ = v___x_327_;
v_b_321_ = v___x_325_;
goto _start;
}
else
{
return v_b_321_;
}
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_hashAlts(uint8_t v_pu_329_, lean_object* v_alts_330_){
_start:
{
uint64_t v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; uint8_t v___x_334_; 
v___x_331_ = 7ULL;
v___x_332_ = lean_unsigned_to_nat(0u);
v___x_333_ = lean_array_get_size(v_alts_330_);
v___x_334_ = lean_nat_dec_lt(v___x_332_, v___x_333_);
if (v___x_334_ == 0)
{
return v___x_331_;
}
else
{
size_t v___x_335_; size_t v___x_336_; uint64_t v___x_337_; 
v___x_335_ = ((size_t)0ULL);
v___x_336_ = lean_usize_of_nat(v___x_333_);
v___x_337_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashAlts_spec__3(v_pu_329_, v_alts_330_, v___x_335_, v___x_336_, v___x_331_);
return v___x_337_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashAlts___boxed(lean_object* v_pu_338_, lean_object* v_alts_339_){
_start:
{
uint8_t v_pu_boxed_340_; uint64_t v_res_341_; lean_object* v_r_342_; 
v_pu_boxed_340_ = lean_unbox(v_pu_338_);
v_res_341_ = l_Lean_Compiler_LCNF_hashAlts(v_pu_boxed_340_, v_alts_339_);
lean_dec_ref(v_alts_339_);
v_r_342_ = lean_box_uint64(v_res_341_);
return v_r_342_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashAlts_spec__3___boxed(lean_object* v_pu_343_, lean_object* v_as_344_, lean_object* v_i_345_, lean_object* v_stop_346_, lean_object* v_b_347_){
_start:
{
uint8_t v_pu_boxed_348_; size_t v_i_boxed_349_; size_t v_stop_boxed_350_; uint64_t v_b_boxed_351_; uint64_t v_res_352_; lean_object* v_r_353_; 
v_pu_boxed_348_ = lean_unbox(v_pu_343_);
v_i_boxed_349_ = lean_unbox_usize(v_i_345_);
lean_dec(v_i_345_);
v_stop_boxed_350_ = lean_unbox_usize(v_stop_346_);
lean_dec(v_stop_346_);
v_b_boxed_351_ = lean_unbox_uint64(v_b_347_);
lean_dec_ref(v_b_347_);
v_res_352_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashAlts_spec__3(v_pu_boxed_348_, v_as_344_, v_i_boxed_349_, v_stop_boxed_350_, v_b_boxed_351_);
lean_dec_ref(v_as_344_);
v_r_353_ = lean_box_uint64(v_res_352_);
return v_r_353_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashAlt___boxed(lean_object* v_pu_354_, lean_object* v_alt_355_){
_start:
{
uint8_t v_pu_boxed_356_; uint64_t v_res_357_; lean_object* v_r_358_; 
v_pu_boxed_356_ = lean_unbox(v_pu_354_);
v_res_357_ = l_Lean_Compiler_LCNF_hashAlt(v_pu_boxed_356_, v_alt_355_);
lean_dec_ref(v_alt_355_);
v_r_358_ = lean_box_uint64(v_res_357_);
return v_r_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_hashCode___boxed(lean_object* v_pu_359_, lean_object* v_code_360_){
_start:
{
uint8_t v_pu_boxed_361_; uint64_t v_res_362_; lean_object* v_r_363_; 
v_pu_boxed_361_ = lean_unbox(v_pu_359_);
v_res_362_ = l_Lean_Compiler_LCNF_hashCode(v_pu_boxed_361_, v_code_360_);
lean_dec_ref(v_code_360_);
v_r_363_ = lean_box_uint64(v_res_362_);
return v_r_363_;
}
}
LEAN_EXPORT uint64_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1(uint8_t v_pu_364_, lean_object* v_as_365_, size_t v_i_366_, size_t v_stop_367_, uint64_t v_b_368_){
_start:
{
uint64_t v___x_369_; 
v___x_369_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___redArg(v_as_365_, v_i_366_, v_stop_367_, v_b_368_);
return v___x_369_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1___boxed(lean_object* v_pu_370_, lean_object* v_as_371_, lean_object* v_i_372_, lean_object* v_stop_373_, lean_object* v_b_374_){
_start:
{
uint8_t v_pu_boxed_375_; size_t v_i_boxed_376_; size_t v_stop_boxed_377_; uint64_t v_b_boxed_378_; uint64_t v_res_379_; lean_object* v_r_380_; 
v_pu_boxed_375_ = lean_unbox(v_pu_370_);
v_i_boxed_376_ = lean_unbox_usize(v_i_372_);
lean_dec(v_i_372_);
v_stop_boxed_377_ = lean_unbox_usize(v_stop_373_);
lean_dec(v_stop_373_);
v_b_boxed_378_ = lean_unbox_uint64(v_b_374_);
lean_dec_ref(v_b_374_);
v_res_379_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashCode_spec__1(v_pu_boxed_375_, v_as_371_, v_i_boxed_376_, v_stop_boxed_377_, v_b_boxed_378_);
lean_dec_ref(v_as_371_);
v_r_380_ = lean_box_uint64(v_res_379_);
return v_r_380_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableCode___lam__0(uint8_t v_pu_381_, lean_object* v_c_382_){
_start:
{
uint64_t v___x_383_; 
v___x_383_ = l_Lean_Compiler_LCNF_hashCode(v_pu_381_, v_c_382_);
return v___x_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableCode___lam__0___boxed(lean_object* v_pu_384_, lean_object* v_c_385_){
_start:
{
uint8_t v_pu_boxed_386_; uint64_t v_res_387_; lean_object* v_r_388_; 
v_pu_boxed_386_ = lean_unbox(v_pu_384_);
v_res_387_ = l_Lean_Compiler_LCNF_instHashableCode___lam__0(v_pu_boxed_386_, v_c_385_);
lean_dec_ref(v_c_385_);
v_r_388_ = lean_box_uint64(v_res_387_);
return v_r_388_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableCode(uint8_t v_pu_389_){
_start:
{
lean_object* v___x_390_; lean_object* v___f_391_; 
v___x_390_ = lean_box(v_pu_389_);
v___f_391_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instHashableCode___lam__0___boxed), 2, 1);
lean_closure_set(v___f_391_, 0, v___x_390_);
return v___f_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableCode___boxed(lean_object* v_pu_392_){
_start:
{
uint8_t v_pu_boxed_393_; lean_object* v_res_394_; 
v_pu_boxed_393_ = lean_unbox(v_pu_392_);
v_res_394_ = l_Lean_Compiler_LCNF_instHashableCode(v_pu_boxed_393_);
return v_res_394_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableDeclValue_hash(uint8_t v_pu_395_, lean_object* v_t_396_){
_start:
{
if (lean_ptr_tag(v_t_396_) == 0)
{
lean_object* v_code_397_; uint64_t v___x_398_; uint64_t v___x_399_; uint64_t v___x_400_; 
v_code_397_ = lean_ctor_get(v_t_396_, 0);
v___x_398_ = 0ULL;
v___x_399_ = l_Lean_Compiler_LCNF_hashCode(v_pu_395_, v_code_397_);
v___x_400_ = lean_uint64_mix_hash(v___x_398_, v___x_399_);
return v___x_400_;
}
else
{
lean_object* v_externAttrData_401_; uint64_t v___x_402_; uint64_t v___x_403_; uint64_t v___x_404_; 
v_externAttrData_401_ = lean_ctor_get(v_t_396_, 0);
v___x_402_ = 1ULL;
v___x_403_ = l_Lean_instHashableExternAttrData_hash(v_externAttrData_401_);
v___x_404_ = lean_uint64_mix_hash(v___x_402_, v___x_403_);
return v___x_404_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDeclValue_hash___boxed(lean_object* v_pu_405_, lean_object* v_t_406_){
_start:
{
uint8_t v_pu_boxed_407_; uint64_t v_res_408_; lean_object* v_r_409_; 
v_pu_boxed_407_ = lean_unbox(v_pu_405_);
v_res_408_ = l_Lean_Compiler_LCNF_instHashableDeclValue_hash(v_pu_boxed_407_, v_t_406_);
lean_dec_ref(v_t_406_);
v_r_409_ = lean_box_uint64(v_res_408_);
return v_r_409_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDeclValue(uint8_t v_pu_410_){
_start:
{
lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_411_ = lean_box(v_pu_410_);
v___x_412_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instHashableDeclValue_hash___boxed), 2, 1);
lean_closure_set(v___x_412_, 0, v___x_411_);
return v___x_412_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDeclValue___boxed(lean_object* v_pu_413_){
_start:
{
uint8_t v_pu_boxed_414_; lean_object* v_res_415_; 
v_pu_boxed_414_ = lean_unbox(v_pu_413_);
v_res_415_ = l_Lean_Compiler_LCNF_instHashableDeclValue(v_pu_boxed_414_);
return v_res_415_;
}
}
LEAN_EXPORT uint64_t l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0(uint64_t v_x_416_, lean_object* v_x_417_){
_start:
{
if (!lean_is_scalar(v_x_417_))
{
lean_object* v_head_418_; lean_object* v_tail_419_; uint64_t v___y_421_; 
v_head_418_ = lean_ctor_get(v_x_417_, 0);
v_tail_419_ = lean_ctor_get(v_x_417_, 1);
if (lean_obj_tag(v_head_418_) == 0)
{
uint64_t v___x_424_; 
v___x_424_ = 1723ULL;
v___y_421_ = v___x_424_;
goto v___jp_420_;
}
else
{
uint64_t v_hash_425_; 
v_hash_425_ = lean_ctor_get_uint64(v_head_418_, sizeof(void*)*2);
v___y_421_ = v_hash_425_;
goto v___jp_420_;
}
v___jp_420_:
{
uint64_t v___x_422_; 
v___x_422_ = lean_uint64_mix_hash(v_x_416_, v___y_421_);
v_x_416_ = v___x_422_;
v_x_417_ = v_tail_419_;
goto _start;
}
}
else
{
return v_x_416_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0___boxed(lean_object* v_x_426_, lean_object* v_x_427_){
_start:
{
uint64_t v_x_125__boxed_428_; uint64_t v_res_429_; lean_object* v_r_430_; 
v_x_125__boxed_428_ = lean_unbox_uint64(v_x_426_);
lean_dec_ref(v_x_426_);
v_res_429_ = l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0(v_x_125__boxed_428_, v_x_427_);
lean_dec(v_x_427_);
v_r_430_ = lean_box_uint64(v_res_429_);
return v_r_430_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg(lean_object* v_t_431_){
_start:
{
lean_object* v_name_432_; lean_object* v_levelParams_433_; lean_object* v_type_434_; lean_object* v_params_435_; uint8_t v_safe_436_; uint64_t v___y_438_; uint64_t v___y_439_; uint64_t v___y_446_; 
v_name_432_ = lean_ctor_get(v_t_431_, 0);
v_levelParams_433_ = lean_ctor_get(v_t_431_, 1);
v_type_434_ = lean_ctor_get(v_t_431_, 2);
v_params_435_ = lean_ctor_get(v_t_431_, 3);
v_safe_436_ = lean_ctor_get_uint8(v_t_431_, sizeof(void*)*4);
if (lean_obj_tag(v_name_432_) == 0)
{
uint64_t v___x_458_; 
v___x_458_ = 1723ULL;
v___y_446_ = v___x_458_;
goto v___jp_445_;
}
else
{
uint64_t v_hash_459_; 
v_hash_459_ = lean_ctor_get_uint64(v_name_432_, sizeof(void*)*2);
v___y_446_ = v_hash_459_;
goto v___jp_445_;
}
v___jp_437_:
{
uint64_t v___x_440_; 
v___x_440_ = lean_uint64_mix_hash(v___y_438_, v___y_439_);
if (v_safe_436_ == 0)
{
uint64_t v___x_441_; uint64_t v___x_442_; 
v___x_441_ = 13ULL;
v___x_442_ = lean_uint64_mix_hash(v___x_440_, v___x_441_);
return v___x_442_;
}
else
{
uint64_t v___x_443_; uint64_t v___x_444_; 
v___x_443_ = 11ULL;
v___x_444_ = lean_uint64_mix_hash(v___x_440_, v___x_443_);
return v___x_444_;
}
}
v___jp_445_:
{
uint64_t v___x_447_; uint64_t v___x_448_; uint64_t v___x_449_; uint64_t v___x_450_; uint64_t v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; uint8_t v___x_454_; 
v___x_447_ = 7ULL;
v___x_448_ = l_List_foldl___at___00Lean_Compiler_LCNF_instHashableSignature_hash_spec__0(v___x_447_, v_levelParams_433_);
v___x_449_ = lean_uint64_mix_hash(v___y_446_, v___x_448_);
v___x_450_ = l_Lean_Expr_hash(v_type_434_);
v___x_451_ = lean_uint64_mix_hash(v___x_449_, v___x_450_);
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_453_ = lean_array_get_size(v_params_435_);
v___x_454_ = lean_nat_dec_lt(v___x_452_, v___x_453_);
if (v___x_454_ == 0)
{
v___y_438_ = v___x_451_;
v___y_439_ = v___x_447_;
goto v___jp_437_;
}
else
{
size_t v___x_455_; size_t v___x_456_; uint64_t v___x_457_; 
v___x_455_ = ((size_t)0ULL);
v___x_456_ = lean_usize_of_nat(v___x_453_);
v___x_457_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Compiler_LCNF_hashParams_spec__0(v_params_435_, v___x_455_, v___x_456_, v___x_447_);
v___y_438_ = v___x_451_;
v___y_439_ = v___x_457_;
goto v___jp_437_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg___boxed(lean_object* v_t_460_){
_start:
{
uint64_t v_res_461_; lean_object* v_r_462_; 
v_res_461_ = l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg(v_t_460_);
lean_dec_ref(v_t_460_);
v_r_462_ = lean_box_uint64(v_res_461_);
return v_r_462_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableSignature_hash(uint8_t v_pu_463_, lean_object* v_t_464_){
_start:
{
uint64_t v___x_465_; 
v___x_465_ = l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg(v_t_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature_hash___boxed(lean_object* v_pu_466_, lean_object* v_t_467_){
_start:
{
uint8_t v_pu_boxed_468_; uint64_t v_res_469_; lean_object* v_r_470_; 
v_pu_boxed_468_ = lean_unbox(v_pu_466_);
v_res_469_ = l_Lean_Compiler_LCNF_instHashableSignature_hash(v_pu_boxed_468_, v_t_467_);
lean_dec_ref(v_t_467_);
v_r_470_ = lean_box_uint64(v_res_469_);
return v_r_470_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature(uint8_t v_pu_471_){
_start:
{
lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_472_ = lean_box(v_pu_471_);
v___x_473_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instHashableSignature_hash___boxed), 2, 1);
lean_closure_set(v___x_473_, 0, v___x_472_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableSignature___boxed(lean_object* v_pu_474_){
_start:
{
uint8_t v_pu_boxed_475_; lean_object* v_res_476_; 
v_pu_boxed_475_ = lean_unbox(v_pu_474_);
v_res_476_ = l_Lean_Compiler_LCNF_instHashableSignature(v_pu_boxed_475_);
return v_res_476_;
}
}
LEAN_EXPORT uint64_t l_Lean_Compiler_LCNF_instHashableDecl_hash(uint8_t v_pu_477_, lean_object* v_t_478_){
_start:
{
lean_object* v_toSignature_479_; lean_object* v_value_480_; uint8_t v_recursive_481_; lean_object* v_inlineAttr_x3f_482_; uint64_t v___x_483_; uint64_t v___x_484_; uint64_t v___x_485_; uint64_t v___y_487_; 
v_toSignature_479_ = lean_ctor_get(v_t_478_, 0);
v_value_480_ = lean_ctor_get(v_t_478_, 1);
v_recursive_481_ = lean_ctor_get_uint8(v_t_478_, sizeof(void*)*3);
v_inlineAttr_x3f_482_ = lean_ctor_get(v_t_478_, 2);
v___x_483_ = l_Lean_Compiler_LCNF_instHashableSignature_hash___redArg(v_toSignature_479_);
v___x_484_ = l_Lean_Compiler_LCNF_instHashableDeclValue_hash(v_pu_477_, v_value_480_);
v___x_485_ = lean_uint64_mix_hash(v___x_483_, v___x_484_);
if (v_recursive_481_ == 0)
{
uint64_t v___x_497_; 
v___x_497_ = 13ULL;
v___y_487_ = v___x_497_;
goto v___jp_486_;
}
else
{
uint64_t v___x_498_; 
v___x_498_ = 11ULL;
v___y_487_ = v___x_498_;
goto v___jp_486_;
}
v___jp_486_:
{
uint64_t v___x_488_; 
v___x_488_ = lean_uint64_mix_hash(v___x_485_, v___y_487_);
if (!lean_is_scalar(v_inlineAttr_x3f_482_))
{
lean_object* v_val_491_; uint8_t v___x_492_; uint64_t v___x_493_; uint64_t v___x_494_; uint64_t v___x_495_; uint64_t v___x_496_; 
v_val_491_ = lean_ctor_get(v_inlineAttr_x3f_482_, 0);
v___x_492_ = lean_unbox(v_val_491_);
v___x_493_ = l_Lean_Compiler_instHashableInlineAttributeKind_hash(v___x_492_);
v___x_494_ = 13ULL;
v___x_495_ = lean_uint64_mix_hash(v___x_493_, v___x_494_);
v___x_496_ = lean_uint64_mix_hash(v___x_488_, v___x_495_);
return v___x_496_;
}
else
{
uint64_t v___x_489_; uint64_t v___x_490_; 
v___x_489_ = 11ULL;
v___x_490_ = lean_uint64_mix_hash(v___x_488_, v___x_489_);
return v___x_490_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDecl_hash___boxed(lean_object* v_pu_499_, lean_object* v_t_500_){
_start:
{
uint8_t v_pu_boxed_501_; uint64_t v_res_502_; lean_object* v_r_503_; 
v_pu_boxed_501_ = lean_unbox(v_pu_499_);
v_res_502_ = l_Lean_Compiler_LCNF_instHashableDecl_hash(v_pu_boxed_501_, v_t_500_);
lean_dec_ref(v_t_500_);
v_r_503_ = lean_box_uint64(v_res_502_);
return v_r_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDecl(uint8_t v_pu_504_){
_start:
{
lean_object* v___x_505_; lean_object* v___x_506_; 
v___x_505_ = lean_box(v_pu_504_);
v___x_506_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_instHashableDecl_hash___boxed), 2, 1);
lean_closure_set(v___x_506_, 0, v___x_505_);
return v___x_506_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_instHashableDecl___boxed(lean_object* v_pu_507_){
_start:
{
uint8_t v_pu_boxed_508_; lean_object* v_res_509_; 
v_pu_boxed_508_ = lean_unbox(v_pu_507_);
v_res_509_ = l_Lean_Compiler_LCNF_instHashableDecl(v_pu_boxed_508_);
return v_res_509_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_DeclHash(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_DeclHash(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_DeclHash(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_DeclHash(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_DeclHash(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_DeclHash(builtin);
}
#ifdef __cplusplus
}
#endif
