// Lean compiler output
// Module: Lean.Compiler.LCNF.ScopeM
// Imports: public import Lean.Compiler.LCNF.CompilerM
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
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_FVarIdSet_insert(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_getScope___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_getScope___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_getScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_getScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_setScope___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_setScope___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_setScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_setScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_clearScope___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_clearScope___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_clearScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_clearScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_isInScope___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_isInScope___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_isInScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_isInScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_addToScope___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_addToScope___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_addToScope(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_addToScope___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_getScope___redArg(lean_object* v_a_1_){
_start:
{
lean_object* v___x_3_; uint8_t v_tag_4_; 
v___x_3_ = lean_st_ref_get(v_a_1_);
v_tag_4_ = 0;
struct lean_results_1 _res = {v___x_3_, v_tag_4_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_getScope___redArg___boxed(lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v_res_7_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_getScope___redArg(v_a_5_);
v_res_7_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_7_, 0, _res.v0);
}
lean_dec(v_a_5_);
return v_res_7_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_getScope(lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
return l_Lean_Compiler_LCNF_ScopeM_getScope___redArg(v_a_8_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_getScope___boxed(lean_object* v_a_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_getScope(v_a_16_, v_a_17_, v_a_18_, v_a_19_, v_a_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_a_18_);
lean_dec_ref(v_a_17_);
lean_dec(v_a_16_);
return v_res_22_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_setScope___redArg(lean_object* v_newScope_23_, lean_object* v_a_24_){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; uint8_t v_tag_28_; 
v___x_26_ = lean_box(0);
v___x_27_ = lean_st_ref_swap(v_a_24_, v_newScope_23_);
lean_dec(v___x_27_);
v_tag_28_ = 0;
struct lean_results_1 _res = {v___x_26_, v_tag_28_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_setScope___redArg___boxed(lean_object* v_newScope_29_, lean_object* v_a_30_, lean_object* v_a_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_setScope___redArg(v_newScope_29_, v_a_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v_a_30_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_setScope(lean_object* v_newScope_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_){
_start:
{
return l_Lean_Compiler_LCNF_ScopeM_setScope___redArg(v_newScope_33_, v_a_34_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_setScope___boxed(lean_object* v_newScope_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_res_49_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_setScope(v_newScope_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_);
v_res_49_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_49_, 0, _res.v0);
}
lean_dec(v_a_47_);
lean_dec_ref(v_a_46_);
lean_dec(v_a_45_);
lean_dec_ref(v_a_44_);
lean_dec(v_a_43_);
return v_res_49_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_clearScope___redArg(lean_object* v_a_50_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_box(1);
return l_Lean_Compiler_LCNF_ScopeM_setScope___redArg(v___x_52_, v_a_50_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_clearScope___redArg___boxed(lean_object* v_a_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_clearScope___redArg(v_a_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
lean_dec(v_a_55_);
return v_res_57_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_clearScope(lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_){
_start:
{
return l_Lean_Compiler_LCNF_ScopeM_clearScope___redArg(v_a_58_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_clearScope___boxed(lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_clearScope(v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v_a_70_);
lean_dec_ref(v_a_69_);
lean_dec(v_a_68_);
lean_dec_ref(v_a_67_);
lean_dec(v_a_66_);
return v_res_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__0(lean_object* v_x_73_){
_start:
{
lean_object* v_fst_74_; 
v_fst_74_ = lean_ctor_get(v_x_73_, 0);
lean_inc(v_fst_74_);
return v_fst_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__0___boxed(lean_object* v_x_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__0(v_x_75_);
lean_dec_ref(v_x_75_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__1(lean_object* v___x_77_, lean_object* v_x_78_){
_start:
{
lean_inc(v___x_77_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__1___boxed(lean_object* v___x_79_, lean_object* v_x_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__1(v___x_79_, v_x_80_);
lean_dec(v_x_80_);
lean_dec(v___x_79_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__2(lean_object* v_toFunctor_82_, lean_object* v_inst_83_, lean_object* v_inst_84_, lean_object* v_x_85_, lean_object* v___f_86_, lean_object* v_scope_87_){
_start:
{
lean_object* v_map_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___f_91_; lean_object* v_y_92_; lean_object* v___x_93_; 
v_map_88_ = lean_ctor_get(v_toFunctor_82_, 0);
lean_inc(v_map_88_);
lean_dec_ref(v_toFunctor_82_);
v___x_89_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ScopeM_setScope___boxed), 7, 1);
lean_closure_set(v___x_89_, 0, v_scope_87_);
v___x_90_ = lean_apply_2(v_inst_83_, lean_box(0), v___x_89_);
v___f_91_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_91_, 0, v___x_90_);
v_y_92_ = lean_apply_4(v_inst_84_, lean_box(0), lean_box(0), v_x_85_, v___f_91_);
v___x_93_ = lean_apply_4(v_map_88_, lean_box(0), lean_box(0), v___f_86_, v_y_92_);
return v___x_93_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg(lean_object* v_inst_95_, lean_object* v_inst_96_, lean_object* v_inst_97_, lean_object* v_x_98_){
_start:
{
lean_object* v_toApplicative_99_; lean_object* v_toBind_100_; lean_object* v_toFunctor_101_; lean_object* v___f_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___f_105_; lean_object* v___x_106_; 
v_toApplicative_99_ = lean_ctor_get(v_inst_96_, 0);
lean_inc_ref(v_toApplicative_99_);
v_toBind_100_ = lean_ctor_get(v_inst_96_, 1);
lean_inc(v_toBind_100_);
lean_dec_ref(v_inst_96_);
v_toFunctor_101_ = lean_ctor_get(v_toApplicative_99_, 0);
lean_inc_ref(v_toFunctor_101_);
lean_dec_ref(v_toApplicative_99_);
v___f_102_ = ((lean_object*)(l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___closed__0));
v___x_103_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ScopeM_getScope___boxed), 6, 0);
lean_inc(v_inst_95_);
v___x_104_ = lean_apply_2(v_inst_95_, lean_box(0), v___x_103_);
v___f_105_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg___lam__2), 6, 5);
lean_closure_set(v___f_105_, 0, v_toFunctor_101_);
lean_closure_set(v___f_105_, 1, v_inst_95_);
lean_closure_set(v___f_105_, 2, v_inst_97_);
lean_closure_set(v___f_105_, 3, v_x_98_);
lean_closure_set(v___f_105_, 4, v___f_102_);
v___x_106_ = lean_apply_4(v_toBind_100_, lean_box(0), lean_box(0), v___x_104_, v___f_105_);
return v___x_106_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope(lean_object* v_m_107_, lean_object* v_00_u03b1_108_, lean_object* v_inst_109_, lean_object* v_inst_110_, lean_object* v_inst_111_, lean_object* v_x_112_){
_start:
{
lean_object* v___x_113_; 
v___x_113_ = l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg(v_inst_109_, v_inst_110_, v_inst_111_, v_x_112_);
return v___x_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg___lam__0(lean_object* v_x_114_, lean_object* v_____r_115_){
_start:
{
lean_inc(v_x_114_);
return v_x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg___lam__0___boxed(lean_object* v_x_116_, lean_object* v_____r_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg___lam__0(v_x_116_, v_____r_117_);
lean_dec(v_x_116_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg(lean_object* v_inst_119_, lean_object* v_inst_120_, lean_object* v_inst_121_, lean_object* v_x_122_){
_start:
{
lean_object* v_toBind_123_; lean_object* v___f_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v_toBind_123_ = lean_ctor_get(v_inst_120_, 1);
v___f_124_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_124_, 0, v_x_122_);
v___x_125_ = lean_alloc_closure((void*)(l_Lean_Compiler_LCNF_ScopeM_clearScope___boxed), 6, 0);
lean_inc(v_inst_119_);
v___x_126_ = lean_apply_2(v_inst_119_, lean_box(0), v___x_125_);
lean_inc(v_toBind_123_);
v___x_127_ = lean_apply_4(v_toBind_123_, lean_box(0), lean_box(0), v___x_126_, v___f_124_);
v___x_128_ = l_Lean_Compiler_LCNF_ScopeM_withBackTrackingScope___redArg(v_inst_119_, v_inst_120_, v_inst_121_, v___x_127_);
return v___x_128_;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_withNewScope(lean_object* v_m_129_, lean_object* v_00_u03b1_130_, lean_object* v_inst_131_, lean_object* v_inst_132_, lean_object* v_inst_133_, lean_object* v_x_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Lean_Compiler_LCNF_ScopeM_withNewScope___redArg(v_inst_131_, v_inst_132_, v_inst_133_, v_x_134_);
return v___x_135_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg(lean_object* v_k_136_, lean_object* v_t_137_){
_start:
{
if (!lean_is_scalar(v_t_137_))
{
lean_object* v_k_138_; lean_object* v_l_139_; lean_object* v_r_140_; uint8_t v___x_141_; 
v_k_138_ = lean_ctor_get(v_t_137_, 1);
v_l_139_ = lean_ctor_get(v_t_137_, 3);
v_r_140_ = lean_ctor_get(v_t_137_, 4);
v___x_141_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_136_, v_k_138_);
switch(v___x_141_)
{
case 0:
{
v_t_137_ = v_l_139_;
goto _start;
}
case 1:
{
uint8_t v___x_143_; 
v___x_143_ = 1;
return v___x_143_;
}
case 2:
{
v_t_137_ = v_r_140_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_145_; 
v___x_145_ = 0;
return v___x_145_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg___boxed(lean_object* v_k_146_, lean_object* v_t_147_){
_start:
{
uint8_t v_res_148_; lean_object* v_r_149_; 
v_res_148_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg(v_k_146_, v_t_147_);
lean_dec(v_t_147_);
lean_dec(v_k_146_);
v_r_149_ = lean_box(v_res_148_);
return v_r_149_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_isInScope___redArg(lean_object* v_fvarId_150_, lean_object* v_a_151_){
_start:
{
lean_object* v___y_153_; uint8_t v___y_154_; uint8_t v___x_155_; uint8_t v_tag_156_; lean_object* v___x_157_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_getScope___redArg(v_a_151_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
v___x_155_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg(v_fvarId_150_, v___y_153_);
lean_dec(v___y_153_);
v_tag_156_ = 0;
v___x_157_ = lean_box(v___x_155_);
struct lean_results_1 _res = {v___x_157_, v_tag_156_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_isInScope___redArg___boxed(lean_object* v_fvarId_158_, lean_object* v_a_159_, lean_object* v_a_160_){
_start:
{
lean_object* v_res_161_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_isInScope___redArg(v_fvarId_158_, v_a_159_);
v_res_161_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_161_, 0, _res.v0);
}
lean_dec(v_a_159_);
lean_dec(v_fvarId_158_);
return v_res_161_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_isInScope(lean_object* v_fvarId_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
return l_Lean_Compiler_LCNF_ScopeM_isInScope___redArg(v_fvarId_162_, v_a_163_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_isInScope___boxed(lean_object* v_fvarId_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_isInScope(v_fvarId_171_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
lean_dec(v_a_174_);
lean_dec_ref(v_a_173_);
lean_dec(v_a_172_);
lean_dec(v_fvarId_171_);
return v_res_178_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0(lean_object* v_00_u03b2_179_, lean_object* v_k_180_, lean_object* v_t_181_){
_start:
{
uint8_t v___x_182_; 
v___x_182_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___redArg(v_k_180_, v_t_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0___boxed(lean_object* v_00_u03b2_183_, lean_object* v_k_184_, lean_object* v_t_185_){
_start:
{
uint8_t v_res_186_; lean_object* v_r_187_; 
v_res_186_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Compiler_LCNF_ScopeM_isInScope_spec__0(v_00_u03b2_183_, v_k_184_, v_t_185_);
lean_dec(v_t_185_);
lean_dec(v_k_184_);
v_r_187_ = lean_box(v_res_186_);
return v_r_187_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_addToScope___redArg(lean_object* v_fvarId_188_, lean_object* v_a_189_){
_start:
{
lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; uint8_t v_tag_195_; 
v___x_191_ = lean_st_ref_take(v_a_189_);
v___x_192_ = lean_box(0);
v___x_193_ = l_Lean_FVarIdSet_insert(v___x_191_, v_fvarId_188_);
v___x_194_ = lean_st_ref_put(v_a_189_, v___x_193_);
v_tag_195_ = 0;
struct lean_results_1 _res = {v___x_192_, v_tag_195_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_addToScope___redArg___boxed(lean_object* v_fvarId_196_, lean_object* v_a_197_, lean_object* v_a_198_){
_start:
{
lean_object* v_res_199_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_addToScope___redArg(v_fvarId_196_, v_a_197_);
v_res_199_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_199_, 0, _res.v0);
}
lean_dec(v_a_197_);
return v_res_199_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_ScopeM_addToScope(lean_object* v_fvarId_200_, lean_object* v_a_201_, lean_object* v_a_202_, lean_object* v_a_203_, lean_object* v_a_204_, lean_object* v_a_205_){
_start:
{
return l_Lean_Compiler_LCNF_ScopeM_addToScope___redArg(v_fvarId_200_, v_a_201_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_ScopeM_addToScope___boxed(lean_object* v_fvarId_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v_res_216_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_ScopeM_addToScope(v_fvarId_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v_res_216_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_216_, 0, _res.v0);
}
lean_dec(v_a_214_);
lean_dec_ref(v_a_213_);
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
return v_res_216_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_ScopeM(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_ScopeM(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_CompilerM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_ScopeM(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_CompilerM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_ScopeM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_ScopeM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_ScopeM(builtin);
}
#ifdef __cplusplus
}
#endif
