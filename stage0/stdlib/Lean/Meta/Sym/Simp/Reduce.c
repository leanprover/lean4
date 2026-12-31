// Lean compiler output
// Module: Lean.Meta.Sym.Simp.Reduce
// Imports: public import Lean.Meta.Sym.Simp.SimpM import Lean.Meta.Sym.Reduce import Lean.Meta.Sym.InferType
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
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_reduceZetaDelta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceMatcherApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceBeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceZeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceProjApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_beta___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_beta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_beta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zeta___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zeta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Simp_zetaDelta___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDelta___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDelta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDelta___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDelta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDelta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDeltaAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceProj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceProj___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceMatcher___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceMatcher___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceMatcher(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceMatcher___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(lean_object* v_r_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
if (lean_obj_tag(v_r_3_) == 1)
{
lean_object* v_val_11_; lean_object* v___y_12_; uint8_t v___y_13_; 
v_val_11_ = lean_ctor_get(v_r_3_, 0);
lean_inc_n(v_val_11_, 2);
lean_dec_ref_known(v_r_3_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_mkEqRefl(v_val_11_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
if (v___y_13_ == 0)
{
uint8_t v___x_14_; lean_object* v___x_15_; uint8_t v_tag_16_; 
v___x_14_ = 0;
v___x_15_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_15_, 0, v_val_11_);
lean_ctor_set(v___x_15_, 1, v___y_12_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2, v___x_14_);
lean_ctor_set_uint8(v___x_15_, sizeof(void*)*2 + 1, v___x_14_);
v_tag_16_ = 0;
struct lean_results_1 _res = {v___x_15_, v_tag_16_};
return _res;
}
else
{
uint8_t v_tag_17_; 
lean_dec(v_val_11_);
v_tag_17_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_17_};
return _res;
}
}
else
{
lean_object* v___x_18_; uint8_t v_tag_19_; 
lean_dec(v_r_3_);
v___x_18_ = ((lean_object*)(l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f___closed__0));
v_tag_19_ = 0;
struct lean_results_1 _res = {v___x_18_, v_tag_19_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f___boxed(lean_object* v_r_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v_r_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_beta___redArg(lean_object* v_e_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v___y_37_; uint8_t v___y_38_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceBeta_x3f(v_e_29_, v_a_30_, v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v___y_37_, v_a_30_, v_a_31_, v_a_32_, v_a_33_, v_a_34_, v_a_35_);
}
else
{
uint8_t v_tag_41_; 
v_tag_41_ = 1;
struct lean_results_1 _res = {v___y_37_, v_tag_41_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_beta___redArg___boxed(lean_object* v_e_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_){
_start:
{
lean_object* v_res_50_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_beta___redArg(v_e_42_, v_a_43_, v_a_44_, v_a_45_, v_a_46_, v_a_47_, v_a_48_);
v_res_50_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_50_, 0, _res.v0);
}
lean_dec(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec(v_a_46_);
lean_dec_ref(v_a_45_);
lean_dec(v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec_ref(v_e_42_);
return v_res_50_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_beta(lean_object* v_e_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
return l_Lean_Meta_Sym_Simp_beta___redArg(v_e_51_, v_a_55_, v_a_56_, v_a_57_, v_a_58_, v_a_59_, v_a_60_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_beta___boxed(lean_object* v_e_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_beta(v_e_64_, v_a_65_, v_a_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_, v_a_72_, v_a_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v_a_73_);
lean_dec_ref(v_a_72_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
lean_dec(v_a_65_);
lean_dec_ref(v_e_64_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zeta___redArg(lean_object* v_e_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_){
_start:
{
lean_object* v___y_84_; uint8_t v___y_85_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZeta_x3f(v_e_76_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
if (v___y_85_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v___y_84_, v_a_77_, v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_);
}
else
{
uint8_t v_tag_88_; 
v_tag_88_ = 1;
struct lean_results_1 _res = {v___y_84_, v_tag_88_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zeta___redArg___boxed(lean_object* v_e_89_, lean_object* v_a_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zeta___redArg(v_e_89_, v_a_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_);
v_res_97_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_97_, 0, _res.v0);
}
lean_dec(v_a_95_);
lean_dec_ref(v_a_94_);
lean_dec(v_a_93_);
lean_dec_ref(v_a_92_);
lean_dec(v_a_91_);
lean_dec_ref(v_a_90_);
lean_dec_ref(v_e_89_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zeta(lean_object* v_e_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_){
_start:
{
return l_Lean_Meta_Sym_Simp_zeta___redArg(v_e_98_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zeta___boxed(lean_object* v_e_111_, lean_object* v_a_112_, lean_object* v_a_113_, lean_object* v_a_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zeta(v_e_111_, v_a_112_, v_a_113_, v_a_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v_a_120_);
lean_dec_ref(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
lean_dec(v_a_114_);
lean_dec_ref(v_a_113_);
lean_dec(v_a_112_);
lean_dec_ref(v_e_111_);
return v_res_122_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg(lean_object* v_k_123_, lean_object* v_t_124_){
_start:
{
if (!lean_is_scalar(v_t_124_))
{
lean_object* v_k_125_; lean_object* v_l_126_; lean_object* v_r_127_; uint8_t v___x_128_; 
v_k_125_ = lean_ctor_get(v_t_124_, 1);
v_l_126_ = lean_ctor_get(v_t_124_, 3);
v_r_127_ = lean_ctor_get(v_t_124_, 4);
v___x_128_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_123_, v_k_125_);
switch(v___x_128_)
{
case 0:
{
v_t_124_ = v_l_126_;
goto _start;
}
case 1:
{
uint8_t v___x_130_; 
v___x_130_ = 1;
return v___x_130_;
}
case 2:
{
v_t_124_ = v_r_127_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_132_; 
v___x_132_ = 0;
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg___boxed(lean_object* v_k_133_, lean_object* v_t_134_){
_start:
{
uint8_t v_res_135_; lean_object* v_r_136_; 
v_res_135_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg(v_k_133_, v_t_134_);
lean_dec(v_t_134_);
lean_dec(v_k_133_);
v_r_136_ = lean_box(v_res_135_);
return v_r_136_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Simp_zetaDelta___redArg___lam__0(lean_object* v_s_137_, lean_object* v___y_138_){
_start:
{
uint8_t v___x_139_; 
v___x_139_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg(v___y_138_, v_s_137_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDelta___redArg___lam__0___boxed(lean_object* v_s_140_, lean_object* v___y_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = l_Lean_Meta_Sym_Simp_zetaDelta___redArg___lam__0(v_s_140_, v___y_141_);
lean_dec(v___y_141_);
lean_dec(v_s_140_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDelta___redArg(lean_object* v_s_144_, lean_object* v_e_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v___f_153_; lean_object* v___y_154_; uint8_t v___y_155_; 
v___f_153_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_Simp_zetaDelta___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_153_, 0, v_s_144_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZetaDelta_x3f(v_e_145_, v___f_153_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
if (v___y_155_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v___y_154_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
}
else
{
uint8_t v_tag_158_; 
v_tag_158_ = 1;
struct lean_results_1 _res = {v___y_154_, v_tag_158_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDelta___redArg___boxed(lean_object* v_s_159_, lean_object* v_e_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zetaDelta___redArg(v_s_159_, v_e_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_);
v_res_168_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_168_, 0, _res.v0);
}
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec_ref(v_a_161_);
lean_dec_ref(v_e_160_);
return v_res_168_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDelta(lean_object* v_s_169_, lean_object* v_e_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
return l_Lean_Meta_Sym_Simp_zetaDelta___redArg(v_s_169_, v_e_170_, v_a_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDelta___boxed(lean_object* v_s_183_, lean_object* v_e_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_){
_start:
{
lean_object* v_res_195_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zetaDelta(v_s_183_, v_e_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_);
v_res_195_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_195_, 0, _res.v0);
}
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec_ref(v_a_190_);
lean_dec(v_a_189_);
lean_dec_ref(v_a_188_);
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_e_184_);
return v_res_195_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0(lean_object* v_00_u03b2_196_, lean_object* v_k_197_, lean_object* v_t_198_){
_start:
{
uint8_t v___x_199_; 
v___x_199_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___redArg(v_k_197_, v_t_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0___boxed(lean_object* v_00_u03b2_200_, lean_object* v_k_201_, lean_object* v_t_202_){
_start:
{
uint8_t v_res_203_; lean_object* v_r_204_; 
v_res_203_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_Simp_zetaDelta_spec__0(v_00_u03b2_200_, v_k_201_, v_t_202_);
lean_dec(v_t_202_);
lean_dec(v_k_201_);
v_r_204_ = lean_box(v_res_203_);
return v_r_204_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___lam__0(lean_object* v_x_205_){
_start:
{
uint8_t v___x_206_; 
v___x_206_ = 1;
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___lam__0___boxed(lean_object* v_x_207_){
_start:
{
uint8_t v_res_208_; lean_object* v_r_209_; 
v_res_208_ = l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___lam__0(v_x_207_);
lean_dec(v_x_207_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(lean_object* v_e_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_){
_start:
{
lean_object* v___f_219_; lean_object* v___y_220_; uint8_t v___y_221_; 
v___f_219_ = ((lean_object*)(l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZetaDelta_x3f(v_e_211_, v___f_219_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_);
v___y_220_ = _res.v0;
v___y_221_ = _res.v1;
}
if (v___y_221_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v___y_220_, v_a_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_);
}
else
{
uint8_t v_tag_224_; 
v_tag_224_ = 1;
struct lean_results_1 _res = {v___y_220_, v_tag_224_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg___boxed(lean_object* v_e_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_){
_start:
{
lean_object* v_res_233_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(v_e_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_);
v_res_233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_233_, 0, _res.v0);
}
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
lean_dec(v_a_229_);
lean_dec_ref(v_a_228_);
lean_dec(v_a_227_);
lean_dec_ref(v_a_226_);
lean_dec_ref(v_e_225_);
return v_res_233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_zetaDeltaAll(lean_object* v_e_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
return l_Lean_Meta_Sym_Simp_zetaDeltaAll___redArg(v_e_234_, v_a_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_, v_a_243_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_zetaDeltaAll___boxed(lean_object* v_e_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_zetaDeltaAll(v_e_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v_a_256_);
lean_dec_ref(v_a_255_);
lean_dec(v_a_254_);
lean_dec_ref(v_a_253_);
lean_dec(v_a_252_);
lean_dec_ref(v_a_251_);
lean_dec(v_a_250_);
lean_dec_ref(v_a_249_);
lean_dec(v_a_248_);
lean_dec_ref(v_e_247_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceProj___redArg(lean_object* v_e_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_){
_start:
{
lean_object* v___y_267_; uint8_t v___y_268_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceProjApp_x3f(v_e_259_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
v___y_267_ = _res.v0;
v___y_268_ = _res.v1;
}
if (v___y_268_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v___y_267_, v_a_260_, v_a_261_, v_a_262_, v_a_263_, v_a_264_, v_a_265_);
}
else
{
uint8_t v_tag_271_; 
v_tag_271_ = 1;
struct lean_results_1 _res = {v___y_267_, v_tag_271_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceProj___redArg___boxed(lean_object* v_e_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceProj___redArg(v_e_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_);
v_res_280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_280_, 0, _res.v0);
}
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
lean_dec_ref(v_a_275_);
lean_dec(v_a_274_);
lean_dec_ref(v_a_273_);
return v_res_280_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceProj(lean_object* v_e_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
return l_Lean_Meta_Sym_Simp_reduceProj___redArg(v_e_281_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceProj___boxed(lean_object* v_e_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_){
_start:
{
lean_object* v_res_305_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceProj(v_e_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_, v_a_300_, v_a_301_, v_a_302_, v_a_303_);
v_res_305_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_305_, 0, _res.v0);
}
lean_dec(v_a_303_);
lean_dec_ref(v_a_302_);
lean_dec(v_a_301_);
lean_dec_ref(v_a_300_);
lean_dec(v_a_299_);
lean_dec_ref(v_a_298_);
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_a_295_);
return v_res_305_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceMatcher___redArg(lean_object* v_e_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
lean_object* v___y_314_; uint8_t v___y_315_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceMatcherApp_x3f(v_e_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
if (v___y_315_ == 0)
{
return l___private_Lean_Meta_Sym_Simp_Reduce_0__Lean_Meta_Sym_Simp_ofReduce_x3f(v___y_314_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
}
else
{
uint8_t v_tag_318_; 
v_tag_318_ = 1;
struct lean_results_1 _res = {v___y_314_, v_tag_318_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceMatcher___redArg___boxed(lean_object* v_e_319_, lean_object* v_a_320_, lean_object* v_a_321_, lean_object* v_a_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceMatcher___redArg(v_e_319_, v_a_320_, v_a_321_, v_a_322_, v_a_323_, v_a_324_, v_a_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_a_322_);
lean_dec(v_a_321_);
lean_dec_ref(v_a_320_);
lean_dec_ref(v_e_319_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Simp_reduceMatcher(lean_object* v_e_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_){
_start:
{
return l_Lean_Meta_Sym_Simp_reduceMatcher___redArg(v_e_328_, v_a_332_, v_a_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Simp_reduceMatcher___boxed(lean_object* v_e_341_, lean_object* v_a_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_res_352_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Simp_reduceMatcher(v_e_341_, v_a_342_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_, v_a_350_);
v_res_352_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_352_, 0, _res.v0);
}
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
lean_dec(v_a_348_);
lean_dec_ref(v_a_347_);
lean_dec(v_a_346_);
lean_dec_ref(v_a_345_);
lean_dec(v_a_344_);
lean_dec_ref(v_a_343_);
lean_dec(v_a_342_);
lean_dec_ref(v_e_341_);
return v_res_352_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Simp_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Simp_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_Simp_SimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InferType(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Simp_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InferType(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Simp_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Simp_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Simp_Reduce(builtin);
}
#ifdef __cplusplus
}
#endif
