// Lean compiler output
// Module: Lean.Meta.Sym.DSimp.Reduce
// Imports: public import Lean.Meta.Sym.DSimp.DSimpM import Lean.Meta.Sym.Reduce import Lean.Meta.WHNF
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
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Meta_hasSmartUnfoldingDecl(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_ConstantInfo_value_x3f(lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceProjApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceMatcherApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceZetaDelta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceBeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceZeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_beta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_beta___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_beta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_beta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDelta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDelta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDelta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDeltaAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zeta___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zeta___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zeta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpProj___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpProj___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpProj(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpProj___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpMatch___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_unfold___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_unfold___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_unfold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_unfold___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(lean_object* v_r_3_){
_start:
{
if (!lean_is_scalar(v_r_3_))
{
lean_object* v_val_5_; uint8_t v___x_6_; lean_object* v___x_7_; 
v_val_5_ = lean_ctor_get(v_r_3_, 0);
v___x_6_ = 0;
lean_inc(v_val_5_);
v___x_7_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_7_, 0, v_val_5_);
lean_ctor_set_uint8(v___x_7_, sizeof(void*)*1, v___x_6_);
return v___x_7_;
}
else
{
lean_object* v___x_4_; 
v___x_4_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___closed__0));
return v___x_4_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___boxed(lean_object* v_r_8_){
_start:
{
lean_object* v_res_9_; 
v_res_9_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v_r_8_);
lean_dec(v_r_8_);
return v_res_9_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_beta___redArg(lean_object* v_e_10_, lean_object* v_a_11_, lean_object* v_a_12_, lean_object* v_a_13_, lean_object* v_a_14_, lean_object* v_a_15_, lean_object* v_a_16_){
_start:
{
lean_object* v___y_18_; uint8_t v___y_19_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceBeta_x3f(v_e_10_, v_a_11_, v_a_12_, v_a_13_, v_a_14_, v_a_15_, v_a_16_);
v___y_18_ = _res.v0;
v___y_19_ = _res.v1;
}
if (v___y_19_ == 0)
{
lean_object* v___x_20_; uint8_t v_tag_21_; 
v___x_20_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v___y_18_);
lean_dec(v___y_18_);
v_tag_21_ = 0;
struct lean_results_1 _res = {v___x_20_, v_tag_21_};
return _res;
}
else
{
uint8_t v_tag_22_; 
v_tag_22_ = 1;
struct lean_results_1 _res = {v___y_18_, v_tag_22_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_beta___redArg___boxed(lean_object* v_e_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_beta___redArg(v_e_23_, v_a_24_, v_a_25_, v_a_26_, v_a_27_, v_a_28_, v_a_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
lean_dec(v_a_27_);
lean_dec_ref(v_a_26_);
lean_dec(v_a_25_);
lean_dec_ref(v_a_24_);
lean_dec_ref(v_e_23_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_beta(lean_object* v_e_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
return l_Lean_Meta_Sym_DSimp_beta___redArg(v_e_32_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_beta___boxed(lean_object* v_e_45_, lean_object* v_a_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_){
_start:
{
lean_object* v_res_56_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_beta(v_e_45_, v_a_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_);
v_res_56_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_56_, 0, _res.v0);
}
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec_ref(v_a_47_);
lean_dec(v_a_46_);
lean_dec_ref(v_e_45_);
return v_res_56_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg(lean_object* v_k_57_, lean_object* v_t_58_){
_start:
{
if (!lean_is_scalar(v_t_58_))
{
lean_object* v_k_59_; lean_object* v_l_60_; lean_object* v_r_61_; uint8_t v___x_62_; 
v_k_59_ = lean_ctor_get(v_t_58_, 1);
v_l_60_ = lean_ctor_get(v_t_58_, 3);
v_r_61_ = lean_ctor_get(v_t_58_, 4);
v___x_62_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_57_, v_k_59_);
switch(v___x_62_)
{
case 0:
{
v_t_58_ = v_l_60_;
goto _start;
}
case 1:
{
uint8_t v___x_64_; 
v___x_64_ = 1;
return v___x_64_;
}
case 2:
{
v_t_58_ = v_r_61_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_66_; 
v___x_66_ = 0;
return v___x_66_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg___boxed(lean_object* v_k_67_, lean_object* v_t_68_){
_start:
{
uint8_t v_res_69_; lean_object* v_r_70_; 
v_res_69_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg(v_k_67_, v_t_68_);
lean_dec(v_t_68_);
lean_dec(v_k_67_);
v_r_70_ = lean_box(v_res_69_);
return v_r_70_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___lam__0(lean_object* v_s_71_, lean_object* v___y_72_){
_start:
{
uint8_t v___x_73_; 
v___x_73_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg(v___y_72_, v_s_71_);
return v___x_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___lam__0___boxed(lean_object* v_s_74_, lean_object* v___y_75_){
_start:
{
uint8_t v_res_76_; lean_object* v_r_77_; 
v_res_76_ = l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___lam__0(v_s_74_, v___y_75_);
lean_dec(v___y_75_);
lean_dec(v_s_74_);
v_r_77_ = lean_box(v_res_76_);
return v_r_77_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDelta___redArg(lean_object* v_s_78_, lean_object* v_e_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_){
_start:
{
lean_object* v___f_87_; lean_object* v___y_88_; uint8_t v___y_89_; 
v___f_87_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_87_, 0, v_s_78_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZetaDelta_x3f(v_e_79_, v___f_87_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_);
v___y_88_ = _res.v0;
v___y_89_ = _res.v1;
}
if (v___y_89_ == 0)
{
lean_object* v___x_90_; uint8_t v_tag_91_; 
v___x_90_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v___y_88_);
lean_dec(v___y_88_);
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
else
{
uint8_t v_tag_92_; 
v_tag_92_ = 1;
struct lean_results_1 _res = {v___y_88_, v_tag_92_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDelta___redArg___boxed(lean_object* v_s_93_, lean_object* v_e_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDelta___redArg(v_s_93_, v_e_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec_ref(v_e_94_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDelta(lean_object* v_s_103_, lean_object* v_e_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
return l_Lean_Meta_Sym_DSimp_zetaDelta___redArg(v_s_103_, v_e_104_, v_a_108_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDelta___boxed(lean_object* v_s_117_, lean_object* v_e_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_){
_start:
{
lean_object* v_res_129_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDelta(v_s_117_, v_e_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_, v_a_124_, v_a_125_, v_a_126_, v_a_127_);
v_res_129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_129_, 0, _res.v0);
}
lean_dec(v_a_127_);
lean_dec_ref(v_a_126_);
lean_dec(v_a_125_);
lean_dec_ref(v_a_124_);
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
lean_dec_ref(v_e_118_);
return v_res_129_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0(lean_object* v_00_u03b2_130_, lean_object* v_k_131_, lean_object* v_t_132_){
_start:
{
uint8_t v___x_133_; 
v___x_133_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___redArg(v_k_131_, v_t_132_);
return v___x_133_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0___boxed(lean_object* v_00_u03b2_134_, lean_object* v_k_135_, lean_object* v_t_136_){
_start:
{
uint8_t v_res_137_; lean_object* v_r_138_; 
v_res_137_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_Meta_Sym_DSimp_zetaDelta_spec__0(v_00_u03b2_134_, v_k_135_, v_t_136_);
lean_dec(v_t_136_);
lean_dec(v_k_135_);
v_r_138_ = lean_box(v_res_137_);
return v_r_138_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___lam__0(lean_object* v_x_139_){
_start:
{
uint8_t v___x_140_; 
v___x_140_ = 1;
return v___x_140_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___lam__0___boxed(lean_object* v_x_141_){
_start:
{
uint8_t v_res_142_; lean_object* v_r_143_; 
v_res_142_ = l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___lam__0(v_x_141_);
lean_dec(v_x_141_);
v_r_143_ = lean_box(v_res_142_);
return v_r_143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(lean_object* v_e_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v___f_153_; lean_object* v___y_154_; uint8_t v___y_155_; 
v___f_153_ = ((lean_object*)(l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZetaDelta_x3f(v_e_145_, v___f_153_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_, v_a_151_);
v___y_154_ = _res.v0;
v___y_155_ = _res.v1;
}
if (v___y_155_ == 0)
{
lean_object* v___x_156_; uint8_t v_tag_157_; 
v___x_156_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v___y_154_);
lean_dec(v___y_154_);
v_tag_157_ = 0;
struct lean_results_1 _res = {v___x_156_, v_tag_157_};
return _res;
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
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg___boxed(lean_object* v_e_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(v_e_159_, v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v_a_165_);
lean_dec_ref(v_a_164_);
lean_dec(v_a_163_);
lean_dec_ref(v_a_162_);
lean_dec(v_a_161_);
lean_dec_ref(v_a_160_);
lean_dec_ref(v_e_159_);
return v_res_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zetaDeltaAll(lean_object* v_e_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_, lean_object* v_a_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_){
_start:
{
return l_Lean_Meta_Sym_DSimp_zetaDeltaAll___redArg(v_e_168_, v_a_172_, v_a_173_, v_a_174_, v_a_175_, v_a_176_, v_a_177_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zetaDeltaAll___boxed(lean_object* v_e_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zetaDeltaAll(v_e_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_, v_a_188_, v_a_189_, v_a_190_);
v_res_192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_192_, 0, _res.v0);
}
lean_dec(v_a_190_);
lean_dec_ref(v_a_189_);
lean_dec(v_a_188_);
lean_dec_ref(v_a_187_);
lean_dec(v_a_186_);
lean_dec_ref(v_a_185_);
lean_dec(v_a_184_);
lean_dec_ref(v_a_183_);
lean_dec(v_a_182_);
lean_dec_ref(v_e_181_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zeta___redArg(lean_object* v_e_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_){
_start:
{
lean_object* v___y_201_; uint8_t v___y_202_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZeta_x3f(v_e_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
lean_object* v___x_203_; uint8_t v_tag_204_; 
v___x_203_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v___y_201_);
lean_dec(v___y_201_);
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
else
{
uint8_t v_tag_205_; 
v_tag_205_ = 1;
struct lean_results_1 _res = {v___y_201_, v_tag_205_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zeta___redArg___boxed(lean_object* v_e_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zeta___redArg(v_e_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v_a_212_);
lean_dec_ref(v_a_211_);
lean_dec(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
lean_dec_ref(v_e_206_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_zeta(lean_object* v_e_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
return l_Lean_Meta_Sym_DSimp_zeta___redArg(v_e_215_, v_a_219_, v_a_220_, v_a_221_, v_a_222_, v_a_223_, v_a_224_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_zeta___boxed(lean_object* v_e_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_zeta(v_e_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_, v_a_236_, v_a_237_);
v_res_239_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_239_, 0, _res.v0);
}
lean_dec(v_a_237_);
lean_dec_ref(v_a_236_);
lean_dec(v_a_235_);
lean_dec_ref(v_a_234_);
lean_dec(v_a_233_);
lean_dec_ref(v_a_232_);
lean_dec(v_a_231_);
lean_dec_ref(v_a_230_);
lean_dec(v_a_229_);
lean_dec_ref(v_e_228_);
return v_res_239_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpProj___redArg(lean_object* v_e_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_){
_start:
{
lean_object* v___y_248_; uint8_t v___y_249_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceProjApp_x3f(v_e_240_, v_a_241_, v_a_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_);
v___y_248_ = _res.v0;
v___y_249_ = _res.v1;
}
if (v___y_249_ == 0)
{
lean_object* v___x_250_; uint8_t v_tag_251_; 
v___x_250_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v___y_248_);
lean_dec(v___y_248_);
v_tag_251_ = 0;
struct lean_results_1 _res = {v___x_250_, v_tag_251_};
return _res;
}
else
{
uint8_t v_tag_252_; 
v_tag_252_ = 1;
struct lean_results_1 _res = {v___y_248_, v_tag_252_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpProj___redArg___boxed(lean_object* v_e_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_){
_start:
{
lean_object* v_res_261_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpProj___redArg(v_e_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_, v_a_258_, v_a_259_);
v_res_261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_261_, 0, _res.v0);
}
lean_dec(v_a_259_);
lean_dec_ref(v_a_258_);
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
return v_res_261_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpProj(lean_object* v_e_262_, lean_object* v_a_263_, lean_object* v_a_264_, lean_object* v_a_265_, lean_object* v_a_266_, lean_object* v_a_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
return l_Lean_Meta_Sym_DSimp_dsimpProj___redArg(v_e_262_, v_a_266_, v_a_267_, v_a_268_, v_a_269_, v_a_270_, v_a_271_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpProj___boxed(lean_object* v_e_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
lean_object* v_res_286_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpProj(v_e_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_, v_a_284_);
v_res_286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_286_, 0, _res.v0);
}
lean_dec(v_a_284_);
lean_dec_ref(v_a_283_);
lean_dec(v_a_282_);
lean_dec_ref(v_a_281_);
lean_dec(v_a_280_);
lean_dec_ref(v_a_279_);
lean_dec(v_a_278_);
lean_dec_ref(v_a_277_);
lean_dec(v_a_276_);
return v_res_286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(lean_object* v_e_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_){
_start:
{
lean_object* v___y_295_; uint8_t v___y_296_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceMatcherApp_x3f(v_e_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
lean_object* v___x_297_; uint8_t v_tag_298_; 
v___x_297_ = l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f(v___y_295_);
lean_dec(v___y_295_);
v_tag_298_ = 0;
struct lean_results_1 _res = {v___x_297_, v_tag_298_};
return _res;
}
else
{
uint8_t v_tag_299_; 
v_tag_299_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_299_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg___boxed(lean_object* v_e_300_, lean_object* v_a_301_, lean_object* v_a_302_, lean_object* v_a_303_, lean_object* v_a_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
lean_object* v_res_308_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(v_e_300_, v_a_301_, v_a_302_, v_a_303_, v_a_304_, v_a_305_, v_a_306_);
v_res_308_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_308_, 0, _res.v0);
}
lean_dec(v_a_306_);
lean_dec_ref(v_a_305_);
lean_dec(v_a_304_);
lean_dec_ref(v_a_303_);
lean_dec(v_a_302_);
lean_dec_ref(v_a_301_);
lean_dec_ref(v_e_300_);
return v_res_308_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpMatch(lean_object* v_e_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
return l_Lean_Meta_Sym_DSimp_dsimpMatch___redArg(v_e_309_, v_a_313_, v_a_314_, v_a_315_, v_a_316_, v_a_317_, v_a_318_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpMatch___boxed(lean_object* v_e_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_){
_start:
{
lean_object* v_res_333_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpMatch(v_e_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_, v_a_329_, v_a_330_, v_a_331_);
v_res_333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_333_, 0, _res.v0);
}
lean_dec(v_a_331_);
lean_dec_ref(v_a_330_);
lean_dec(v_a_329_);
lean_dec_ref(v_a_328_);
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
lean_dec_ref(v_e_322_);
return v_res_333_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_unfold___redArg(lean_object* v_declNames_334_, lean_object* v_e_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_){
_start:
{
lean_object* v___x_343_; 
v___x_343_ = l_Lean_Expr_getAppFn(v_e_335_);
if (lean_ptr_tag(v___x_343_) == 4)
{
lean_object* v_declName_344_; uint8_t v___x_345_; lean_object* v___y_347_; lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v___y_350_; lean_object* v___y_351_; lean_object* v___y_352_; 
v_declName_344_ = lean_ctor_get(v___x_343_, 0);
lean_inc(v_declName_344_);
lean_dec_ref_known(v___x_343_, 2);
v___x_345_ = l_Lean_NameSet_contains(v_declNames_334_, v_declName_344_);
if (v___x_345_ == 0)
{
lean_object* v___x_365_; uint8_t v_tag_366_; 
lean_dec(v_declName_344_);
lean_dec_ref(v_e_335_);
v___x_365_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_365_, 0, v___x_345_);
v_tag_366_ = 0;
struct lean_results_1 _res = {v___x_365_, v_tag_366_};
return _res;
}
else
{
lean_object* v___x_367_; lean_object* v_env_368_; uint8_t v___x_369_; 
v___x_367_ = lean_st_ref_get(v_a_341_);
v_env_368_ = lean_ctor_get(v___x_367_, 0);
lean_inc_ref(v_env_368_);
lean_dec(v___x_367_);
lean_inc(v_declName_344_);
v___x_369_ = l_Lean_Meta_hasSmartUnfoldingDecl(v_env_368_, v_declName_344_);
if (v___x_369_ == 0)
{
lean_object* v___x_373_; 
v___x_373_ = l_Lean_Environment_find_x3f(v_env_368_, v_declName_344_, v___x_369_);
lean_dec(v_declName_344_);
lean_dec_ref(v_env_368_);
if (!lean_is_scalar(v___x_373_))
{
lean_object* v_val_374_; lean_object* v___x_375_; 
v_val_374_ = lean_ctor_get(v___x_373_, 0);
lean_inc(v_val_374_);
lean_dec_ref_known(v___x_373_, 1);
v___x_375_ = l_Lean_ConstantInfo_value_x3f(v_val_374_, v___x_369_);
if (lean_obj_tag(v___x_375_) == 1)
{
lean_object* v_val_376_; lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___x_379_; 
v_val_376_ = lean_ctor_get(v___x_375_, 0);
lean_inc(v_val_376_);
lean_dec_ref_known(v___x_375_, 1);
v___x_377_ = l_Lean_Expr_getAppNumArgs(v_e_335_);
v___x_378_ = l_Lean_Expr_getNumHeadLambdas(v_val_376_);
lean_dec(v_val_376_);
v___x_379_ = lean_nat_dec_lt(v___x_377_, v___x_378_);
lean_dec(v___x_378_);
lean_dec(v___x_377_);
if (v___x_379_ == 0)
{
v___y_347_ = v_a_336_;
v___y_348_ = v_a_337_;
v___y_349_ = v_a_338_;
v___y_350_ = v_a_339_;
v___y_351_ = v_a_340_;
v___y_352_ = v_a_341_;
goto v___jp_346_;
}
else
{
lean_object* v___x_380_; uint8_t v_tag_381_; 
lean_dec_ref(v_e_335_);
v___x_380_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_380_, 0, v___x_369_);
v_tag_381_ = 0;
struct lean_results_1 _res = {v___x_380_, v_tag_381_};
return _res;
}
}
else
{
lean_dec(v___x_375_);
lean_dec_ref(v_e_335_);
goto v___jp_370_;
}
}
else
{
lean_dec_ref(v_e_335_);
goto v___jp_370_;
}
}
else
{
lean_dec_ref(v_env_368_);
lean_dec(v_declName_344_);
v___y_347_ = v_a_336_;
v___y_348_ = v_a_337_;
v___y_349_ = v_a_338_;
v___y_350_ = v_a_339_;
v___y_351_ = v_a_340_;
v___y_352_ = v_a_341_;
goto v___jp_346_;
}
v___jp_370_:
{
lean_object* v___x_371_; uint8_t v_tag_372_; 
v___x_371_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_371_, 0, v___x_369_);
v_tag_372_ = 0;
struct lean_results_1 _res = {v___x_371_, v_tag_372_};
return _res;
}
}
v___jp_346_:
{
lean_object* v___y_353_; uint8_t v___y_354_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v_e_335_, v___x_345_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
if (lean_obj_tag(v___y_353_) == 1)
{
lean_object* v_val_355_; lean_object* v___y_356_; uint8_t v___y_357_; 
v_val_355_ = lean_ctor_get(v___y_353_, 0);
lean_inc(v_val_355_);
lean_dec_ref_known(v___y_353_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_val_355_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
uint8_t v___x_358_; lean_object* v___x_359_; uint8_t v_tag_360_; 
v___x_358_ = 0;
v___x_359_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_359_, 0, v___y_356_);
lean_ctor_set_uint8(v___x_359_, sizeof(void*)*1, v___x_358_);
v_tag_360_ = 0;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
else
{
uint8_t v_tag_361_; 
v_tag_361_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_361_};
return _res;
}
}
else
{
lean_object* v___x_362_; uint8_t v_tag_363_; 
lean_dec(v___y_353_);
v___x_362_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___closed__0));
v_tag_363_ = 0;
struct lean_results_1 _res = {v___x_362_, v_tag_363_};
return _res;
}
}
else
{
uint8_t v_tag_364_; 
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_364_};
return _res;
}
}
}
else
{
lean_object* v___x_382_; uint8_t v_tag_383_; 
lean_dec_ref(v___x_343_);
lean_dec_ref(v_e_335_);
v___x_382_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_Reduce_0__Lean_Meta_Sym_DSimp_ofReduce_x3f___closed__0));
v_tag_383_ = 0;
struct lean_results_1 _res = {v___x_382_, v_tag_383_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_unfold___redArg___boxed(lean_object* v_declNames_384_, lean_object* v_e_385_, lean_object* v_a_386_, lean_object* v_a_387_, lean_object* v_a_388_, lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v_a_391_, lean_object* v_a_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_unfold___redArg(v_declNames_384_, v_e_385_, v_a_386_, v_a_387_, v_a_388_, v_a_389_, v_a_390_, v_a_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
lean_dec(v_a_391_);
lean_dec_ref(v_a_390_);
lean_dec(v_a_389_);
lean_dec_ref(v_a_388_);
lean_dec(v_a_387_);
lean_dec_ref(v_a_386_);
lean_dec(v_declNames_384_);
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_unfold(lean_object* v_declNames_394_, lean_object* v_e_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
return l_Lean_Meta_Sym_DSimp_unfold___redArg(v_declNames_394_, v_e_395_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_unfold___boxed(lean_object* v_declNames_408_, lean_object* v_e_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_){
_start:
{
lean_object* v_res_420_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_unfold(v_declNames_408_, v_e_409_, v_a_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_);
v_res_420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_420_, 0, _res.v0);
}
lean_dec(v_a_418_);
lean_dec_ref(v_a_417_);
lean_dec(v_a_416_);
lean_dec_ref(v_a_415_);
lean_dec(v_a_414_);
lean_dec_ref(v_a_413_);
lean_dec(v_a_412_);
lean_dec_ref(v_a_411_);
lean_dec(v_a_410_);
lean_dec(v_declNames_408_);
return v_res_420_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_DSimp_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_DSimp_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_DSimp_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_DSimp_Reduce(builtin);
}
#ifdef __cplusplus
}
#endif
