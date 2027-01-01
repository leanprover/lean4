// Lean compiler output
// Module: Lean.Meta.MatchUtil
// Imports: public import Lean.Util.Recognizers public import Lean.Meta.CtorRecognizer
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
uint8_t l_Lean_Expr_isFalse(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_testHelper(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_testHelper___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHelper_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchHelper_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHelper_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchHelper_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchEq_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l_Lean_Meta_matchEq_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_matchEq_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_matchEq_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchEq_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l_Lean_Meta_matchEq_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_matchEq_x3f___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEq_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchHEq_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l_Lean_Meta_matchHEq_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_matchHEq_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_matchHEq_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchHEq_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l_Lean_Meta_matchHEq_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_matchHEq_x3f___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHEq_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchHEq_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchHEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEqHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchEqHEq_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEqHEqLHS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchEqHEqLHS_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchFalse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchFalse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchNot_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l_Lean_Meta_matchNot_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_matchNot_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_matchNot_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchNot_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l_Lean_Meta_matchNot_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_matchNot_x3f___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNot_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchNot_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNot_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchNot_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_matchNe_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Ne"};
static const lean_object* l_Lean_Meta_matchNe_x3f___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_matchNe_x3f___lam__0___closed__0_value;
static const lean_ctor_object l_Lean_Meta_matchNe_x3f___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_matchNe_x3f___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(161, 247, 70, 70, 118, 145, 235, 92)}};
static const lean_object* l_Lean_Meta_matchNe_x3f___lam__0___closed__1 = (const lean_object*)&l_Lean_Meta_matchNe_x3f___lam__0___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNe_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchNe_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchNe_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_matchConstructorApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_testHelper(lean_object* v_e_1_, lean_object* v_p_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_){
_start:
{
lean_object* v___x_8_; 
lean_inc_ref(v_p_2_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
lean_inc_ref(v_e_1_);
v___x_8_ = lean_apply_6(v_p_2_, v_e_1_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, lean_box(0));
if (lean_ptr_tag(v___x_8_) == 0)
{
lean_object* v_a_9_; uint8_t v___x_10_; 
v_a_9_ = lean_ctor_get(v___x_8_, 0);
lean_inc(v_a_9_);
v___x_10_ = lean_unbox(v_a_9_);
lean_dec(v_a_9_);
if (v___x_10_ == 0)
{
lean_object* v___x_11_; 
lean_dec_ref_known(v___x_8_, 1);
v___x_11_ = lean_whnf(v_e_1_, v_a_3_, v_a_4_, v_a_5_, v_a_6_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v_a_12_; lean_object* v___x_13_; 
v_a_12_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_12_);
lean_dec_ref_known(v___x_11_, 1);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc_ref(v_a_3_);
v___x_13_ = lean_apply_6(v_p_2_, v_a_12_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_13_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_13_);
lean_dec_ref(v___x_13_);
return _res;
}
else
{
lean_object* v_a_14_; uint8_t v_tag_15_; 
lean_dec_ref(v_p_2_);
v_a_14_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_15_ = 1;
struct lean_results_1 _res = {v_a_14_, v_tag_15_};
return _res;
}
}
else
{
lean_dec_ref(v_p_2_);
lean_dec_ref(v_e_1_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_8_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_8_);
lean_dec_ref(v___x_8_);
return _res;
}
}
else
{
lean_dec_ref(v_p_2_);
lean_dec_ref(v_e_1_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_8_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_8_);
lean_dec_ref(v___x_8_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_testHelper___boxed(lean_object* v_e_16_, lean_object* v_p_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_){
_start:
{
lean_object* v_res_23_; 
{
struct lean_results_1 _res = l_Lean_Meta_testHelper(v_e_16_, v_p_17_, v_a_18_, v_a_19_, v_a_20_, v_a_21_);
v_res_23_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_23_, 0, _res.v0);
}
lean_dec(v_a_21_);
lean_dec_ref(v_a_20_);
lean_dec(v_a_19_);
lean_dec_ref(v_a_18_);
return v_res_23_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHelper_x3f___redArg(lean_object* v_e_24_, lean_object* v_p_x3f_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_){
_start:
{
lean_object* v___x_31_; 
lean_inc_ref(v_p_x3f_25_);
lean_inc(v_a_29_);
lean_inc_ref(v_a_28_);
lean_inc(v_a_27_);
lean_inc_ref(v_a_26_);
lean_inc_ref(v_e_24_);
v___x_31_ = lean_apply_6(v_p_x3f_25_, v_e_24_, v_a_26_, v_a_27_, v_a_28_, v_a_29_, lean_box(0));
if (lean_ptr_tag(v___x_31_) == 0)
{
lean_object* v_a_32_; 
v_a_32_ = lean_ctor_get(v___x_31_, 0);
lean_inc(v_a_32_);
if (lean_obj_tag(v_a_32_) == 0)
{
lean_object* v___x_33_; 
lean_dec_ref_known(v___x_31_, 1);
v___x_33_ = lean_whnf(v_e_24_, v_a_26_, v_a_27_, v_a_28_, v_a_29_);
if (lean_ptr_tag(v___x_33_) == 0)
{
lean_object* v_a_34_; lean_object* v___x_35_; 
v_a_34_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_a_34_);
lean_dec_ref_known(v___x_33_, 1);
lean_inc(v_a_29_);
lean_inc_ref(v_a_28_);
lean_inc(v_a_27_);
lean_inc_ref(v_a_26_);
v___x_35_ = lean_apply_6(v_p_x3f_25_, v_a_34_, v_a_26_, v_a_27_, v_a_28_, v_a_29_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_35_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_35_);
lean_dec_ref(v___x_35_);
return _res;
}
else
{
lean_object* v_a_36_; uint8_t v_tag_37_; 
lean_dec_ref(v_p_x3f_25_);
v_a_36_ = lean_ctor_get(v___x_33_, 0);
lean_inc(v_a_36_);
lean_dec_ref_known(v___x_33_, 1);
v_tag_37_ = 1;
struct lean_results_1 _res = {v_a_36_, v_tag_37_};
return _res;
}
}
else
{
lean_dec(v_a_32_);
lean_dec_ref(v_p_x3f_25_);
lean_dec_ref(v_e_24_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_31_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_31_);
lean_dec_ref(v___x_31_);
return _res;
}
}
else
{
lean_dec_ref(v_p_x3f_25_);
lean_dec_ref(v_e_24_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_31_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_31_);
lean_dec_ref(v___x_31_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchHelper_x3f___redArg___boxed(lean_object* v_e_38_, lean_object* v_p_x3f_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_){
_start:
{
lean_object* v_res_45_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHelper_x3f___redArg(v_e_38_, v_p_x3f_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_);
v_res_45_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_45_, 0, _res.v0);
}
lean_dec(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec(v_a_41_);
lean_dec_ref(v_a_40_);
return v_res_45_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHelper_x3f(lean_object* v_00_u03b1_46_, lean_object* v_e_47_, lean_object* v_p_x3f_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_){
_start:
{
lean_object* v___x_54_; 
lean_inc_ref(v_p_x3f_48_);
lean_inc(v_a_52_);
lean_inc_ref(v_a_51_);
lean_inc(v_a_50_);
lean_inc_ref(v_a_49_);
lean_inc_ref(v_e_47_);
v___x_54_ = lean_apply_6(v_p_x3f_48_, v_e_47_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, lean_box(0));
if (lean_ptr_tag(v___x_54_) == 0)
{
lean_object* v_a_55_; 
v_a_55_ = lean_ctor_get(v___x_54_, 0);
lean_inc(v_a_55_);
if (lean_obj_tag(v_a_55_) == 0)
{
lean_object* v___x_56_; 
lean_dec_ref_known(v___x_54_, 1);
v___x_56_ = lean_whnf(v_e_47_, v_a_49_, v_a_50_, v_a_51_, v_a_52_);
if (lean_ptr_tag(v___x_56_) == 0)
{
lean_object* v_a_57_; lean_object* v___x_58_; 
v_a_57_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_a_57_);
lean_dec_ref_known(v___x_56_, 1);
lean_inc(v_a_52_);
lean_inc_ref(v_a_51_);
lean_inc(v_a_50_);
lean_inc_ref(v_a_49_);
v___x_58_ = lean_apply_6(v_p_x3f_48_, v_a_57_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
}
else
{
lean_object* v_a_59_; uint8_t v_tag_60_; 
lean_dec_ref(v_p_x3f_48_);
v_a_59_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_a_59_);
lean_dec_ref_known(v___x_56_, 1);
v_tag_60_ = 1;
struct lean_results_1 _res = {v_a_59_, v_tag_60_};
return _res;
}
}
else
{
lean_dec(v_a_55_);
lean_dec_ref(v_p_x3f_48_);
lean_dec_ref(v_e_47_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_54_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_54_);
lean_dec_ref(v___x_54_);
return _res;
}
}
else
{
lean_dec_ref(v_p_x3f_48_);
lean_dec_ref(v_e_47_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_54_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_54_);
lean_dec_ref(v___x_54_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchHelper_x3f___boxed(lean_object* v_00_u03b1_61_, lean_object* v_e_62_, lean_object* v_p_x3f_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHelper_x3f(v_00_u03b1_61_, v_e_62_, v_p_x3f_63_, v_a_64_, v_a_65_, v_a_66_, v_a_67_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v_a_67_);
lean_dec_ref(v_a_66_);
lean_dec(v_a_65_);
lean_dec_ref(v_a_64_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEq_x3f___lam__0(lean_object* v_e_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; uint8_t v___x_81_; 
v___x_79_ = ((lean_object*)(l_Lean_Meta_matchEq_x3f___lam__0___closed__1));
v___x_80_ = lean_unsigned_to_nat(3u);
v___x_81_ = l_Lean_Expr_isAppOfArity(v_e_73_, v___x_79_, v___x_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; uint8_t v_tag_83_; 
v___x_82_ = lean_box(0);
v_tag_83_ = 0;
struct lean_results_1 _res = {v___x_82_, v_tag_83_};
return _res;
}
else
{
lean_object* v___x_84_; lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; lean_object* v___x_88_; lean_object* v___x_89_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v_tag_92_; 
v___x_84_ = l_Lean_Expr_appFn_x21(v_e_73_);
v___x_85_ = l_Lean_Expr_appFn_x21(v___x_84_);
v___x_86_ = l_Lean_Expr_appArg_x21(v___x_85_);
lean_dec_ref(v___x_85_);
v___x_87_ = l_Lean_Expr_appArg_x21(v___x_84_);
lean_dec_ref(v___x_84_);
v___x_88_ = l_Lean_Expr_appArg_x21(v_e_73_);
v___x_89_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_89_, 0, v___x_87_);
lean_ctor_set(v___x_89_, 1, v___x_88_);
v___x_90_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_90_, 0, v___x_86_);
lean_ctor_set(v___x_90_, 1, v___x_89_);
v___x_91_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_91_, 0, v___x_90_);
v_tag_92_ = 0;
struct lean_results_1 _res = {v___x_91_, v_tag_92_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchEq_x3f___lam__0___boxed(lean_object* v_e_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_){
_start:
{
lean_object* v_res_99_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f___lam__0(v_e_93_, v___y_94_, v___y_95_, v___y_96_, v___y_97_);
v_res_99_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_99_, 0, _res.v0);
}
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec_ref(v_e_93_);
return v_res_99_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object* v_e_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_){
_start:
{
lean_object* v___y_106_; uint8_t v___y_107_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f___lam__0(v_e_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
v___y_106_ = _res.v0;
v___y_107_ = _res.v1;
}
if (lean_obj_tag(v___y_106_) == 0)
{
lean_object* v___x_108_; 
v___x_108_ = lean_whnf(v_e_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
if (lean_ptr_tag(v___x_108_) == 0)
{
lean_object* v_a_109_; lean_object* v___y_110_; uint8_t v___y_111_; 
v_a_109_ = lean_ctor_get(v___x_108_, 0);
lean_inc(v_a_109_);
lean_dec_ref_known(v___x_108_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f___lam__0(v_a_109_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
v___y_110_ = _res.v0;
v___y_111_ = _res.v1;
}
lean_dec(v_a_109_);
struct lean_results_1 _res = {v___y_110_, v___y_111_};
return _res;
}
else
{
lean_object* v_a_112_; uint8_t v_tag_113_; 
v_a_112_ = lean_ctor_get(v___x_108_, 0);
lean_inc(v_a_112_);
lean_dec_ref_known(v___x_108_, 1);
v_tag_113_ = 1;
struct lean_results_1 _res = {v_a_112_, v_tag_113_};
return _res;
}
}
else
{
lean_dec_ref(v_e_100_);
struct lean_results_1 _res = {v___y_106_, v___y_107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchEq_x3f___boxed(lean_object* v_e_114_, lean_object* v_a_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_){
_start:
{
lean_object* v_res_120_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_e_114_, v_a_115_, v_a_116_, v_a_117_, v_a_118_);
v_res_120_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_120_, 0, _res.v0);
}
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
lean_dec_ref(v_a_115_);
return v_res_120_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHEq_x3f___lam__0(lean_object* v_e_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_){
_start:
{
lean_object* v___x_130_; lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_130_ = ((lean_object*)(l_Lean_Meta_matchHEq_x3f___lam__0___closed__1));
v___x_131_ = lean_unsigned_to_nat(4u);
v___x_132_ = l_Lean_Expr_isAppOfArity(v_e_124_, v___x_130_, v___x_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; uint8_t v_tag_134_; 
v___x_133_ = lean_box(0);
v_tag_134_ = 0;
struct lean_results_1 _res = {v___x_133_, v_tag_134_};
return _res;
}
else
{
lean_object* v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; uint8_t v_tag_146_; 
v___x_135_ = l_Lean_Expr_appFn_x21(v_e_124_);
v___x_136_ = l_Lean_Expr_appFn_x21(v___x_135_);
v___x_137_ = l_Lean_Expr_appFn_x21(v___x_136_);
v___x_138_ = l_Lean_Expr_appArg_x21(v___x_137_);
lean_dec_ref(v___x_137_);
v___x_139_ = l_Lean_Expr_appArg_x21(v___x_136_);
lean_dec_ref(v___x_136_);
v___x_140_ = l_Lean_Expr_appArg_x21(v___x_135_);
lean_dec_ref(v___x_135_);
v___x_141_ = l_Lean_Expr_appArg_x21(v_e_124_);
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v___x_140_);
lean_ctor_set(v___x_142_, 1, v___x_141_);
v___x_143_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_143_, 0, v___x_139_);
lean_ctor_set(v___x_143_, 1, v___x_142_);
v___x_144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_144_, 0, v___x_138_);
lean_ctor_set(v___x_144_, 1, v___x_143_);
v___x_145_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_145_, 0, v___x_144_);
v_tag_146_ = 0;
struct lean_results_1 _res = {v___x_145_, v_tag_146_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchHEq_x3f___lam__0___boxed(lean_object* v_e_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f___lam__0(v_e_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec_ref(v_e_147_);
return v_res_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchHEq_x3f(lean_object* v_e_154_, lean_object* v_a_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_){
_start:
{
lean_object* v___y_160_; uint8_t v___y_161_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f___lam__0(v_e_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_160_ = _res.v0;
v___y_161_ = _res.v1;
}
if (lean_obj_tag(v___y_160_) == 0)
{
lean_object* v___x_162_; 
v___x_162_ = lean_whnf(v_e_154_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
if (lean_ptr_tag(v___x_162_) == 0)
{
lean_object* v_a_163_; lean_object* v___y_164_; uint8_t v___y_165_; 
v_a_163_ = lean_ctor_get(v___x_162_, 0);
lean_inc(v_a_163_);
lean_dec_ref_known(v___x_162_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f___lam__0(v_a_163_, v_a_155_, v_a_156_, v_a_157_, v_a_158_);
v___y_164_ = _res.v0;
v___y_165_ = _res.v1;
}
lean_dec(v_a_163_);
struct lean_results_1 _res = {v___y_164_, v___y_165_};
return _res;
}
else
{
lean_object* v_a_166_; uint8_t v_tag_167_; 
v_a_166_ = lean_ctor_get(v___x_162_, 0);
lean_inc(v_a_166_);
lean_dec_ref_known(v___x_162_, 1);
v_tag_167_ = 1;
struct lean_results_1 _res = {v_a_166_, v_tag_167_};
return _res;
}
}
else
{
lean_dec_ref(v_e_154_);
struct lean_results_1 _res = {v___y_160_, v___y_161_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchHEq_x3f___boxed(lean_object* v_e_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v_e_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v_a_172_);
lean_dec_ref(v_a_171_);
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEqHEq_x3f(lean_object* v_e_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v___y_181_; uint8_t v___y_182_; 
lean_inc_ref(v_e_175_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_e_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v___y_181_ = _res.v0;
v___y_182_ = _res.v1;
}
if (v___y_182_ == 0)
{
if (lean_obj_tag(v___y_181_) == 1)
{
lean_dec_ref(v_e_175_);
struct lean_results_1 _res = {v___y_181_, v___y_182_};
return _res;
}
else
{
lean_object* v___y_183_; uint8_t v___y_184_; 
lean_dec(v___y_181_);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v_e_175_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v___y_183_ = _res.v0;
v___y_184_ = _res.v1;
}
if (v___y_184_ == 0)
{
if (lean_obj_tag(v___y_183_) == 1)
{
lean_object* v_val_185_; lean_object* v___x_187_; uint8_t v_isShared_188_; uint8_t v_isSharedCheck_220_; 
v_val_185_ = lean_ctor_get(v___y_183_, 0);
v_isSharedCheck_220_ = !lean_is_exclusive(v___y_183_);
if (v_isSharedCheck_220_ == 0)
{
v___x_187_ = v___y_183_;
v_isShared_188_ = v_isSharedCheck_220_;
goto v_resetjp_186_;
}
else
{
lean_inc(v_val_185_);
lean_dec(v___y_183_);
v___x_187_ = lean_box(0);
v_isShared_188_ = v_isSharedCheck_220_;
goto v_resetjp_186_;
}
v_resetjp_186_:
{
lean_object* v_snd_189_; lean_object* v_snd_190_; lean_object* v_fst_191_; lean_object* v_fst_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_218_; 
v_snd_189_ = lean_ctor_get(v_val_185_, 1);
lean_inc(v_snd_189_);
v_snd_190_ = lean_ctor_get(v_snd_189_, 1);
lean_inc(v_snd_190_);
v_fst_191_ = lean_ctor_get(v_val_185_, 0);
lean_inc(v_fst_191_);
lean_dec(v_val_185_);
v_fst_192_ = lean_ctor_get(v_snd_189_, 0);
v_isSharedCheck_218_ = !lean_is_exclusive(v_snd_189_);
if (v_isSharedCheck_218_ == 0)
{
lean_object* v_unused_219_; 
v_unused_219_ = lean_ctor_get(v_snd_189_, 1);
lean_dec(v_unused_219_);
v___x_194_ = v_snd_189_;
v_isShared_195_ = v_isSharedCheck_218_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_fst_192_);
lean_dec(v_snd_189_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_218_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v_fst_196_; lean_object* v_snd_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_217_; 
v_fst_196_ = lean_ctor_get(v_snd_190_, 0);
v_snd_197_ = lean_ctor_get(v_snd_190_, 1);
v_isSharedCheck_217_ = !lean_is_exclusive(v_snd_190_);
if (v_isSharedCheck_217_ == 0)
{
v___x_199_ = v_snd_190_;
v_isShared_200_ = v_isSharedCheck_217_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_snd_197_);
lean_inc(v_fst_196_);
lean_dec(v_snd_190_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_217_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___y_201_; uint8_t v___y_202_; 
lean_inc(v_fst_191_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_191_, v_fst_196_, v_a_176_, v_a_177_, v_a_178_, v_a_179_);
v___y_201_ = _res.v0;
v___y_202_ = _res.v1;
}
if (v___y_202_ == 0)
{
uint8_t v___x_203_; 
v___x_203_ = lean_unbox(v___y_201_);
lean_dec(v___y_201_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; uint8_t v_tag_205_; 
lean_del_object(v___x_199_);
lean_dec(v_snd_197_);
lean_del_object(v___x_194_);
lean_dec(v_fst_192_);
lean_dec(v_fst_191_);
lean_del_object(v___x_187_);
v___x_204_ = lean_box(0);
v_tag_205_ = 0;
struct lean_results_1 _res = {v___x_204_, v_tag_205_};
return _res;
}
else
{
lean_object* v___x_207_; 
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v_fst_192_);
v___x_207_ = v___x_199_;
goto v_reusejp_206_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v_fst_192_);
lean_ctor_set(v_reuseFailAlloc_215_, 1, v_snd_197_);
v___x_207_ = v_reuseFailAlloc_215_;
goto v_reusejp_206_;
}
v_reusejp_206_:
{
lean_object* v___x_209_; 
if (v_isShared_195_ == 0)
{
lean_ctor_set(v___x_194_, 1, v___x_207_);
lean_ctor_set(v___x_194_, 0, v_fst_191_);
v___x_209_ = v___x_194_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_214_; 
v_reuseFailAlloc_214_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_214_, 0, v_fst_191_);
lean_ctor_set(v_reuseFailAlloc_214_, 1, v___x_207_);
v___x_209_ = v_reuseFailAlloc_214_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
lean_object* v___x_211_; 
if (v_isShared_188_ == 0)
{
lean_ctor_set(v___x_187_, 0, v___x_209_);
v___x_211_ = v___x_187_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_209_);
v___x_211_ = v_reuseFailAlloc_213_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
uint8_t v_tag_212_; 
v_tag_212_ = 0;
struct lean_results_1 _res = {v___x_211_, v_tag_212_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_216_; 
lean_del_object(v___x_199_);
lean_dec(v_snd_197_);
lean_del_object(v___x_194_);
lean_dec(v_fst_192_);
lean_dec(v_fst_191_);
lean_del_object(v___x_187_);
v_tag_216_ = 1;
struct lean_results_1 _res = {v___y_201_, v_tag_216_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_221_; uint8_t v_tag_222_; 
lean_dec(v___y_183_);
v___x_221_ = lean_box(0);
v_tag_222_ = 0;
struct lean_results_1 _res = {v___x_221_, v_tag_222_};
return _res;
}
}
else
{
uint8_t v_tag_223_; 
v_tag_223_ = 1;
struct lean_results_1 _res = {v___y_183_, v_tag_223_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_175_);
struct lean_results_1 _res = {v___y_181_, v___y_182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchEqHEq_x3f___boxed(lean_object* v_e_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEq_x3f(v_e_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchEqHEqLHS_x3f(lean_object* v_e_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
lean_object* v___y_237_; uint8_t v___y_238_; 
lean_inc_ref(v_e_231_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_e_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
v___y_237_ = _res.v0;
v___y_238_ = _res.v1;
}
if (v___y_238_ == 0)
{
if (lean_obj_tag(v___y_237_) == 1)
{
lean_object* v_val_239_; lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_258_; 
lean_dec_ref(v_e_231_);
v_val_239_ = lean_ctor_get(v___y_237_, 0);
v_isSharedCheck_258_ = !lean_is_exclusive(v___y_237_);
if (v_isSharedCheck_258_ == 0)
{
v___x_241_ = v___y_237_;
v_isShared_242_ = v_isSharedCheck_258_;
goto v_resetjp_240_;
}
else
{
lean_inc(v_val_239_);
lean_dec(v___y_237_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_258_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v_snd_243_; lean_object* v_fst_244_; lean_object* v_fst_245_; lean_object* v___x_247_; uint8_t v_isShared_248_; uint8_t v_isSharedCheck_256_; 
v_snd_243_ = lean_ctor_get(v_val_239_, 1);
lean_inc(v_snd_243_);
v_fst_244_ = lean_ctor_get(v_val_239_, 0);
lean_inc(v_fst_244_);
lean_dec(v_val_239_);
v_fst_245_ = lean_ctor_get(v_snd_243_, 0);
v_isSharedCheck_256_ = !lean_is_exclusive(v_snd_243_);
if (v_isSharedCheck_256_ == 0)
{
lean_object* v_unused_257_; 
v_unused_257_ = lean_ctor_get(v_snd_243_, 1);
lean_dec(v_unused_257_);
v___x_247_ = v_snd_243_;
v_isShared_248_ = v_isSharedCheck_256_;
goto v_resetjp_246_;
}
else
{
lean_inc(v_fst_245_);
lean_dec(v_snd_243_);
v___x_247_ = lean_box(0);
v_isShared_248_ = v_isSharedCheck_256_;
goto v_resetjp_246_;
}
v_resetjp_246_:
{
lean_object* v___x_250_; 
if (v_isShared_248_ == 0)
{
lean_ctor_set(v___x_247_, 1, v_fst_245_);
lean_ctor_set(v___x_247_, 0, v_fst_244_);
v___x_250_ = v___x_247_;
goto v_reusejp_249_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_fst_244_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_fst_245_);
v___x_250_ = v_reuseFailAlloc_255_;
goto v_reusejp_249_;
}
v_reusejp_249_:
{
lean_object* v___x_252_; 
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 0, v___x_250_);
v___x_252_ = v___x_241_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_250_);
v___x_252_ = v_reuseFailAlloc_254_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
uint8_t v_tag_253_; 
v_tag_253_ = 0;
struct lean_results_1 _res = {v___x_252_, v_tag_253_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_259_; uint8_t v___y_260_; 
lean_dec(v___y_237_);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v_e_231_, v_a_232_, v_a_233_, v_a_234_, v_a_235_);
v___y_259_ = _res.v0;
v___y_260_ = _res.v1;
}
if (v___y_260_ == 0)
{
if (lean_obj_tag(v___y_259_) == 1)
{
lean_object* v_val_261_; lean_object* v___x_263_; uint8_t v_isShared_264_; uint8_t v_isSharedCheck_280_; 
v_val_261_ = lean_ctor_get(v___y_259_, 0);
v_isSharedCheck_280_ = !lean_is_exclusive(v___y_259_);
if (v_isSharedCheck_280_ == 0)
{
v___x_263_ = v___y_259_;
v_isShared_264_ = v_isSharedCheck_280_;
goto v_resetjp_262_;
}
else
{
lean_inc(v_val_261_);
lean_dec(v___y_259_);
v___x_263_ = lean_box(0);
v_isShared_264_ = v_isSharedCheck_280_;
goto v_resetjp_262_;
}
v_resetjp_262_:
{
lean_object* v_snd_265_; lean_object* v_fst_266_; lean_object* v_fst_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_278_; 
v_snd_265_ = lean_ctor_get(v_val_261_, 1);
lean_inc(v_snd_265_);
v_fst_266_ = lean_ctor_get(v_val_261_, 0);
lean_inc(v_fst_266_);
lean_dec(v_val_261_);
v_fst_267_ = lean_ctor_get(v_snd_265_, 0);
v_isSharedCheck_278_ = !lean_is_exclusive(v_snd_265_);
if (v_isSharedCheck_278_ == 0)
{
lean_object* v_unused_279_; 
v_unused_279_ = lean_ctor_get(v_snd_265_, 1);
lean_dec(v_unused_279_);
v___x_269_ = v_snd_265_;
v_isShared_270_ = v_isSharedCheck_278_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_fst_267_);
lean_dec(v_snd_265_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_278_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_272_; 
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v_fst_267_);
lean_ctor_set(v___x_269_, 0, v_fst_266_);
v___x_272_ = v___x_269_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_fst_266_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v_fst_267_);
v___x_272_ = v_reuseFailAlloc_277_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
lean_object* v___x_274_; 
if (v_isShared_264_ == 0)
{
lean_ctor_set(v___x_263_, 0, v___x_272_);
v___x_274_ = v___x_263_;
goto v_reusejp_273_;
}
else
{
lean_object* v_reuseFailAlloc_276_; 
v_reuseFailAlloc_276_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_276_, 0, v___x_272_);
v___x_274_ = v_reuseFailAlloc_276_;
goto v_reusejp_273_;
}
v_reusejp_273_:
{
uint8_t v_tag_275_; 
v_tag_275_ = 0;
struct lean_results_1 _res = {v___x_274_, v_tag_275_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_281_; uint8_t v_tag_282_; 
lean_dec(v___y_259_);
v___x_281_ = lean_box(0);
v_tag_282_ = 0;
struct lean_results_1 _res = {v___x_281_, v_tag_282_};
return _res;
}
}
else
{
uint8_t v_tag_283_; 
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_259_, v_tag_283_};
return _res;
}
}
}
else
{
uint8_t v_tag_284_; 
lean_dec_ref(v_e_231_);
v_tag_284_ = 1;
struct lean_results_1 _res = {v___y_237_, v_tag_284_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchEqHEqLHS_x3f___boxed(lean_object* v_e_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v_res_291_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchEqHEqLHS_x3f(v_e_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_);
v_res_291_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_291_, 0, _res.v0);
}
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
lean_dec_ref(v_a_286_);
return v_res_291_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchFalse___lam__0(lean_object* v_e_292_, lean_object* v___y_293_, lean_object* v___y_294_, lean_object* v___y_295_, lean_object* v___y_296_){
_start:
{
uint8_t v___x_298_; uint8_t v_tag_299_; lean_object* v___x_300_; 
v___x_298_ = l_Lean_Expr_isFalse(v_e_292_);
v_tag_299_ = 0;
v___x_300_ = lean_box(v___x_298_);
struct lean_results_1 _res = {v___x_300_, v_tag_299_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchFalse___lam__0___boxed(lean_object* v_e_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_){
_start:
{
lean_object* v_res_307_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchFalse___lam__0(v_e_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_);
v_res_307_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_307_, 0, _res.v0);
}
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec_ref(v_e_301_);
return v_res_307_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchFalse(lean_object* v_e_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_){
_start:
{
lean_object* v___y_314_; uint8_t v___y_315_; uint8_t v___x_316_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchFalse___lam__0(v_e_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v___y_314_ = _res.v0;
v___y_315_ = _res.v1;
}
v___x_316_ = lean_unbox(v___y_314_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; 
lean_dec(v___y_314_);
v___x_317_ = lean_whnf(v_e_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
if (lean_ptr_tag(v___x_317_) == 0)
{
lean_object* v_a_318_; lean_object* v___y_319_; uint8_t v___y_320_; 
v_a_318_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_318_);
lean_dec_ref_known(v___x_317_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchFalse___lam__0(v_a_318_, v_a_309_, v_a_310_, v_a_311_, v_a_312_);
v___y_319_ = _res.v0;
v___y_320_ = _res.v1;
}
lean_dec(v_a_318_);
struct lean_results_1 _res = {v___y_319_, v___y_320_};
return _res;
}
else
{
lean_object* v_a_321_; uint8_t v_tag_322_; 
v_a_321_ = lean_ctor_get(v___x_317_, 0);
lean_inc(v_a_321_);
lean_dec_ref_known(v___x_317_, 1);
v_tag_322_ = 1;
struct lean_results_1 _res = {v_a_321_, v_tag_322_};
return _res;
}
}
else
{
lean_dec_ref(v_e_308_);
struct lean_results_1 _res = {v___y_314_, v___y_315_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchFalse___boxed(lean_object* v_e_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_){
_start:
{
lean_object* v_res_329_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchFalse(v_e_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_);
v_res_329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_329_, 0, _res.v0);
}
lean_dec(v_a_327_);
lean_dec_ref(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
return v_res_329_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNot_x3f___lam__0(lean_object* v_e_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_){
_start:
{
lean_object* v___x_342_; lean_object* v___x_343_; uint8_t v___x_344_; 
v___x_342_ = ((lean_object*)(l_Lean_Meta_matchNot_x3f___lam__0___closed__1));
v___x_343_ = lean_unsigned_to_nat(1u);
v___x_344_ = l_Lean_Expr_isAppOfArity(v_e_333_, v___x_342_, v___x_343_);
if (v___x_344_ == 0)
{
if (lean_ptr_tag(v_e_333_) == 7)
{
lean_object* v_binderType_345_; lean_object* v_body_346_; uint8_t v___x_347_; 
v_binderType_345_ = lean_ctor_get(v_e_333_, 1);
lean_inc_ref(v_binderType_345_);
v_body_346_ = lean_ctor_get(v_e_333_, 2);
lean_inc_ref(v_body_346_);
lean_dec_ref_known(v_e_333_, 3);
v___x_347_ = l_Lean_Expr_hasLooseBVars(v_body_346_);
if (v___x_347_ == 0)
{
lean_object* v___y_348_; uint8_t v___y_349_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchFalse(v_body_346_, v___y_334_, v___y_335_, v___y_336_, v___y_337_);
v___y_348_ = _res.v0;
v___y_349_ = _res.v1;
}
if (v___y_349_ == 0)
{
uint8_t v___x_350_; 
v___x_350_ = lean_unbox(v___y_348_);
lean_dec(v___y_348_);
if (v___x_350_ == 0)
{
lean_object* v___x_351_; uint8_t v_tag_352_; 
lean_dec_ref(v_binderType_345_);
v___x_351_ = lean_box(0);
v_tag_352_ = 0;
struct lean_results_1 _res = {v___x_351_, v_tag_352_};
return _res;
}
else
{
lean_object* v___x_353_; uint8_t v_tag_354_; 
v___x_353_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_353_, 0, v_binderType_345_);
v_tag_354_ = 0;
struct lean_results_1 _res = {v___x_353_, v_tag_354_};
return _res;
}
}
else
{
uint8_t v_tag_355_; 
lean_dec_ref(v_binderType_345_);
v_tag_355_ = 1;
struct lean_results_1 _res = {v___y_348_, v_tag_355_};
return _res;
}
}
else
{
lean_dec_ref(v_body_346_);
lean_dec_ref(v_binderType_345_);
goto v___jp_339_;
}
}
else
{
lean_dec_ref(v_e_333_);
goto v___jp_339_;
}
}
else
{
lean_object* v___x_356_; lean_object* v___x_357_; uint8_t v_tag_358_; 
v___x_356_ = l_Lean_Expr_appArg_x21(v_e_333_);
lean_dec_ref(v_e_333_);
v___x_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
v_tag_358_ = 0;
struct lean_results_1 _res = {v___x_357_, v_tag_358_};
return _res;
}
v___jp_339_:
{
lean_object* v___x_340_; uint8_t v_tag_341_; 
v___x_340_ = lean_box(0);
v_tag_341_ = 0;
struct lean_results_1 _res = {v___x_340_, v_tag_341_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchNot_x3f___lam__0___boxed(lean_object* v_e_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_){
_start:
{
lean_object* v_res_365_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f___lam__0(v_e_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_);
v_res_365_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_365_, 0, _res.v0);
}
lean_dec(v___y_363_);
lean_dec_ref(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v___y_360_);
return v_res_365_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNot_x3f(lean_object* v_e_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
lean_object* v___y_372_; uint8_t v___y_373_; 
lean_inc_ref(v_e_366_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f___lam__0(v_e_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_372_ = _res.v0;
v___y_373_ = _res.v1;
}
if (v___y_373_ == 0)
{
if (lean_obj_tag(v___y_372_) == 0)
{
lean_object* v___x_374_; 
v___x_374_ = lean_whnf(v_e_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
if (lean_ptr_tag(v___x_374_) == 0)
{
lean_object* v_a_375_; 
v_a_375_ = lean_ctor_get(v___x_374_, 0);
lean_inc(v_a_375_);
lean_dec_ref_known(v___x_374_, 1);
return l_Lean_Meta_matchNot_x3f___lam__0(v_a_375_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
}
else
{
lean_object* v_a_378_; uint8_t v_tag_379_; 
v_a_378_ = lean_ctor_get(v___x_374_, 0);
lean_inc(v_a_378_);
lean_dec_ref_known(v___x_374_, 1);
v_tag_379_ = 1;
struct lean_results_1 _res = {v_a_378_, v_tag_379_};
return _res;
}
}
else
{
lean_dec_ref(v_e_366_);
struct lean_results_1 _res = {v___y_372_, v___y_373_};
return _res;
}
}
else
{
lean_dec_ref(v_e_366_);
struct lean_results_1 _res = {v___y_372_, v___y_373_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchNot_x3f___boxed(lean_object* v_e_380_, lean_object* v_a_381_, lean_object* v_a_382_, lean_object* v_a_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_res_386_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f(v_e_380_, v_a_381_, v_a_382_, v_a_383_, v_a_384_);
v_res_386_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_386_, 0, _res.v0);
}
lean_dec(v_a_384_);
lean_dec_ref(v_a_383_);
lean_dec(v_a_382_);
lean_dec_ref(v_a_381_);
return v_res_386_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNe_x3f___lam__0(lean_object* v_e_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v___x_398_; 
v___x_396_ = ((lean_object*)(l_Lean_Meta_matchNe_x3f___lam__0___closed__1));
v___x_397_ = lean_unsigned_to_nat(3u);
v___x_398_ = l_Lean_Expr_isAppOfArity(v_e_390_, v___x_396_, v___x_397_);
if (v___x_398_ == 0)
{
lean_object* v___y_399_; uint8_t v___y_400_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f(v_e_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
v___y_399_ = _res.v0;
v___y_400_ = _res.v1;
}
if (v___y_400_ == 0)
{
if (lean_obj_tag(v___y_399_) == 1)
{
lean_object* v_val_401_; 
v_val_401_ = lean_ctor_get(v___y_399_, 0);
lean_inc(v_val_401_);
lean_dec_ref_known(v___y_399_, 1);
return l_Lean_Meta_matchEq_x3f(v_val_401_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
}
else
{
lean_object* v___x_404_; uint8_t v_tag_405_; 
lean_dec(v___y_399_);
v___x_404_ = lean_box(0);
v_tag_405_ = 0;
struct lean_results_1 _res = {v___x_404_, v_tag_405_};
return _res;
}
}
else
{
uint8_t v_tag_406_; 
v_tag_406_ = 1;
struct lean_results_1 _res = {v___y_399_, v_tag_406_};
return _res;
}
}
else
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v_tag_415_; 
v___x_407_ = l_Lean_Expr_appFn_x21(v_e_390_);
v___x_408_ = l_Lean_Expr_appFn_x21(v___x_407_);
v___x_409_ = l_Lean_Expr_appArg_x21(v___x_408_);
lean_dec_ref(v___x_408_);
v___x_410_ = l_Lean_Expr_appArg_x21(v___x_407_);
lean_dec_ref(v___x_407_);
v___x_411_ = l_Lean_Expr_appArg_x21(v_e_390_);
lean_dec_ref(v_e_390_);
v___x_412_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_412_, 0, v___x_410_);
lean_ctor_set(v___x_412_, 1, v___x_411_);
v___x_413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_409_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
v___x_414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_414_, 0, v___x_413_);
v_tag_415_ = 0;
struct lean_results_1 _res = {v___x_414_, v_tag_415_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchNe_x3f___lam__0___boxed(lean_object* v_e_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
lean_object* v_res_422_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f___lam__0(v_e_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_);
v_res_422_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_422_, 0, _res.v0);
}
lean_dec(v___y_420_);
lean_dec_ref(v___y_419_);
lean_dec(v___y_418_);
lean_dec_ref(v___y_417_);
return v_res_422_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchNe_x3f(lean_object* v_e_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v___y_429_; uint8_t v___y_430_; 
lean_inc_ref(v_e_423_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f___lam__0(v_e_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
v___y_429_ = _res.v0;
v___y_430_ = _res.v1;
}
if (v___y_430_ == 0)
{
if (lean_obj_tag(v___y_429_) == 0)
{
lean_object* v___x_431_; 
v___x_431_ = lean_whnf(v_e_423_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
if (lean_ptr_tag(v___x_431_) == 0)
{
lean_object* v_a_432_; 
v_a_432_ = lean_ctor_get(v___x_431_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v___x_431_, 1);
return l_Lean_Meta_matchNe_x3f___lam__0(v_a_432_, v_a_424_, v_a_425_, v_a_426_, v_a_427_);
}
else
{
lean_object* v_a_435_; uint8_t v_tag_436_; 
v_a_435_ = lean_ctor_get(v___x_431_, 0);
lean_inc(v_a_435_);
lean_dec_ref_known(v___x_431_, 1);
v_tag_436_ = 1;
struct lean_results_1 _res = {v_a_435_, v_tag_436_};
return _res;
}
}
else
{
lean_dec_ref(v_e_423_);
struct lean_results_1 _res = {v___y_429_, v___y_430_};
return _res;
}
}
else
{
lean_dec_ref(v_e_423_);
struct lean_results_1 _res = {v___y_429_, v___y_430_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchNe_x3f___boxed(lean_object* v_e_437_, lean_object* v_a_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_){
_start:
{
lean_object* v_res_443_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f(v_e_437_, v_a_438_, v_a_439_, v_a_440_, v_a_441_);
v_res_443_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_443_, 0, _res.v0);
}
lean_dec(v_a_441_);
lean_dec_ref(v_a_440_);
lean_dec(v_a_439_);
lean_dec_ref(v_a_438_);
return v_res_443_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_matchConstructorApp_x3f(lean_object* v_e_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_, lean_object* v_a_448_){
_start:
{
lean_object* v___y_450_; uint8_t v___y_451_; 
lean_inc_ref(v_e_444_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_e_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
if (lean_obj_tag(v___y_450_) == 0)
{
lean_object* v___x_452_; 
v___x_452_ = lean_whnf(v_e_444_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
if (lean_ptr_tag(v___x_452_) == 0)
{
lean_object* v_a_453_; 
v_a_453_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_452_, 1);
return l_Lean_Meta_isConstructorApp_x3f(v_a_453_, v_a_445_, v_a_446_, v_a_447_, v_a_448_);
}
else
{
lean_object* v_a_456_; uint8_t v_tag_457_; 
v_a_456_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_a_456_);
lean_dec_ref_known(v___x_452_, 1);
v_tag_457_ = 1;
struct lean_results_1 _res = {v_a_456_, v_tag_457_};
return _res;
}
}
else
{
lean_dec_ref(v_e_444_);
struct lean_results_1 _res = {v___y_450_, v___y_451_};
return _res;
}
}
else
{
lean_dec_ref(v_e_444_);
struct lean_results_1 _res = {v___y_450_, v___y_451_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_matchConstructorApp_x3f___boxed(lean_object* v_e_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_e_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
v_res_464_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_464_, 0, _res.v0);
}
lean_dec(v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec(v_a_460_);
lean_dec_ref(v_a_459_);
return v_res_464_;
}
}
lean_object* runtime_initialize_Lean_Util_Recognizers(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_MatchUtil(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Util_Recognizers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_MatchUtil(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Util_Recognizers(uint8_t builtin);
lean_object* initialize_Lean_Meta_CtorRecognizer(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_MatchUtil(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Util_Recognizers(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_CtorRecognizer(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_MatchUtil(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_MatchUtil(builtin);
}
#ifdef __cplusplus
}
#endif
