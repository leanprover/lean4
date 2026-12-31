// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Filter
// Imports: public import Lean.Meta.Tactic.Grind.Types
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
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_alreadyInternalized___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l_Lean_instBEqFVarId_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_true_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_true_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_const_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_const_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_fvar_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_fvar_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_gen_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_gen_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_or_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_or_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_and_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_and_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_not_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_not_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Filter_eval___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_eval___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Filter_eval(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_eval___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_Grind_Filter_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_obj_tag(v_t_5_))
{
case 0:
{
return v_k_6_;
}
case 3:
{
lean_object* v_pred_7_; lean_object* v___x_8_; 
v_pred_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_pred_7_);
lean_dec_ref_known(v_t_5_, 1);
v___x_8_ = lean_apply_1(v_k_6_, v_pred_7_);
return v___x_8_;
}
case 4:
{
lean_object* v_a_9_; lean_object* v_b_10_; lean_object* v___x_11_; 
v_a_9_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_9_);
v_b_10_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_b_10_);
lean_dec_ref_known(v_t_5_, 2);
v___x_11_ = lean_apply_2(v_k_6_, v_a_9_, v_b_10_);
return v___x_11_;
}
case 5:
{
lean_object* v_a_12_; lean_object* v_b_13_; lean_object* v___x_14_; 
v_a_12_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_a_12_);
v_b_13_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_b_13_);
lean_dec_ref_known(v_t_5_, 2);
v___x_14_ = lean_apply_2(v_k_6_, v_a_12_, v_b_13_);
return v___x_14_;
}
default: 
{
lean_object* v_declName_15_; lean_object* v___x_16_; 
v_declName_15_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_declName_15_);
lean_dec(v_t_5_);
v___x_16_ = lean_apply_1(v_k_6_, v_declName_15_);
return v___x_16_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorElim(lean_object* v_motive_17_, lean_object* v_ctorIdx_18_, lean_object* v_t_19_, lean_object* v_h_20_, lean_object* v_k_21_){
_start:
{
lean_object* v___x_22_; 
v___x_22_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_19_, v_k_21_);
return v___x_22_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_ctorElim___boxed(lean_object* v_motive_23_, lean_object* v_ctorIdx_24_, lean_object* v_t_25_, lean_object* v_h_26_, lean_object* v_k_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l_Lean_Meta_Grind_Filter_ctorElim(v_motive_23_, v_ctorIdx_24_, v_t_25_, v_h_26_, v_k_27_);
lean_dec(v_ctorIdx_24_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_true_elim___redArg(lean_object* v_t_29_, lean_object* v_true_30_){
_start:
{
lean_object* v___x_31_; 
v___x_31_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_29_, v_true_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_true_elim(lean_object* v_motive_32_, lean_object* v_t_33_, lean_object* v_h_34_, lean_object* v_true_35_){
_start:
{
lean_object* v___x_36_; 
v___x_36_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_33_, v_true_35_);
return v___x_36_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_const_elim___redArg(lean_object* v_t_37_, lean_object* v_const_38_){
_start:
{
lean_object* v___x_39_; 
v___x_39_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_37_, v_const_38_);
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_const_elim(lean_object* v_motive_40_, lean_object* v_t_41_, lean_object* v_h_42_, lean_object* v_const_43_){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_41_, v_const_43_);
return v___x_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_fvar_elim___redArg(lean_object* v_t_45_, lean_object* v_fvar_46_){
_start:
{
lean_object* v___x_47_; 
v___x_47_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_45_, v_fvar_46_);
return v___x_47_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_fvar_elim(lean_object* v_motive_48_, lean_object* v_t_49_, lean_object* v_h_50_, lean_object* v_fvar_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_49_, v_fvar_51_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_gen_elim___redArg(lean_object* v_t_53_, lean_object* v_gen_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_53_, v_gen_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_gen_elim(lean_object* v_motive_56_, lean_object* v_t_57_, lean_object* v_h_58_, lean_object* v_gen_59_){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_57_, v_gen_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_or_elim___redArg(lean_object* v_t_61_, lean_object* v_or_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_61_, v_or_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_or_elim(lean_object* v_motive_64_, lean_object* v_t_65_, lean_object* v_h_66_, lean_object* v_or_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_65_, v_or_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_and_elim___redArg(lean_object* v_t_69_, lean_object* v_and_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_69_, v_and_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_and_elim(lean_object* v_motive_72_, lean_object* v_t_73_, lean_object* v_h_74_, lean_object* v_and_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_73_, v_and_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_not_elim___redArg(lean_object* v_t_77_, lean_object* v_not_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_77_, v_not_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_not_elim(lean_object* v_motive_80_, lean_object* v_t_81_, lean_object* v_h_82_, lean_object* v_not_83_){
_start:
{
lean_object* v___x_84_; 
v___x_84_ = l_Lean_Meta_Grind_Filter_ctorElim___redArg(v_t_81_, v_not_83_);
return v___x_84_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg(lean_object* v_e_88_, lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___y_95_; uint8_t v___y_96_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_alreadyInternalized___redArg(v_e_88_, v_a_89_);
v___y_95_ = _res.v0;
v___y_96_ = _res.v1;
}
if (v___y_96_ == 0)
{
uint8_t v___x_97_; 
v___x_97_ = lean_unbox(v___y_95_);
lean_dec(v___y_95_);
if (v___x_97_ == 0)
{
lean_object* v___y_98_; uint8_t v___y_99_; 
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_88_, v_a_90_);
v___y_98_ = _res.v0;
v___y_99_ = _res.v1;
}
if (v___y_99_ == 0)
{
lean_object* v___x_100_; uint8_t v___x_101_; 
v___x_100_ = l_Lean_Expr_cleanupAnnotations(v___y_98_);
lean_dec(v___y_98_);
v___x_101_ = l_Lean_Expr_isApp(v___x_100_);
if (v___x_101_ == 0)
{
lean_dec_ref(v___x_100_);
goto v___jp_92_;
}
else
{
lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_102_ = l_Lean_Expr_appFnCleanup___redArg(v___x_100_);
v___x_103_ = l_Lean_Expr_isApp(v___x_102_);
if (v___x_103_ == 0)
{
lean_dec_ref(v___x_102_);
lean_dec_ref(v___x_100_);
goto v___jp_92_;
}
else
{
lean_object* v___x_104_; uint8_t v___x_105_; 
v___x_104_ = l_Lean_Expr_appFnCleanup___redArg(v___x_102_);
v___x_105_ = l_Lean_Expr_isApp(v___x_104_);
if (v___x_105_ == 0)
{
lean_dec_ref(v___x_104_);
lean_dec_ref(v___x_102_);
lean_dec_ref(v___x_100_);
goto v___jp_92_;
}
else
{
lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v___x_108_; 
v___x_106_ = l_Lean_Expr_appFnCleanup___redArg(v___x_104_);
lean_dec_ref(v___x_104_);
v___x_107_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___closed__1));
v___x_108_ = l_Lean_Expr_isConstOf(v___x_106_, v___x_107_);
lean_dec_ref(v___x_106_);
if (v___x_108_ == 0)
{
lean_dec_ref(v___x_102_);
lean_dec_ref(v___x_100_);
goto v___jp_92_;
}
else
{
lean_object* v_arg_109_; lean_object* v_arg_110_; lean_object* v___y_111_; uint8_t v___y_112_; 
v_arg_109_ = lean_ctor_get(v___x_100_, 1);
lean_inc_ref(v_arg_109_);
lean_dec_ref(v___x_100_);
v_arg_110_ = lean_ctor_get(v___x_102_, 1);
lean_inc_ref(v_arg_110_);
lean_dec_ref(v___x_102_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_arg_110_, v_a_89_);
v___y_111_ = _res.v0;
v___y_112_ = _res.v1;
}
lean_dec_ref(v_arg_110_);
if (v___y_112_ == 0)
{
lean_object* v___y_113_; uint8_t v___y_114_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_arg_109_, v_a_89_);
v___y_113_ = _res.v0;
v___y_114_ = _res.v1;
}
lean_dec_ref(v_arg_109_);
if (v___y_114_ == 0)
{
uint8_t v___x_115_; 
v___x_115_ = lean_nat_dec_le(v___y_111_, v___y_113_);
if (v___x_115_ == 0)
{
uint8_t v_tag_116_; 
lean_dec(v___y_113_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___y_111_, v_tag_116_};
return _res;
}
else
{
lean_dec(v___y_111_);
struct lean_results_1 _res = {v___y_113_, v___y_114_};
return _res;
}
}
else
{
lean_dec(v___y_111_);
struct lean_results_1 _res = {v___y_113_, v___y_114_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_109_);
struct lean_results_1 _res = {v___y_111_, v___y_112_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_117_; 
v_tag_117_ = 1;
struct lean_results_1 _res = {v___y_98_, v_tag_117_};
return _res;
}
}
else
{
lean_object* v___y_118_; uint8_t v___y_119_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_88_, v_a_89_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
lean_dec_ref(v_e_88_);
struct lean_results_1 _res = {v___y_118_, v___y_119_};
return _res;
}
}
else
{
uint8_t v_tag_120_; 
lean_dec_ref(v_e_88_);
v_tag_120_ = 1;
struct lean_results_1 _res = {v___y_95_, v_tag_120_};
return _res;
}
v___jp_92_:
{
lean_object* v___x_93_; uint8_t v_tag_94_; 
v___x_93_ = lean_unsigned_to_nat(0u);
v_tag_94_ = 0;
struct lean_results_1 _res = {v___x_93_, v_tag_94_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg___boxed(lean_object* v_e_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v_res_125_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg(v_e_121_, v_a_122_, v_a_123_);
v_res_125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_125_, 0, _res.v0);
}
lean_dec(v_a_123_);
lean_dec(v_a_122_);
return v_res_125_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen(lean_object* v_e_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg(v_e_126_, v_a_127_, v_a_134_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___boxed(lean_object* v_e_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_res_152_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen(v_e_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_, v_a_150_);
v_res_152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_152_, 0, _res.v0);
}
lean_dec(v_a_150_);
lean_dec_ref(v_a_149_);
lean_dec(v_a_148_);
lean_dec_ref(v_a_147_);
lean_dec(v_a_146_);
lean_dec_ref(v_a_145_);
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec(v_a_142_);
lean_dec(v_a_141_);
return v_res_152_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__0(lean_object* v_declName_153_, lean_object* v_e_154_){
_start:
{
uint8_t v___x_155_; 
v___x_155_ = l_Lean_Expr_isConstOf(v_e_154_, v_declName_153_);
return v___x_155_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__0___boxed(lean_object* v_declName_156_, lean_object* v_e_157_){
_start:
{
uint8_t v_res_158_; lean_object* v_r_159_; 
v_res_158_ = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__0(v_declName_156_, v_e_157_);
lean_dec_ref(v_e_157_);
lean_dec(v_declName_156_);
v_r_159_ = lean_box(v_res_158_);
return v_r_159_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__1(lean_object* v_fvarId_160_, lean_object* v_e_161_){
_start:
{
uint8_t v___x_162_; 
v___x_162_ = l_Lean_Expr_isFVar(v_e_161_);
if (v___x_162_ == 0)
{
return v___x_162_;
}
else
{
lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_163_ = l_Lean_Expr_fvarId_x21(v_e_161_);
v___x_164_ = l_Lean_instBEqFVarId_beq(v___x_163_, v_fvarId_160_);
lean_dec(v___x_163_);
return v___x_164_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__1___boxed(lean_object* v_fvarId_165_, lean_object* v_e_166_){
_start:
{
uint8_t v_res_167_; lean_object* v_r_168_; 
v_res_167_ = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__1(v_fvarId_165_, v_e_166_);
lean_dec_ref(v_e_166_);
lean_dec(v_fvarId_165_);
v_r_168_ = lean_box(v_res_167_);
return v_r_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(lean_object* v_e_169_, lean_object* v_filter_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
switch(lean_obj_tag(v_filter_170_))
{
case 0:
{
uint8_t v___x_174_; uint8_t v_tag_175_; lean_object* v___x_176_; 
lean_dec_ref(v_e_169_);
v___x_174_ = 1;
v_tag_175_ = 0;
v___x_176_ = lean_box(v___x_174_);
struct lean_results_1 _res = {v___x_176_, v_tag_175_};
return _res;
}
case 1:
{
lean_object* v_declName_177_; lean_object* v___f_178_; lean_object* v___x_179_; 
v_declName_177_ = lean_ctor_get(v_filter_170_, 0);
lean_inc(v_declName_177_);
lean_dec_ref_known(v_filter_170_, 1);
v___f_178_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_178_, 0, v_declName_177_);
v___x_179_ = lean_find_expr(v___f_178_, v_e_169_);
lean_dec_ref(v_e_169_);
lean_dec_ref(v___f_178_);
if (!lean_is_scalar(v___x_179_))
{
uint8_t v___x_183_; uint8_t v_tag_184_; lean_object* v___x_185_; 
lean_dec_ref_known(v___x_179_, 1);
v___x_183_ = 1;
v_tag_184_ = 0;
v___x_185_ = lean_box(v___x_183_);
struct lean_results_1 _res = {v___x_185_, v_tag_184_};
return _res;
}
else
{
uint8_t v___x_180_; uint8_t v_tag_181_; lean_object* v___x_182_; 
v___x_180_ = 0;
v_tag_181_ = 0;
v___x_182_ = lean_box(v___x_180_);
struct lean_results_1 _res = {v___x_182_, v_tag_181_};
return _res;
}
}
case 2:
{
lean_object* v_fvarId_186_; lean_object* v___f_187_; lean_object* v___x_188_; 
v_fvarId_186_ = lean_ctor_get(v_filter_170_, 0);
lean_inc(v_fvarId_186_);
lean_dec_ref_known(v_filter_170_, 1);
v___f_187_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___lam__1___boxed), 2, 1);
lean_closure_set(v___f_187_, 0, v_fvarId_186_);
v___x_188_ = lean_find_expr(v___f_187_, v_e_169_);
lean_dec_ref(v_e_169_);
lean_dec_ref(v___f_187_);
if (!lean_is_scalar(v___x_188_))
{
uint8_t v___x_192_; uint8_t v_tag_193_; lean_object* v___x_194_; 
lean_dec_ref_known(v___x_188_, 1);
v___x_192_ = 1;
v_tag_193_ = 0;
v___x_194_ = lean_box(v___x_192_);
struct lean_results_1 _res = {v___x_194_, v_tag_193_};
return _res;
}
else
{
uint8_t v___x_189_; uint8_t v_tag_190_; lean_object* v___x_191_; 
v___x_189_ = 0;
v_tag_190_ = 0;
v___x_191_ = lean_box(v___x_189_);
struct lean_results_1 _res = {v___x_191_, v_tag_190_};
return _res;
}
}
case 3:
{
lean_object* v_pred_195_; lean_object* v___y_196_; uint8_t v___y_197_; 
v_pred_195_ = lean_ctor_get(v_filter_170_, 0);
lean_inc_ref(v_pred_195_);
lean_dec_ref_known(v_filter_170_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_getGen___redArg(v_e_169_, v_a_171_, v_a_172_);
v___y_196_ = _res.v0;
v___y_197_ = _res.v1;
}
if (v___y_197_ == 0)
{
lean_object* v___x_198_; uint8_t v_tag_199_; 
v___x_198_ = lean_apply_1(v_pred_195_, v___y_196_);
v_tag_199_ = 0;
struct lean_results_1 _res = {v___x_198_, v_tag_199_};
return _res;
}
else
{
uint8_t v_tag_200_; 
lean_dec_ref(v_pred_195_);
v_tag_200_ = 1;
struct lean_results_1 _res = {v___y_196_, v_tag_200_};
return _res;
}
}
case 4:
{
lean_object* v_a_201_; lean_object* v_b_202_; lean_object* v___y_203_; uint8_t v___y_204_; 
v_a_201_ = lean_ctor_get(v_filter_170_, 0);
lean_inc(v_a_201_);
v_b_202_ = lean_ctor_get(v_filter_170_, 1);
lean_inc(v_b_202_);
lean_dec_ref_known(v_filter_170_, 2);
lean_inc_ref(v_e_169_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_169_, v_a_201_, v_a_171_, v_a_172_);
v___y_203_ = _res.v0;
v___y_204_ = _res.v1;
}
if (v___y_204_ == 0)
{
uint8_t v___x_205_; 
v___x_205_ = lean_unbox(v___y_203_);
if (v___x_205_ == 0)
{
lean_dec(v___y_203_);
v_filter_170_ = v_b_202_;
goto _start;
}
else
{
lean_dec(v_b_202_);
lean_dec_ref(v_e_169_);
struct lean_results_1 _res = {v___y_203_, v___y_204_};
return _res;
}
}
else
{
lean_dec(v_b_202_);
lean_dec_ref(v_e_169_);
struct lean_results_1 _res = {v___y_203_, v___y_204_};
return _res;
}
}
case 5:
{
lean_object* v_a_208_; lean_object* v_b_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v_a_208_ = lean_ctor_get(v_filter_170_, 0);
lean_inc(v_a_208_);
v_b_209_ = lean_ctor_get(v_filter_170_, 1);
lean_inc(v_b_209_);
lean_dec_ref_known(v_filter_170_, 2);
lean_inc_ref(v_e_169_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_169_, v_a_208_, v_a_171_, v_a_172_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
uint8_t v___x_212_; 
v___x_212_ = lean_unbox(v___y_210_);
if (v___x_212_ == 0)
{
lean_dec(v_b_209_);
lean_dec_ref(v_e_169_);
struct lean_results_1 _res = {v___y_210_, v___y_211_};
return _res;
}
else
{
lean_dec(v___y_210_);
v_filter_170_ = v_b_209_;
goto _start;
}
}
else
{
lean_dec(v_b_209_);
lean_dec_ref(v_e_169_);
struct lean_results_1 _res = {v___y_210_, v___y_211_};
return _res;
}
}
case 6:
{
lean_object* v_a_215_; lean_object* v___y_216_; uint8_t v___y_217_; 
v_a_215_ = lean_ctor_get(v_filter_170_, 0);
lean_inc(v_a_215_);
lean_dec_ref_known(v_filter_170_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_169_, v_a_215_, v_a_171_, v_a_172_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
if (v___y_217_ == 0)
{
uint8_t v___x_218_; 
v___x_218_ = lean_unbox(v___y_216_);
lean_dec(v___y_216_);
if (v___x_218_ == 0)
{
uint8_t v___x_219_; uint8_t v_tag_220_; lean_object* v___x_221_; 
v___x_219_ = 1;
v_tag_220_ = 0;
v___x_221_ = lean_box(v___x_219_);
struct lean_results_1 _res = {v___x_221_, v_tag_220_};
return _res;
}
else
{
uint8_t v___x_222_; uint8_t v_tag_223_; lean_object* v___x_224_; 
v___x_222_ = 0;
v_tag_223_ = 0;
v___x_224_ = lean_box(v___x_222_);
struct lean_results_1 _res = {v___x_224_, v_tag_223_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_216_, v___y_217_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg___boxed(lean_object* v_e_225_, lean_object* v_filter_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_){
_start:
{
lean_object* v_res_230_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_225_, v_filter_226_, v_a_227_, v_a_228_);
v_res_230_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_230_, 0, _res.v0);
}
lean_dec(v_a_228_);
lean_dec(v_a_227_);
return v_res_230_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go(lean_object* v_e_231_, lean_object* v_filter_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_, lean_object* v_a_236_, lean_object* v_a_237_, lean_object* v_a_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_231_, v_filter_232_, v_a_233_, v_a_240_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___boxed(lean_object* v_e_246_, lean_object* v_filter_247_, lean_object* v_a_248_, lean_object* v_a_249_, lean_object* v_a_250_, lean_object* v_a_251_, lean_object* v_a_252_, lean_object* v_a_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_){
_start:
{
lean_object* v_res_259_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go(v_e_246_, v_filter_247_, v_a_248_, v_a_249_, v_a_250_, v_a_251_, v_a_252_, v_a_253_, v_a_254_, v_a_255_, v_a_256_, v_a_257_);
v_res_259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_259_, 0, _res.v0);
}
lean_dec(v_a_257_);
lean_dec_ref(v_a_256_);
lean_dec(v_a_255_);
lean_dec_ref(v_a_254_);
lean_dec(v_a_253_);
lean_dec_ref(v_a_252_);
lean_dec(v_a_251_);
lean_dec_ref(v_a_250_);
lean_dec(v_a_249_);
lean_dec(v_a_248_);
return v_res_259_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Filter_eval___redArg(lean_object* v_filter_260_, lean_object* v_e_261_, lean_object* v_a_262_, lean_object* v_a_263_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_261_, v_filter_260_, v_a_262_, v_a_263_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_eval___redArg___boxed(lean_object* v_filter_267_, lean_object* v_e_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_){
_start:
{
lean_object* v_res_272_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Filter_eval___redArg(v_filter_267_, v_e_268_, v_a_269_, v_a_270_);
v_res_272_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_272_, 0, _res.v0);
}
lean_dec(v_a_270_);
lean_dec(v_a_269_);
return v_res_272_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Filter_eval(lean_object* v_filter_273_, lean_object* v_e_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Filter_0__Lean_Meta_Grind_Filter_eval_go___redArg(v_e_274_, v_filter_273_, v_a_275_, v_a_282_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Filter_eval___boxed(lean_object* v_filter_288_, lean_object* v_e_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_, lean_object* v_a_299_, lean_object* v_a_300_){
_start:
{
lean_object* v_res_301_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Filter_eval(v_filter_288_, v_e_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_, v_a_296_, v_a_297_, v_a_298_, v_a_299_);
v_res_301_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_301_, 0, _res.v0);
}
lean_dec(v_a_299_);
lean_dec_ref(v_a_298_);
lean_dec(v_a_297_);
lean_dec_ref(v_a_296_);
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec(v_a_290_);
return v_res_301_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Filter(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Filter(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Filter(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Filter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Filter(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Filter(builtin);
}
#ifdef __cplusplus
}
#endif
