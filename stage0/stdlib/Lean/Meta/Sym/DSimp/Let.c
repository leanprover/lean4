// Lean compiler output
// Module: Lean.Meta.Sym.DSimp.Let
// Imports: public import Lean.Meta.Sym.DSimp.DSimpM import Lean.Meta.Sym.AbstractS import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.Util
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
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevBetaS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sym_dsimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLetFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Sym_DSimp_dsimpLet___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_DSimp_dsimpLet___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_DSimp_dsimpLet___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpLet(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpLet___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___lam__0(lean_object* v_k_1_, lean_object* v___y_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v_b_7_, lean_object* v___y_8_, lean_object* v___y_9_, lean_object* v___y_10_, lean_object* v___y_11_){
_start:
{
lean_object* v___x_13_; 
lean_inc(v___y_11_);
lean_inc_ref(v___y_10_);
lean_inc(v___y_9_);
lean_inc_ref(v___y_8_);
lean_inc(v___y_6_);
lean_inc_ref(v___y_5_);
lean_inc(v___y_4_);
lean_inc_ref(v___y_3_);
lean_inc(v___y_2_);
v___x_13_ = lean_apply_11(v_k_1_, v_b_7_, v___y_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_8_, v___y_9_, v___y_10_, v___y_11_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_13_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_13_);
lean_dec_ref(v___x_13_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___lam__0___boxed(lean_object* v_k_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_, lean_object* v___y_18_, lean_object* v___y_19_, lean_object* v_b_20_, lean_object* v___y_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_){
_start:
{
lean_object* v_res_26_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___lam__0(v_k_14_, v___y_15_, v___y_16_, v___y_17_, v___y_18_, v___y_19_, v_b_20_, v___y_21_, v___y_22_, v___y_23_, v___y_24_);
v_res_26_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_26_, 0, _res.v0);
}
lean_dec(v___y_24_);
lean_dec_ref(v___y_23_);
lean_dec(v___y_22_);
lean_dec_ref(v___y_21_);
lean_dec(v___y_19_);
lean_dec_ref(v___y_18_);
lean_dec(v___y_17_);
lean_dec_ref(v___y_16_);
lean_dec(v___y_15_);
return v_res_26_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg(lean_object* v_name_27_, lean_object* v_type_28_, lean_object* v_val_29_, lean_object* v_k_30_, uint8_t v_nondep_31_, uint8_t v_kind_32_, lean_object* v___y_33_, lean_object* v___y_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_){
_start:
{
lean_object* v___f_43_; lean_object* v___y_44_; uint8_t v___y_45_; 
lean_inc(v___y_37_);
lean_inc_ref(v___y_36_);
lean_inc(v___y_35_);
lean_inc_ref(v___y_34_);
lean_inc(v___y_33_);
v___f_43_ = lean_alloc_closure((void*)(l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___lam__0___boxed), 12, 6);
lean_closure_set(v___f_43_, 0, v_k_30_);
lean_closure_set(v___f_43_, 1, v___y_33_);
lean_closure_set(v___f_43_, 2, v___y_34_);
lean_closure_set(v___f_43_, 3, v___y_35_);
lean_closure_set(v___f_43_, 4, v___y_36_);
lean_closure_set(v___f_43_, 5, v___y_37_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLetDeclImp(lean_box(0), v_name_27_, v_type_28_, v_val_29_, v___f_43_, v_nondep_31_, v_kind_32_, v___y_38_, v___y_39_, v___y_40_, v___y_41_);
v___y_44_ = _res.v0;
v___y_45_ = _res.v1;
}
if (v___y_45_ == 0)
{
struct lean_results_1 _res = {v___y_44_, v___y_45_};
return _res;
}
else
{
uint8_t v_tag_46_; 
v_tag_46_ = 1;
struct lean_results_1 _res = {v___y_44_, v_tag_46_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg___boxed(lean_object* v_name_47_, lean_object* v_type_48_, lean_object* v_val_49_, lean_object* v_k_50_, lean_object* v_nondep_51_, lean_object* v_kind_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_, lean_object* v___y_61_, lean_object* v___y_62_){
_start:
{
uint8_t v_nondep_boxed_63_; uint8_t v_kind_boxed_64_; lean_object* v_res_65_; 
v_nondep_boxed_63_ = lean_unbox(v_nondep_51_);
v_kind_boxed_64_ = lean_unbox(v_kind_52_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg(v_name_47_, v_type_48_, v_val_49_, v_k_50_, v_nondep_boxed_63_, v_kind_boxed_64_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_, v___y_60_, v___y_61_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v___y_61_);
lean_dec_ref(v___y_60_);
lean_dec(v___y_59_);
lean_dec_ref(v___y_58_);
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg(lean_object* v_fvarId_66_, lean_object* v___y_67_){
_start:
{
lean_object* v___x_69_; 
v___x_69_ = l_Lean_Expr_fvar___override(v_fvarId_66_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_69_, v___y_67_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg___boxed(lean_object* v_fvarId_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
lean_object* v_res_75_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg(v_fvarId_72_, v___y_73_);
v_res_75_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_75_, 0, _res.v0);
}
lean_dec(v___y_73_);
return v_res_75_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___lam__0(lean_object* v_k_76_, lean_object* v_x_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
lean_object* v___x_88_; lean_object* v___y_89_; uint8_t v___y_90_; 
v___x_88_ = l_Lean_Expr_fvarId_x21(v_x_77_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg(v___x_88_, v___y_82_);
v___y_89_ = _res.v0;
v___y_90_ = _res.v1;
}
if (v___y_90_ == 0)
{
lean_object* v___x_91_; 
lean_inc(v___y_86_);
lean_inc_ref(v___y_85_);
lean_inc(v___y_84_);
lean_inc_ref(v___y_83_);
lean_inc(v___y_82_);
lean_inc_ref(v___y_81_);
lean_inc(v___y_80_);
lean_inc_ref(v___y_79_);
lean_inc(v___y_78_);
v___x_91_ = lean_apply_11(v_k_76_, v___y_89_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_91_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_91_);
lean_dec_ref(v___x_91_);
return _res;
}
else
{
uint8_t v_tag_92_; 
lean_dec_ref(v_k_76_);
v_tag_92_ = 1;
struct lean_results_1 _res = {v___y_89_, v_tag_92_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___lam__0___boxed(lean_object* v_k_93_, lean_object* v_x_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___lam__0(v_k_93_, v_x_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_103_);
lean_dec_ref(v___y_102_);
lean_dec(v___y_101_);
lean_dec_ref(v___y_100_);
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
lean_dec(v___y_95_);
lean_dec_ref(v_x_94_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(lean_object* v_name_106_, lean_object* v_type_107_, lean_object* v_val_108_, lean_object* v_k_109_, uint8_t v_nondep_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_, lean_object* v___y_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_){
_start:
{
lean_object* v___f_121_; uint8_t v___x_122_; 
v___f_121_ = lean_alloc_closure((void*)(l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___lam__0___boxed), 12, 1);
lean_closure_set(v___f_121_, 0, v_k_109_);
v___x_122_ = 0;
return l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg(v_name_106_, v_type_107_, v_val_108_, v___f_121_, v_nondep_110_, v___x_122_, v___y_111_, v___y_112_, v___y_113_, v___y_114_, v___y_115_, v___y_116_, v___y_117_, v___y_118_, v___y_119_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg___boxed(lean_object* v_name_125_, lean_object* v_type_126_, lean_object* v_val_127_, lean_object* v_k_128_, lean_object* v_nondep_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_){
_start:
{
uint8_t v_nondep_boxed_140_; lean_object* v_res_141_; 
v_nondep_boxed_140_ = lean_unbox(v_nondep_129_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(v_name_125_, v_type_126_, v_val_127_, v_k_128_, v_nondep_boxed_140_, v___y_130_, v___y_131_, v___y_132_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
v_res_141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_141_, 0, _res.v0);
}
lean_dec(v___y_138_);
lean_dec_ref(v___y_137_);
lean_dec(v___y_136_);
lean_dec_ref(v___y_135_);
lean_dec(v___y_134_);
lean_dec_ref(v___y_133_);
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__0___boxed(lean_object* v_fvars_142_, lean_object* v_body_143_, lean_object* v_modified_144_, lean_object* v_x_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
uint8_t v_modified_boxed_156_; lean_object* v_res_157_; 
v_modified_boxed_156_ = lean_unbox(v_modified_144_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__0(v_fvars_142_, v_body_143_, v_modified_boxed_156_, v_x_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_);
v_res_157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_157_, 0, _res.v0);
}
lean_dec(v___y_154_);
lean_dec_ref(v___y_153_);
lean_dec(v___y_152_);
lean_dec_ref(v___y_151_);
lean_dec(v___y_150_);
lean_dec_ref(v___y_149_);
lean_dec(v___y_148_);
lean_dec_ref(v___y_147_);
lean_dec(v___y_146_);
return v_res_157_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__1(lean_object* v_fvars_158_, lean_object* v_body_159_, lean_object* v_x_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_, lean_object* v___y_167_, lean_object* v___y_168_, lean_object* v___y_169_){
_start:
{
lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_171_ = lean_array_push(v_fvars_158_, v_x_160_);
v___x_172_ = 1;
return l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go(v_body_159_, v___x_171_, v___x_172_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_, v___y_166_, v___y_167_, v___y_168_, v___y_169_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__1___boxed(lean_object* v_fvars_175_, lean_object* v_body_176_, lean_object* v_x_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_){
_start:
{
lean_object* v_res_188_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__1(v_fvars_175_, v_body_176_, v_x_177_, v___y_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_);
v_res_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_188_, 0, _res.v0);
}
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
return v_res_188_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go(lean_object* v_e_189_, lean_object* v_fvars_190_, uint8_t v_modified_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
if (lean_ptr_tag(v_e_189_) == 8)
{
lean_object* v_declName_202_; lean_object* v_type_203_; lean_object* v_value_204_; lean_object* v_body_205_; uint8_t v_nondep_206_; lean_object* v___x_207_; lean_object* v___f_208_; lean_object* v___f_209_; lean_object* v___y_210_; uint8_t v___y_211_; 
v_declName_202_ = lean_ctor_get(v_e_189_, 0);
lean_inc(v_declName_202_);
v_type_203_ = lean_ctor_get(v_e_189_, 1);
lean_inc_ref(v_type_203_);
v_value_204_ = lean_ctor_get(v_e_189_, 2);
lean_inc_ref(v_value_204_);
v_body_205_ = lean_ctor_get(v_e_189_, 3);
lean_inc_ref_n(v_body_205_, 2);
v_nondep_206_ = lean_ctor_get_uint8(v_e_189_, sizeof(void*)*4 + 8);
lean_dec_ref_known(v_e_189_, 4);
v___x_207_ = lean_box(v_modified_191_);
lean_inc_ref_n(v_fvars_190_, 3);
v___f_208_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__0___boxed), 14, 3);
lean_closure_set(v___f_208_, 0, v_fvars_190_);
lean_closure_set(v___f_208_, 1, v_body_205_);
lean_closure_set(v___f_208_, 2, v___x_207_);
v___f_209_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__1___boxed), 13, 2);
lean_closure_set(v___f_209_, 0, v_fvars_190_);
lean_closure_set(v___f_209_, 1, v_body_205_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevBetaS(v_type_203_, v_fvars_190_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
v___y_210_ = _res.v0;
v___y_211_ = _res.v1;
}
if (v___y_211_ == 0)
{
lean_object* v___y_212_; uint8_t v___y_213_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevBetaS(v_value_204_, v_fvars_190_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
v___y_212_ = _res.v0;
v___y_213_ = _res.v1;
}
if (v___y_213_ == 0)
{
lean_object* v___x_214_; 
lean_inc(v___y_210_);
v___x_214_ = lean_sym_dsimp(v___y_210_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
if (lean_ptr_tag(v___x_214_) == 0)
{
lean_object* v_a_215_; lean_object* v___x_216_; 
v_a_215_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_a_215_);
lean_dec_ref_known(v___x_214_, 1);
lean_inc(v___y_212_);
v___x_216_ = lean_sym_dsimp(v___y_212_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
if (lean_ptr_tag(v___x_216_) == 0)
{
if (lean_obj_tag(v_a_215_) == 0)
{
lean_object* v_a_217_; 
lean_dec_ref_known(v_a_215_, 0);
v_a_217_ = lean_ctor_get(v___x_216_, 0);
lean_inc(v_a_217_);
lean_dec_ref_known(v___x_216_, 1);
if (lean_obj_tag(v_a_217_) == 0)
{
lean_dec_ref_known(v_a_217_, 0);
lean_dec_ref(v___f_209_);
return l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(v_declName_202_, v___y_210_, v___y_212_, v___f_208_, v_nondep_206_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
else
{
lean_object* v_e_x27_220_; 
lean_dec(v___y_212_);
lean_dec_ref(v___f_208_);
v_e_x27_220_ = lean_ctor_get(v_a_217_, 0);
lean_inc_ref(v_e_x27_220_);
lean_dec_ref_known(v_a_217_, 1);
return l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(v_declName_202_, v___y_210_, v_e_x27_220_, v___f_209_, v_nondep_206_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
}
else
{
lean_object* v_a_223_; 
lean_dec(v___y_210_);
lean_dec_ref(v___f_208_);
v_a_223_ = lean_ctor_get(v___x_216_, 0);
lean_inc(v_a_223_);
lean_dec_ref_known(v___x_216_, 1);
if (lean_obj_tag(v_a_223_) == 0)
{
lean_object* v_e_x27_224_; 
lean_dec_ref_known(v_a_223_, 0);
v_e_x27_224_ = lean_ctor_get(v_a_215_, 0);
lean_inc_ref(v_e_x27_224_);
lean_dec_ref_known(v_a_215_, 1);
return l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(v_declName_202_, v_e_x27_224_, v___y_212_, v___f_209_, v_nondep_206_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
else
{
lean_object* v_e_x27_227_; lean_object* v_e_x27_228_; 
lean_dec(v___y_212_);
v_e_x27_227_ = lean_ctor_get(v_a_215_, 0);
lean_inc_ref(v_e_x27_227_);
lean_dec_ref_known(v_a_215_, 1);
v_e_x27_228_ = lean_ctor_get(v_a_223_, 0);
lean_inc_ref(v_e_x27_228_);
lean_dec_ref_known(v_a_223_, 1);
return l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(v_declName_202_, v_e_x27_227_, v_e_x27_228_, v___f_209_, v_nondep_206_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
}
}
}
else
{
lean_dec(v_a_215_);
lean_dec(v___y_212_);
lean_dec(v___y_210_);
lean_dec_ref(v___f_209_);
lean_dec_ref(v___f_208_);
lean_dec(v_declName_202_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_216_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_216_);
lean_dec_ref(v___x_216_);
return _res;
}
}
else
{
lean_dec(v___y_212_);
lean_dec(v___y_210_);
lean_dec_ref(v___f_209_);
lean_dec_ref(v___f_208_);
lean_dec(v_declName_202_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_214_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_214_);
lean_dec_ref(v___x_214_);
return _res;
}
}
else
{
uint8_t v_tag_231_; 
lean_dec(v___y_210_);
lean_dec_ref(v___f_209_);
lean_dec_ref(v___f_208_);
lean_dec(v_declName_202_);
v_tag_231_ = 1;
struct lean_results_1 _res = {v___y_212_, v_tag_231_};
return _res;
}
}
else
{
uint8_t v_tag_232_; 
lean_dec_ref(v___f_209_);
lean_dec_ref(v___f_208_);
lean_dec_ref(v_value_204_);
lean_dec(v_declName_202_);
lean_dec_ref(v_fvars_190_);
v_tag_232_ = 1;
struct lean_results_1 _res = {v___y_210_, v_tag_232_};
return _res;
}
}
else
{
lean_object* v___y_233_; uint8_t v___y_234_; 
lean_inc_ref(v_fvars_190_);
lean_inc_ref(v_e_189_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevBetaS(v_e_189_, v_fvars_190_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
v___y_233_ = _res.v0;
v___y_234_ = _res.v1;
}
if (v___y_234_ == 0)
{
lean_object* v___x_235_; 
v___x_235_ = lean_sym_dsimp(v___y_233_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
if (lean_ptr_tag(v___x_235_) == 0)
{
lean_object* v_a_236_; 
v_a_236_ = lean_ctor_get(v___x_235_, 0);
lean_inc(v_a_236_);
lean_dec_ref_known(v___x_235_, 1);
if (lean_obj_tag(v_a_236_) == 0)
{
lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_251_; 
v_isSharedCheck_251_ = !lean_is_exclusive(v_a_236_);
if (v_isSharedCheck_251_ == 0)
{
v___x_238_ = v_a_236_;
v_isShared_239_ = v_isSharedCheck_251_;
goto v_resetjp_237_;
}
else
{
lean_dec(v_a_236_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_251_;
goto v_resetjp_237_;
}
v_resetjp_237_:
{
if (v_modified_191_ == 0)
{
lean_object* v___x_241_; 
lean_dec_ref(v_fvars_190_);
lean_dec_ref(v_e_189_);
if (v_isShared_239_ == 0)
{
v___x_241_ = v___x_238_;
goto v_reusejp_240_;
}
else
{
lean_object* v_reuseFailAlloc_243_; 
v_reuseFailAlloc_243_ = lean_alloc_ctor(0, 0, 1);
v___x_241_ = v_reuseFailAlloc_243_;
goto v_reusejp_240_;
}
v_reusejp_240_:
{
uint8_t v_tag_242_; 
lean_ctor_set_uint8(v___x_241_, 0, v_modified_191_);
v_tag_242_ = 0;
struct lean_results_1 _res = {v___x_241_, v_tag_242_};
return _res;
}
}
else
{
uint8_t v___x_244_; uint8_t v___x_245_; lean_object* v___y_246_; uint8_t v___y_247_; 
lean_del_object(v___x_238_);
v___x_244_ = 0;
v___x_245_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_190_, v_e_189_, v___x_244_, v___x_244_, v___x_245_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
v___y_246_ = _res.v0;
v___y_247_ = _res.v1;
}
lean_dec_ref(v_fvars_190_);
if (v___y_247_ == 0)
{
lean_object* v___x_248_; uint8_t v_tag_249_; 
v___x_248_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_248_, 0, v___y_246_);
lean_ctor_set_uint8(v___x_248_, sizeof(void*)*1, v___x_244_);
v_tag_249_ = 0;
struct lean_results_1 _res = {v___x_248_, v_tag_249_};
return _res;
}
else
{
uint8_t v_tag_250_; 
v_tag_250_ = 1;
struct lean_results_1 _res = {v___y_246_, v_tag_250_};
return _res;
}
}
}
}
else
{
lean_object* v_e_x27_252_; lean_object* v___x_254_; uint8_t v_isShared_255_; uint8_t v_isSharedCheck_265_; 
lean_dec_ref(v_e_189_);
v_e_x27_252_ = lean_ctor_get(v_a_236_, 0);
v_isSharedCheck_265_ = !lean_is_exclusive(v_a_236_);
if (v_isSharedCheck_265_ == 0)
{
v___x_254_ = v_a_236_;
v_isShared_255_ = v_isSharedCheck_265_;
goto v_resetjp_253_;
}
else
{
lean_inc(v_e_x27_252_);
lean_dec(v_a_236_);
v___x_254_ = lean_box(0);
v_isShared_255_ = v_isSharedCheck_265_;
goto v_resetjp_253_;
}
v_resetjp_253_:
{
uint8_t v___x_256_; uint8_t v___x_257_; lean_object* v___y_258_; uint8_t v___y_259_; 
v___x_256_ = 0;
v___x_257_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLetFVars(v_fvars_190_, v_e_x27_252_, v___x_256_, v___x_256_, v___x_257_, v_a_197_, v_a_198_, v_a_199_, v_a_200_);
v___y_258_ = _res.v0;
v___y_259_ = _res.v1;
}
lean_dec_ref(v_fvars_190_);
if (v___y_259_ == 0)
{
lean_object* v___x_261_; 
if (v_isShared_255_ == 0)
{
lean_ctor_set(v___x_254_, 0, v___y_258_);
v___x_261_ = v___x_254_;
goto v_reusejp_260_;
}
else
{
lean_object* v_reuseFailAlloc_263_; 
v_reuseFailAlloc_263_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v_reuseFailAlloc_263_, 0, v___y_258_);
v___x_261_ = v_reuseFailAlloc_263_;
goto v_reusejp_260_;
}
v_reusejp_260_:
{
uint8_t v_tag_262_; 
lean_ctor_set_uint8(v___x_261_, sizeof(void*)*1, v___x_256_);
v_tag_262_ = 0;
struct lean_results_1 _res = {v___x_261_, v_tag_262_};
return _res;
}
}
else
{
uint8_t v_tag_264_; 
lean_del_object(v___x_254_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_258_, v_tag_264_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_fvars_190_);
lean_dec_ref(v_e_189_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_235_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_235_);
lean_dec_ref(v___x_235_);
return _res;
}
}
else
{
uint8_t v_tag_266_; 
lean_dec_ref(v_fvars_190_);
lean_dec_ref(v_e_189_);
v_tag_266_ = 1;
struct lean_results_1 _res = {v___y_233_, v_tag_266_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___lam__0(lean_object* v_fvars_267_, lean_object* v_body_268_, uint8_t v_modified_269_, lean_object* v_x_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_){
_start:
{
lean_object* v___x_281_; 
v___x_281_ = lean_array_push(v_fvars_267_, v_x_270_);
return l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go(v_body_268_, v___x_281_, v_modified_269_, v___y_271_, v___y_272_, v___y_273_, v___y_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go___boxed(lean_object* v_e_284_, lean_object* v_fvars_285_, lean_object* v_modified_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_){
_start:
{
uint8_t v_modified_boxed_297_; lean_object* v_res_298_; 
v_modified_boxed_297_ = lean_unbox(v_modified_286_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go(v_e_284_, v_fvars_285_, v_modified_boxed_297_, v_a_287_, v_a_288_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_, v_a_295_);
v_res_298_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_298_, 0, _res.v0);
}
lean_dec(v_a_295_);
lean_dec_ref(v_a_294_);
lean_dec(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec_ref(v_a_290_);
lean_dec(v_a_289_);
lean_dec_ref(v_a_288_);
lean_dec(v_a_287_);
return v_res_298_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0(lean_object* v_fvarId_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___redArg(v_fvarId_299_, v___y_301_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0___boxed(lean_object* v_fvarId_309_, lean_object* v___y_310_, lean_object* v___y_311_, lean_object* v___y_312_, lean_object* v___y_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_){
_start:
{
lean_object* v_res_317_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkFVarS___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__0(v_fvarId_309_, v___y_310_, v___y_311_, v___y_312_, v___y_313_, v___y_314_, v___y_315_);
v_res_317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_317_, 0, _res.v0);
}
lean_dec(v___y_315_);
lean_dec_ref(v___y_314_);
lean_dec(v___y_313_);
lean_dec_ref(v___y_312_);
lean_dec(v___y_311_);
lean_dec_ref(v___y_310_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1(lean_object* v_00_u03b1_318_, lean_object* v_name_319_, lean_object* v_type_320_, lean_object* v_val_321_, lean_object* v_k_322_, uint8_t v_nondep_323_, uint8_t v_kind_324_, lean_object* v___y_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_, lean_object* v___y_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_){
_start:
{
return l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___redArg(v_name_319_, v_type_320_, v_val_321_, v_k_322_, v_nondep_323_, v_kind_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_, v___y_333_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1___boxed(lean_object** _args){
lean_object* v_00_u03b1_337_ = _args[0];
lean_object* v_name_338_ = _args[1];
lean_object* v_type_339_ = _args[2];
lean_object* v_val_340_ = _args[3];
lean_object* v_k_341_ = _args[4];
lean_object* v_nondep_342_ = _args[5];
lean_object* v_kind_343_ = _args[6];
lean_object* v___y_344_ = _args[7];
lean_object* v___y_345_ = _args[8];
lean_object* v___y_346_ = _args[9];
lean_object* v___y_347_ = _args[10];
lean_object* v___y_348_ = _args[11];
lean_object* v___y_349_ = _args[12];
lean_object* v___y_350_ = _args[13];
lean_object* v___y_351_ = _args[14];
lean_object* v___y_352_ = _args[15];
lean_object* v___y_353_ = _args[16];
_start:
{
uint8_t v_nondep_boxed_354_; uint8_t v_kind_boxed_355_; lean_object* v_res_356_; 
v_nondep_boxed_354_ = lean_unbox(v_nondep_342_);
v_kind_boxed_355_ = lean_unbox(v_kind_343_);
{
struct lean_results_1 _res = l_Lean_Meta_withLetDecl___at___00Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0_spec__1(v_00_u03b1_337_, v_name_338_, v_type_339_, v_val_340_, v_k_341_, v_nondep_boxed_354_, v_kind_boxed_355_, v___y_344_, v___y_345_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v___y_352_);
lean_dec_ref(v___y_351_);
lean_dec(v___y_350_);
lean_dec_ref(v___y_349_);
lean_dec(v___y_348_);
lean_dec_ref(v___y_347_);
lean_dec(v___y_346_);
lean_dec_ref(v___y_345_);
lean_dec(v___y_344_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0(lean_object* v_00_u03b1_357_, lean_object* v_name_358_, lean_object* v_type_359_, lean_object* v_val_360_, lean_object* v_k_361_, uint8_t v_nondep_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_, lean_object* v___y_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_){
_start:
{
return l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___redArg(v_name_358_, v_type_359_, v_val_360_, v_k_361_, v_nondep_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_, v___y_367_, v___y_368_, v___y_369_, v___y_370_, v___y_371_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0___boxed(lean_object* v_00_u03b1_375_, lean_object* v_name_376_, lean_object* v_type_377_, lean_object* v_val_378_, lean_object* v_k_379_, lean_object* v_nondep_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
uint8_t v_nondep_boxed_391_; lean_object* v_res_392_; 
v_nondep_boxed_391_ = lean_unbox(v_nondep_380_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_withLetDeclS___at___00__private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go_spec__0(v_00_u03b1_375_, v_name_376_, v_type_377_, v_val_378_, v_k_379_, v_nondep_boxed_391_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
v_res_392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_392_, 0, _res.v0);
}
lean_dec(v___y_389_);
lean_dec_ref(v___y_388_);
lean_dec(v___y_387_);
lean_dec_ref(v___y_386_);
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
return v_res_392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpLet(lean_object* v_e_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_406_ = ((lean_object*)(l_Lean_Meta_Sym_DSimp_dsimpLet___closed__0));
v___x_407_ = 0;
return l___private_Lean_Meta_Sym_DSimp_Let_0__Lean_Meta_Sym_DSimp_dsimpLet_go(v_e_395_, v___x_406_, v___x_407_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpLet___boxed(lean_object* v_e_410_, lean_object* v_a_411_, lean_object* v_a_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_){
_start:
{
lean_object* v_res_421_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpLet(v_e_410_, v_a_411_, v_a_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_);
v_res_421_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_421_, 0, _res.v0);
}
lean_dec(v_a_419_);
lean_dec_ref(v_a_418_);
lean_dec(v_a_417_);
lean_dec_ref(v_a_416_);
lean_dec(v_a_415_);
lean_dec_ref(v_a_414_);
lean_dec(v_a_413_);
lean_dec_ref(v_a_412_);
lean_dec(v_a_411_);
return v_res_421_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Let(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_DSimp_Let(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AbstractS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_DSimp_Let(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AbstractS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_Let(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_DSimp_Let(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_DSimp_Let(builtin);
}
#ifdef __cplusplus
}
#endif
