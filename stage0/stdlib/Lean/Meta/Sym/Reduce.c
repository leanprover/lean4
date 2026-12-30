// Lean compiler output
// Module: Lean.Meta.Sym.Reduce
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.WHNF import Lean.ProjFns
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
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_getLetValueS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Environment_getProjectionFnInfo_x3f(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isHeadBetaTargetFn(uint8_t, lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaRevS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Meta_reduceProj_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_reduceRecMatcher_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_foldProjs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateRevRangeS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceBeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceBeta_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Reduce_0__Lean_Meta_Sym_reduceZeta_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Reduce_0__Lean_Meta_Sym_reduceZeta_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Sym_reduceZeta_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Sym_reduceZeta_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_Sym_reduceZeta_x3f___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceZeta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceZeta_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceZetaDelta_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceZetaDelta_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceProjApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceProjApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceMatcherApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceMatcherApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceBeta_x3f(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
uint8_t v___x_9_; 
v___x_9_ = l_Lean_Expr_isApp(v_e_1_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; uint8_t v_tag_11_; 
v___x_10_ = lean_box(0);
v_tag_11_ = 0;
struct lean_results_1 _res = {v___x_10_, v_tag_11_};
return _res;
}
else
{
lean_object* v_f_12_; uint8_t v___x_13_; uint8_t v___x_14_; 
v_f_12_ = l_Lean_Expr_getAppFn(v_e_1_);
v___x_13_ = 0;
v___x_14_ = l_Lean_Expr_isHeadBetaTargetFn(v___x_13_, v_f_12_);
if (v___x_14_ == 0)
{
lean_object* v___x_15_; uint8_t v_tag_16_; 
lean_dec_ref(v_f_12_);
v___x_15_ = lean_box(0);
v_tag_16_ = 0;
struct lean_results_1 _res = {v___x_15_, v_tag_16_};
return _res;
}
else
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___y_20_; uint8_t v___y_21_; 
v___x_17_ = l_Lean_Expr_getAppNumArgs(v_e_1_);
v___x_18_ = lean_mk_empty_array_with_capacity(v___x_17_);
lean_dec(v___x_17_);
v___x_19_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_1_, v___x_18_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaRevS(v_f_12_, v___x_19_, v_a_2_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
lean_object* v___x_22_; uint8_t v_tag_23_; 
v___x_22_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_22_, 0, v___y_20_);
v_tag_23_ = 0;
struct lean_results_1 _res = {v___x_22_, v_tag_23_};
return _res;
}
else
{
uint8_t v_tag_24_; 
v_tag_24_ = 1;
struct lean_results_1 _res = {v___y_20_, v_tag_24_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceBeta_x3f___boxed(lean_object* v_e_25_, lean_object* v_a_26_, lean_object* v_a_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceBeta_x3f(v_e_25_, v_a_26_, v_a_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
lean_dec(v_a_27_);
lean_dec_ref(v_a_26_);
lean_dec_ref(v_e_25_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_Reduce_0__Lean_Meta_Sym_reduceZeta_x3f_go(lean_object* v_e_34_, lean_object* v_subst_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
if (lean_ptr_tag(v_e_34_) == 8)
{
lean_object* v_value_43_; lean_object* v_body_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___y_47_; uint8_t v___y_48_; 
v_value_43_ = lean_ctor_get(v_e_34_, 2);
lean_inc_ref(v_value_43_);
v_body_44_ = lean_ctor_get(v_e_34_, 3);
lean_inc_ref(v_body_44_);
lean_dec_ref_known(v_e_34_, 4);
v___x_45_ = lean_unsigned_to_nat(0u);
v___x_46_ = lean_array_get_size(v_subst_35_);
lean_inc_ref(v_subst_35_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateRevRangeS(v_value_43_, v___x_45_, v___x_46_, v_subst_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
v___y_47_ = _res.v0;
v___y_48_ = _res.v1;
}
if (v___y_48_ == 0)
{
lean_object* v___x_49_; 
v___x_49_ = lean_array_push(v_subst_35_, v___y_47_);
v_e_34_ = v_body_44_;
v_subst_35_ = v___x_49_;
goto _start;
}
else
{
lean_dec_ref(v_body_44_);
lean_dec_ref(v_subst_35_);
struct lean_results_1 _res = {v___y_47_, v___y_48_};
return _res;
}
}
else
{
lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_52_ = lean_unsigned_to_nat(0u);
v___x_53_ = lean_array_get_size(v_subst_35_);
return l_Lean_Meta_Sym_instantiateRevRangeS(v_e_34_, v___x_52_, v___x_53_, v_subst_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_Reduce_0__Lean_Meta_Sym_reduceZeta_x3f_go___boxed(lean_object* v_e_56_, lean_object* v_subst_57_, lean_object* v_a_58_, lean_object* v_a_59_, lean_object* v_a_60_, lean_object* v_a_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_){
_start:
{
lean_object* v_res_65_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Reduce_0__Lean_Meta_Sym_reduceZeta_x3f_go(v_e_56_, v_subst_57_, v_a_58_, v_a_59_, v_a_60_, v_a_61_, v_a_62_, v_a_63_);
v_res_65_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_65_, 0, _res.v0);
}
lean_dec(v_a_63_);
lean_dec_ref(v_a_62_);
lean_dec(v_a_61_);
lean_dec_ref(v_a_60_);
lean_dec(v_a_59_);
lean_dec_ref(v_a_58_);
return v_res_65_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0_spec__1(lean_object* v_f_66_, lean_object* v_a_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_){
_start:
{
lean_object* v___y_76_; lean_object* v___x_80_; uint8_t v_debug_81_; 
v___x_80_ = lean_st_ref_get(v___y_69_);
v_debug_81_ = lean_ctor_get_uint8(v___x_80_, sizeof(void*)*13);
lean_dec(v___x_80_);
if (v_debug_81_ == 0)
{
v___y_76_ = v___y_69_;
goto v___jp_75_;
}
else
{
lean_object* v___y_82_; uint8_t v___y_83_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_66_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
v___y_82_ = _res.v0;
v___y_83_ = _res.v1;
}
if (v___y_83_ == 0)
{
lean_object* v___y_84_; uint8_t v___y_85_; 
lean_dec(v___y_82_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_67_, v___y_68_, v___y_69_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
v___y_84_ = _res.v0;
v___y_85_ = _res.v1;
}
if (v___y_85_ == 0)
{
lean_dec(v___y_84_);
v___y_76_ = v___y_69_;
goto v___jp_75_;
}
else
{
uint8_t v_tag_86_; 
lean_dec_ref(v_a_67_);
lean_dec_ref(v_f_66_);
v_tag_86_ = 1;
struct lean_results_1 _res = {v___y_84_, v_tag_86_};
return _res;
}
}
else
{
uint8_t v_tag_87_; 
lean_dec_ref(v_a_67_);
lean_dec_ref(v_f_66_);
v_tag_87_ = 1;
struct lean_results_1 _res = {v___y_82_, v_tag_87_};
return _res;
}
}
v___jp_75_:
{
lean_object* v___x_77_; 
v___x_77_ = l_Lean_Expr_app___override(v_f_66_, v_a_67_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_77_, v___y_76_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_f_88_, lean_object* v_a_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_, lean_object* v___y_96_){
_start:
{
lean_object* v_res_97_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0_spec__1(v_f_88_, v_a_89_, v___y_90_, v___y_91_, v___y_92_, v___y_93_, v___y_94_, v___y_95_);
v_res_97_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_97_, 0, _res.v0);
}
lean_dec(v___y_95_);
lean_dec_ref(v___y_94_);
lean_dec(v___y_93_);
lean_dec_ref(v___y_92_);
lean_dec(v___y_91_);
lean_dec_ref(v___y_90_);
return v_res_97_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0(lean_object* v_args_98_, lean_object* v_endIdx_99_, lean_object* v_b_100_, lean_object* v_i_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
uint8_t v___x_109_; 
v___x_109_ = lean_nat_dec_le(v_endIdx_99_, v_i_101_);
if (v___x_109_ == 0)
{
lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
v___x_110_ = l_Lean_instInhabitedExpr;
v___x_111_ = lean_array_get_borrowed(v___x_110_, v_args_98_, v_i_101_);
lean_inc(v___x_111_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0_spec__1(v_b_100_, v___x_111_, v___y_102_, v___y_103_, v___y_104_, v___y_105_, v___y_106_, v___y_107_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_unsigned_to_nat(1u);
v___x_115_ = lean_nat_add(v_i_101_, v___x_114_);
lean_dec(v_i_101_);
v_b_100_ = v___y_112_;
v_i_101_ = v___x_115_;
goto _start;
}
else
{
lean_dec(v_i_101_);
struct lean_results_1 _res = {v___y_112_, v___y_113_};
return _res;
}
}
else
{
uint8_t v_tag_118_; 
lean_dec(v_i_101_);
v_tag_118_ = 0;
struct lean_results_1 _res = {v_b_100_, v_tag_118_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0___boxed(lean_object* v_args_119_, lean_object* v_endIdx_120_, lean_object* v_b_121_, lean_object* v_i_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_){
_start:
{
lean_object* v_res_130_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0(v_args_119_, v_endIdx_120_, v_b_121_, v_i_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_);
v_res_130_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_130_, 0, _res.v0);
}
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
lean_dec(v_endIdx_120_);
lean_dec_ref(v_args_119_);
return v_res_130_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0(lean_object* v_f_131_, lean_object* v_args_132_, lean_object* v___y_133_, lean_object* v___y_134_, lean_object* v___y_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_){
_start:
{
lean_object* v___x_140_; lean_object* v___x_141_; 
v___x_140_ = lean_unsigned_to_nat(0u);
v___x_141_ = lean_array_get_size(v_args_132_);
return l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0_spec__0(v_args_132_, v___x_141_, v_f_131_, v___x_140_, v___y_133_, v___y_134_, v___y_135_, v___y_136_, v___y_137_, v___y_138_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0___boxed(lean_object* v_f_144_, lean_object* v_args_145_, lean_object* v___y_146_, lean_object* v___y_147_, lean_object* v___y_148_, lean_object* v___y_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_){
_start:
{
lean_object* v_res_153_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0(v_f_144_, v_args_145_, v___y_146_, v___y_147_, v___y_148_, v___y_149_, v___y_150_, v___y_151_);
v_res_153_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_153_, 0, _res.v0);
}
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
lean_dec(v___y_149_);
lean_dec_ref(v___y_148_);
lean_dec(v___y_147_);
lean_dec_ref(v___y_146_);
lean_dec_ref(v_args_145_);
return v_res_153_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceZeta_x3f(lean_object* v_e_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_, lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
lean_object* v_f_164_; 
v_f_164_ = l_Lean_Expr_getAppFn(v_e_156_);
if (lean_ptr_tag(v_f_164_) == 8)
{
lean_object* v___x_165_; lean_object* v___y_166_; uint8_t v___y_167_; 
v___x_165_ = ((lean_object*)(l_Lean_Meta_Sym_reduceZeta_x3f___closed__0));
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_Reduce_0__Lean_Meta_Sym_reduceZeta_x3f_go(v_f_164_, v___x_165_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_166_ = _res.v0;
v___y_167_ = _res.v1;
}
if (v___y_167_ == 0)
{
uint8_t v___x_168_; 
v___x_168_ = l_Lean_Expr_isApp(v_e_156_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; uint8_t v_tag_170_; 
v___x_169_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_169_, 0, v___y_166_);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
else
{
lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___y_173_; uint8_t v___y_174_; 
v___x_171_ = l_Lean_Expr_getAppNumArgs(v_e_156_);
v___x_172_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_171_, v_e_156_);
lean_dec(v___x_171_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0(v___y_166_, v___x_172_, v_a_157_, v_a_158_, v_a_159_, v_a_160_, v_a_161_, v_a_162_);
v___y_173_ = _res.v0;
v___y_174_ = _res.v1;
}
lean_dec_ref(v___x_172_);
if (v___y_174_ == 0)
{
lean_object* v___x_175_; uint8_t v_tag_176_; 
v___x_175_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_175_, 0, v___y_173_);
v_tag_176_ = 0;
struct lean_results_1 _res = {v___x_175_, v_tag_176_};
return _res;
}
else
{
uint8_t v_tag_177_; 
v_tag_177_ = 1;
struct lean_results_1 _res = {v___y_173_, v_tag_177_};
return _res;
}
}
}
else
{
uint8_t v_tag_178_; 
v_tag_178_ = 1;
struct lean_results_1 _res = {v___y_166_, v_tag_178_};
return _res;
}
}
else
{
lean_object* v___x_179_; uint8_t v_tag_180_; 
lean_dec_ref(v_f_164_);
v___x_179_ = lean_box(0);
v_tag_180_ = 0;
struct lean_results_1 _res = {v___x_179_, v_tag_180_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceZeta_x3f___boxed(lean_object* v_e_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_, lean_object* v_a_186_, lean_object* v_a_187_, lean_object* v_a_188_){
_start:
{
lean_object* v_res_189_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZeta_x3f(v_e_181_, v_a_182_, v_a_183_, v_a_184_, v_a_185_, v_a_186_, v_a_187_);
v_res_189_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_189_, 0, _res.v0);
}
lean_dec(v_a_187_);
lean_dec_ref(v_a_186_);
lean_dec(v_a_185_);
lean_dec_ref(v_a_184_);
lean_dec(v_a_183_);
lean_dec_ref(v_a_182_);
lean_dec_ref(v_e_181_);
return v_res_189_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceZetaDelta_x3f(lean_object* v_e_190_, lean_object* v_unfold_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = l_Lean_Expr_getAppFn(v_e_190_);
if (lean_ptr_tag(v___x_199_) == 1)
{
lean_object* v_fvarId_200_; lean_object* v___x_201_; uint8_t v___x_202_; 
v_fvarId_200_ = lean_ctor_get(v___x_199_, 0);
lean_inc_n(v_fvarId_200_, 2);
lean_dec_ref_known(v___x_199_, 1);
v___x_201_ = lean_apply_1(v_unfold_191_, v_fvarId_200_);
v___x_202_ = lean_unbox(v___x_201_);
if (v___x_202_ == 0)
{
lean_object* v___x_203_; uint8_t v_tag_204_; 
lean_dec(v_fvarId_200_);
v___x_203_ = lean_box(0);
v_tag_204_ = 0;
struct lean_results_1 _res = {v___x_203_, v_tag_204_};
return _res;
}
else
{
lean_object* v___y_205_; uint8_t v___y_206_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getLetValueS_x3f(v_fvarId_200_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (v___y_206_ == 0)
{
if (lean_obj_tag(v___y_205_) == 1)
{
lean_object* v_val_207_; uint8_t v___x_208_; 
v_val_207_ = lean_ctor_get(v___y_205_, 0);
v___x_208_ = l_Lean_Expr_isApp(v_e_190_);
if (v___x_208_ == 0)
{
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
else
{
lean_object* v___x_210_; uint8_t v_isShared_211_; uint8_t v_isSharedCheck_221_; 
lean_inc(v_val_207_);
v_isSharedCheck_221_ = !lean_is_exclusive(v___y_205_);
if (v_isSharedCheck_221_ == 0)
{
lean_object* v_unused_222_; 
v_unused_222_ = lean_ctor_get(v___y_205_, 0);
lean_dec(v_unused_222_);
v___x_210_ = v___y_205_;
v_isShared_211_ = v_isSharedCheck_221_;
goto v_resetjp_209_;
}
else
{
lean_dec(v___y_205_);
v___x_210_ = lean_box(0);
v_isShared_211_ = v_isSharedCheck_221_;
goto v_resetjp_209_;
}
v_resetjp_209_:
{
lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___y_214_; uint8_t v___y_215_; 
v___x_212_ = l_Lean_Expr_getAppNumArgs(v_e_190_);
v___x_213_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_212_, v_e_190_);
lean_dec(v___x_212_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppNS___at___00Lean_Meta_Sym_reduceZeta_x3f_spec__0(v_val_207_, v___x_213_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_);
v___y_214_ = _res.v0;
v___y_215_ = _res.v1;
}
lean_dec_ref(v___x_213_);
if (v___y_215_ == 0)
{
lean_object* v___x_217_; 
if (v_isShared_211_ == 0)
{
lean_ctor_set(v___x_210_, 0, v___y_214_);
v___x_217_ = v___x_210_;
goto v_reusejp_216_;
}
else
{
lean_object* v_reuseFailAlloc_219_; 
v_reuseFailAlloc_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_219_, 0, v___y_214_);
v___x_217_ = v_reuseFailAlloc_219_;
goto v_reusejp_216_;
}
v_reusejp_216_:
{
uint8_t v_tag_218_; 
v_tag_218_ = 0;
struct lean_results_1 _res = {v___x_217_, v_tag_218_};
return _res;
}
}
else
{
uint8_t v_tag_220_; 
lean_del_object(v___x_210_);
v_tag_220_ = 1;
struct lean_results_1 _res = {v___y_214_, v_tag_220_};
return _res;
}
}
}
}
else
{
lean_object* v___x_223_; uint8_t v_tag_224_; 
lean_dec(v___y_205_);
v___x_223_ = lean_box(0);
v_tag_224_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_224_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
}
}
else
{
lean_object* v___x_225_; uint8_t v_tag_226_; 
lean_dec_ref(v___x_199_);
lean_dec_ref(v_unfold_191_);
v___x_225_ = lean_box(0);
v_tag_226_ = 0;
struct lean_results_1 _res = {v___x_225_, v_tag_226_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceZetaDelta_x3f___boxed(lean_object* v_e_227_, lean_object* v_unfold_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_, lean_object* v_a_234_, lean_object* v_a_235_){
_start:
{
lean_object* v_res_236_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceZetaDelta_x3f(v_e_227_, v_unfold_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_, v_a_234_);
v_res_236_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_236_, 0, _res.v0);
}
lean_dec(v_a_234_);
lean_dec_ref(v_a_233_);
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec_ref(v_e_227_);
return v_res_236_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg(lean_object* v_declName_237_, lean_object* v___y_238_){
_start:
{
lean_object* v___x_240_; lean_object* v_env_241_; lean_object* v___x_242_; uint8_t v_tag_243_; 
v___x_240_ = lean_st_ref_get(v___y_238_);
v_env_241_ = lean_ctor_get(v___x_240_, 0);
lean_inc_ref(v_env_241_);
lean_dec(v___x_240_);
v___x_242_ = l_Lean_Environment_getProjectionFnInfo_x3f(v_env_241_, v_declName_237_);
lean_dec_ref(v_env_241_);
v_tag_243_ = 0;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg___boxed(lean_object* v_declName_244_, lean_object* v___y_245_, lean_object* v___y_246_){
_start:
{
lean_object* v_res_247_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg(v_declName_244_, v___y_245_);
v_res_247_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_247_, 0, _res.v0);
}
lean_dec(v___y_245_);
return v_res_247_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0(lean_object* v_declName_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_, lean_object* v___y_253_, lean_object* v___y_254_){
_start:
{
return l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg(v_declName_248_, v___y_254_);
}
}
LEAN_EXPORT lean_object* l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___boxed(lean_object* v_declName_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_){
_start:
{
lean_object* v_res_266_; 
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0(v_declName_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_);
v_res_266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_266_, 0, _res.v0);
}
lean_dec(v___y_264_);
lean_dec_ref(v___y_263_);
lean_dec(v___y_262_);
lean_dec_ref(v___y_261_);
lean_dec(v___y_260_);
lean_dec_ref(v___y_259_);
return v_res_266_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceProjApp_x3f(lean_object* v_e_267_, lean_object* v_a_268_, lean_object* v_a_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_){
_start:
{
lean_object* v___y_276_; lean_object* v___y_277_; lean_object* v___x_284_; 
v___x_284_ = l_Lean_Expr_getAppFn(v_e_267_);
if (lean_ptr_tag(v___x_284_) == 4)
{
lean_object* v_declName_285_; lean_object* v___y_286_; uint8_t v___y_287_; 
v_declName_285_ = lean_ctor_get(v___x_284_, 0);
lean_inc(v_declName_285_);
lean_dec_ref_known(v___x_284_, 2);
{
struct lean_results_1 _res = l_Lean_getProjectionFnInfo_x3f___at___00Lean_Meta_Sym_reduceProjApp_x3f_spec__0___redArg(v_declName_285_, v_a_273_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (lean_obj_tag(v___y_286_) == 1)
{
lean_object* v_val_288_; uint8_t v_fromClass_289_; 
v_val_288_ = lean_ctor_get(v___y_286_, 0);
lean_inc(v_val_288_);
lean_dec_ref_known(v___y_286_, 1);
v_fromClass_289_ = lean_ctor_get_uint8(v_val_288_, sizeof(void*)*3);
lean_dec(v_val_288_);
if (v_fromClass_289_ == 0)
{
lean_object* v___y_290_; uint8_t v___y_291_; 
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v_e_267_, v_fromClass_289_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
v___y_290_ = _res.v0;
v___y_291_ = _res.v1;
}
if (v___y_291_ == 0)
{
if (lean_obj_tag(v___y_290_) == 1)
{
lean_object* v_val_292_; lean_object* v___y_294_; lean_object* v___x_305_; uint8_t v_transparency_306_; lean_object* v___x_307_; uint8_t v___x_308_; uint8_t v___x_309_; 
v_val_292_ = lean_ctor_get(v___y_290_, 0);
lean_inc(v_val_292_);
lean_dec_ref_known(v___y_290_, 1);
v___x_305_ = l_Lean_Meta_Context_config(v_a_270_);
v_transparency_306_ = lean_ctor_get_uint8(v___x_305_, 9);
lean_dec_ref(v___x_305_);
v___x_307_ = l_Lean_Expr_getAppFn(v_val_292_);
v___x_308_ = 2;
v___x_309_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_306_, v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v_keyedConfig_310_; uint8_t v_trackZetaDelta_311_; lean_object* v_zetaDeltaSet_312_; lean_object* v_lctx_313_; lean_object* v_localInstances_314_; lean_object* v_defEqCtx_x3f_315_; lean_object* v_synthPendingDepth_316_; lean_object* v_customCanUnfoldPredicate_x3f_317_; uint8_t v_univApprox_318_; uint8_t v_inTypeClassResolution_319_; uint8_t v_cacheInferType_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v_keyedConfig_310_ = lean_ctor_get(v_a_270_, 0);
v_trackZetaDelta_311_ = lean_ctor_get_uint8(v_a_270_, sizeof(void*)*7);
v_zetaDeltaSet_312_ = lean_ctor_get(v_a_270_, 1);
v_lctx_313_ = lean_ctor_get(v_a_270_, 2);
v_localInstances_314_ = lean_ctor_get(v_a_270_, 3);
v_defEqCtx_x3f_315_ = lean_ctor_get(v_a_270_, 4);
v_synthPendingDepth_316_ = lean_ctor_get(v_a_270_, 5);
v_customCanUnfoldPredicate_x3f_317_ = lean_ctor_get(v_a_270_, 6);
v_univApprox_318_ = lean_ctor_get_uint8(v_a_270_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_319_ = lean_ctor_get_uint8(v_a_270_, sizeof(void*)*7 + 2);
v_cacheInferType_320_ = lean_ctor_get_uint8(v_a_270_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_310_);
v___x_321_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_308_, v_keyedConfig_310_);
lean_inc(v_customCanUnfoldPredicate_x3f_317_);
lean_inc(v_synthPendingDepth_316_);
lean_inc(v_defEqCtx_x3f_315_);
lean_inc_ref(v_localInstances_314_);
lean_inc_ref(v_lctx_313_);
lean_inc(v_zetaDeltaSet_312_);
v___x_322_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_322_, 0, v___x_321_);
lean_ctor_set(v___x_322_, 1, v_zetaDeltaSet_312_);
lean_ctor_set(v___x_322_, 2, v_lctx_313_);
lean_ctor_set(v___x_322_, 3, v_localInstances_314_);
lean_ctor_set(v___x_322_, 4, v_defEqCtx_x3f_315_);
lean_ctor_set(v___x_322_, 5, v_synthPendingDepth_316_);
lean_ctor_set(v___x_322_, 6, v_customCanUnfoldPredicate_x3f_317_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*7, v_trackZetaDelta_311_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*7 + 1, v_univApprox_318_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*7 + 2, v_inTypeClassResolution_319_);
lean_ctor_set_uint8(v___x_322_, sizeof(void*)*7 + 3, v_cacheInferType_320_);
{
struct lean_results_1 _res = l_Lean_Meta_reduceProj_x3f(v___x_307_, v___x_322_, v_a_271_, v_a_272_, v_a_273_);
v___x_323_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_323_, 0, _res.v0);
}
lean_dec_ref_known(v___x_322_, 7);
v___y_294_ = v___x_323_;
goto v___jp_293_;
}
else
{
lean_object* v___x_324_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceProj_x3f(v___x_307_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
v___x_324_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_324_, 0, _res.v0);
}
v___y_294_ = v___x_324_;
goto v___jp_293_;
}
v___jp_293_:
{
if (lean_ptr_tag(v___y_294_) == 0)
{
lean_object* v_a_295_; 
v_a_295_ = lean_ctor_get(v___y_294_, 0);
lean_inc(v_a_295_);
lean_dec_ref_known(v___y_294_, 1);
if (lean_obj_tag(v_a_295_) == 1)
{
lean_object* v_val_296_; uint8_t v___x_297_; 
v_val_296_ = lean_ctor_get(v_a_295_, 0);
lean_inc(v_val_296_);
lean_dec_ref_known(v_a_295_, 1);
v___x_297_ = l_Lean_Expr_isApp(v_val_292_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; 
lean_dec(v_val_292_);
v___x_298_ = ((lean_object*)(l_Lean_Meta_Sym_reduceZeta_x3f___closed__0));
v___y_276_ = v_val_296_;
v___y_277_ = v___x_298_;
goto v___jp_275_;
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; 
v___x_299_ = l_Lean_Expr_getAppNumArgs(v_val_292_);
v___x_300_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_299_, v_val_292_);
lean_dec(v_val_292_);
lean_dec(v___x_299_);
v___y_276_ = v_val_296_;
v___y_277_ = v___x_300_;
goto v___jp_275_;
}
}
else
{
lean_object* v___x_301_; uint8_t v_tag_302_; 
lean_dec(v_a_295_);
lean_dec(v_val_292_);
v___x_301_ = lean_box(0);
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
}
else
{
lean_object* v_a_303_; uint8_t v_tag_304_; 
lean_dec(v_val_292_);
v_a_303_ = lean_ctor_get(v___y_294_, 0);
lean_inc(v_a_303_);
lean_dec_ref_known(v___y_294_, 1);
v_tag_304_ = 1;
struct lean_results_1 _res = {v_a_303_, v_tag_304_};
return _res;
}
}
}
else
{
lean_object* v___x_325_; uint8_t v_tag_326_; 
lean_dec(v___y_290_);
v___x_325_ = lean_box(0);
v_tag_326_ = 0;
struct lean_results_1 _res = {v___x_325_, v_tag_326_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_290_, v___y_291_};
return _res;
}
}
else
{
lean_object* v___x_327_; uint8_t v_tag_328_; 
lean_dec_ref(v_e_267_);
v___x_327_ = lean_box(0);
v_tag_328_ = 0;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
}
else
{
lean_object* v___x_329_; uint8_t v_tag_330_; 
lean_dec(v___y_286_);
lean_dec_ref(v_e_267_);
v___x_329_ = lean_box(0);
v_tag_330_ = 0;
struct lean_results_1 _res = {v___x_329_, v_tag_330_};
return _res;
}
}
else
{
lean_object* v___x_331_; uint8_t v_tag_332_; 
lean_dec_ref(v___x_284_);
lean_dec_ref(v_e_267_);
v___x_331_ = lean_box(0);
v_tag_332_ = 0;
struct lean_results_1 _res = {v___x_331_, v_tag_332_};
return _res;
}
v___jp_275_:
{
lean_object* v___x_278_; lean_object* v___y_279_; uint8_t v___y_280_; 
v___x_278_ = l_Lean_mkAppN(v___y_276_, v___y_277_);
lean_dec_ref(v___y_277_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_278_, v_a_268_, v_a_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
lean_object* v___x_281_; uint8_t v_tag_282_; 
v___x_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_281_, 0, v___y_279_);
v_tag_282_ = 0;
struct lean_results_1 _res = {v___x_281_, v_tag_282_};
return _res;
}
else
{
uint8_t v_tag_283_; 
v_tag_283_ = 1;
struct lean_results_1 _res = {v___y_279_, v_tag_283_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceProjApp_x3f___boxed(lean_object* v_e_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_){
_start:
{
lean_object* v_res_341_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceProjApp_x3f(v_e_333_, v_a_334_, v_a_335_, v_a_336_, v_a_337_, v_a_338_, v_a_339_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v_a_339_);
lean_dec_ref(v_a_338_);
lean_dec(v_a_337_);
lean_dec_ref(v_a_336_);
lean_dec(v_a_335_);
lean_dec_ref(v_a_334_);
return v_res_341_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_reduceMatcherApp_x3f(lean_object* v_e_342_, lean_object* v_a_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_){
_start:
{
lean_object* v___y_350_; uint8_t v___y_351_; 
{
struct lean_results_1 _res = l_Lean_Meta_reduceRecMatcher_x3f(v_e_342_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v___y_350_ = _res.v0;
v___y_351_ = _res.v1;
}
if (v___y_351_ == 0)
{
if (lean_obj_tag(v___y_350_) == 1)
{
lean_object* v_val_352_; lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_366_; 
v_val_352_ = lean_ctor_get(v___y_350_, 0);
v_isSharedCheck_366_ = !lean_is_exclusive(v___y_350_);
if (v_isSharedCheck_366_ == 0)
{
v___x_354_ = v___y_350_;
v_isShared_355_ = v_isSharedCheck_366_;
goto v_resetjp_353_;
}
else
{
lean_inc(v_val_352_);
lean_dec(v___y_350_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_366_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___y_356_; uint8_t v___y_357_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_foldProjs(v_val_352_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v___y_356_ = _res.v0;
v___y_357_ = _res.v1;
}
if (v___y_357_ == 0)
{
lean_object* v___y_358_; uint8_t v___y_359_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v___y_356_, v_a_343_, v_a_344_, v_a_345_, v_a_346_, v_a_347_, v_a_348_);
v___y_358_ = _res.v0;
v___y_359_ = _res.v1;
}
if (v___y_359_ == 0)
{
lean_object* v___x_361_; 
if (v_isShared_355_ == 0)
{
lean_ctor_set(v___x_354_, 0, v___y_358_);
v___x_361_ = v___x_354_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v___y_358_);
v___x_361_ = v_reuseFailAlloc_363_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
uint8_t v_tag_362_; 
v_tag_362_ = 0;
struct lean_results_1 _res = {v___x_361_, v_tag_362_};
return _res;
}
}
else
{
uint8_t v_tag_364_; 
lean_del_object(v___x_354_);
v_tag_364_ = 1;
struct lean_results_1 _res = {v___y_358_, v_tag_364_};
return _res;
}
}
else
{
uint8_t v_tag_365_; 
lean_del_object(v___x_354_);
v_tag_365_ = 1;
struct lean_results_1 _res = {v___y_356_, v_tag_365_};
return _res;
}
}
}
else
{
lean_object* v___x_367_; uint8_t v_tag_368_; 
lean_dec(v___y_350_);
v___x_367_ = lean_box(0);
v_tag_368_ = 0;
struct lean_results_1 _res = {v___x_367_, v_tag_368_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_350_, v___y_351_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_reduceMatcherApp_x3f___boxed(lean_object* v_e_369_, lean_object* v_a_370_, lean_object* v_a_371_, lean_object* v_a_372_, lean_object* v_a_373_, lean_object* v_a_374_, lean_object* v_a_375_, lean_object* v_a_376_){
_start:
{
lean_object* v_res_377_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceMatcherApp_x3f(v_e_369_, v_a_370_, v_a_371_, v_a_372_, v_a_373_, v_a_374_, v_a_375_);
v_res_377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_377_, 0, _res.v0);
}
lean_dec(v_a_375_);
lean_dec_ref(v_a_374_);
lean_dec(v_a_373_);
lean_dec_ref(v_a_372_);
lean_dec(v_a_371_);
lean_dec_ref(v_a_370_);
lean_dec_ref(v_e_369_);
return v_res_377_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_ProjFns(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_ProjFns(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_ProjFns(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_Reduce(builtin);
}
#ifdef __cplusplus
}
#endif
