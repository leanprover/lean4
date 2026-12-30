// Lean compiler output
// Module: Lean.Elab.Tactic.VCGen.Reduce
// Imports: public import Lean.Meta.Sym.SymM import Lean.Meta.WHNF import Lean.Meta.Sym.Util import Lean.Meta.Sym.InstantiateS import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.Reduce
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
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_projectCore_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Sym_unfoldReducible(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
uint8_t l_Lean_Environment_isProjectionFn(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommonInc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_betaRevS(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppRev(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reduceMatcherApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_unfoldDefinition_x3f(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceHead_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceHead_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceHead(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceHead___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_){
_start:
{
if (lean_ptr_tag(v_e_1_) == 11)
{
lean_object* v_idx_7_; lean_object* v_struct_8_; lean_object* v___x_9_; 
v_idx_7_ = lean_ctor_get(v_e_1_, 1);
lean_inc(v_idx_7_);
v_struct_8_ = lean_ctor_get(v_e_1_, 2);
lean_inc_ref_n(v_struct_8_, 2);
lean_dec_ref_known(v_e_1_, 3);
v___x_9_ = lean_whnf(v_struct_8_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
if (lean_ptr_tag(v___x_9_) == 0)
{
lean_object* v_a_10_; lean_object* v___y_11_; uint8_t v___y_12_; 
v_a_10_ = lean_ctor_get(v___x_9_, 0);
lean_inc_n(v_a_10_, 2);
lean_dec_ref_known(v___x_9_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_projectCore_x3f___redArg(v_a_10_, v_idx_7_, v_a_2_, v_a_5_);
v___y_11_ = _res.v0;
v___y_12_ = _res.v1;
}
lean_dec(v_idx_7_);
if (v___y_12_ == 0)
{
if (lean_obj_tag(v___y_11_) == 1)
{
lean_object* v_val_13_; size_t v___x_14_; size_t v___x_15_; uint8_t v___x_16_; 
v_val_13_ = lean_ctor_get(v___y_11_, 0);
v___x_14_ = lean_ptr_addr(v_struct_8_);
lean_dec_ref(v_struct_8_);
v___x_15_ = lean_ptr_addr(v_a_10_);
lean_dec(v_a_10_);
v___x_16_ = lean_usize_dec_eq(v___x_14_, v___x_15_);
if (v___x_16_ == 0)
{
lean_object* v___x_18_; uint8_t v_isShared_19_; uint8_t v_isSharedCheck_27_; 
lean_inc(v_val_13_);
v_isSharedCheck_27_ = !lean_is_exclusive(v___y_11_);
if (v_isSharedCheck_27_ == 0)
{
lean_object* v_unused_28_; 
v_unused_28_ = lean_ctor_get(v___y_11_, 0);
lean_dec(v_unused_28_);
v___x_18_ = v___y_11_;
v_isShared_19_ = v_isSharedCheck_27_;
goto v_resetjp_17_;
}
else
{
lean_dec(v___y_11_);
v___x_18_ = lean_box(0);
v_isShared_19_ = v_isSharedCheck_27_;
goto v_resetjp_17_;
}
v_resetjp_17_:
{
lean_object* v___y_20_; uint8_t v___y_21_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_unfoldReducible(v_val_13_, v_a_2_, v_a_3_, v_a_4_, v_a_5_);
v___y_20_ = _res.v0;
v___y_21_ = _res.v1;
}
if (v___y_21_ == 0)
{
lean_object* v___x_23_; 
if (v_isShared_19_ == 0)
{
lean_ctor_set(v___x_18_, 0, v___y_20_);
v___x_23_ = v___x_18_;
goto v_reusejp_22_;
}
else
{
lean_object* v_reuseFailAlloc_25_; 
v_reuseFailAlloc_25_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_25_, 0, v___y_20_);
v___x_23_ = v_reuseFailAlloc_25_;
goto v_reusejp_22_;
}
v_reusejp_22_:
{
uint8_t v_tag_24_; 
v_tag_24_ = 0;
struct lean_results_1 _res = {v___x_23_, v_tag_24_};
return _res;
}
}
else
{
uint8_t v_tag_26_; 
lean_del_object(v___x_18_);
v_tag_26_ = 1;
struct lean_results_1 _res = {v___y_20_, v_tag_26_};
return _res;
}
}
}
else
{
struct lean_results_1 _res = {v___y_11_, v___y_12_};
return _res;
}
}
else
{
lean_object* v___x_29_; uint8_t v_tag_30_; 
lean_dec(v___y_11_);
lean_dec(v_a_10_);
lean_dec_ref(v_struct_8_);
v___x_29_ = lean_box(0);
v_tag_30_ = 0;
struct lean_results_1 _res = {v___x_29_, v_tag_30_};
return _res;
}
}
else
{
lean_dec(v_a_10_);
lean_dec_ref(v_struct_8_);
struct lean_results_1 _res = {v___y_11_, v___y_12_};
return _res;
}
}
else
{
lean_object* v_a_31_; uint8_t v_tag_32_; 
lean_dec_ref(v_struct_8_);
lean_dec(v_idx_7_);
v_a_31_ = lean_ctor_get(v___x_9_, 0);
lean_inc(v_a_31_);
lean_dec_ref_known(v___x_9_, 1);
v_tag_32_ = 1;
struct lean_results_1 _res = {v_a_31_, v_tag_32_};
return _res;
}
}
else
{
lean_object* v___x_33_; uint8_t v_tag_34_; 
lean_dec_ref(v_e_1_);
v___x_33_ = lean_box(0);
v_tag_34_ = 0;
struct lean_results_1 _res = {v___x_33_, v_tag_34_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f___boxed(lean_object* v_e_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_){
_start:
{
lean_object* v_res_41_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f(v_e_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_);
v_res_41_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_41_, 0, _res.v0);
}
lean_dec(v_a_39_);
lean_dec_ref(v_a_38_);
lean_dec(v_a_37_);
lean_dec_ref(v_a_36_);
return v_res_41_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg(lean_object* v_declName_42_, lean_object* v___y_43_){
_start:
{
lean_object* v___x_45_; lean_object* v_env_46_; uint8_t v___x_47_; uint8_t v_tag_48_; lean_object* v___x_49_; 
v___x_45_ = lean_st_ref_get(v___y_43_);
v_env_46_ = lean_ctor_get(v___x_45_, 0);
lean_inc_ref(v_env_46_);
lean_dec(v___x_45_);
v___x_47_ = l_Lean_Environment_isProjectionFn(v_env_46_, v_declName_42_);
lean_dec_ref(v_env_46_);
v_tag_48_ = 0;
v___x_49_ = lean_box(v___x_47_);
struct lean_results_1 _res = {v___x_49_, v_tag_48_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg___boxed(lean_object* v_declName_50_, lean_object* v___y_51_, lean_object* v___y_52_){
_start:
{
lean_object* v_res_53_; 
{
struct lean_results_1 _res = l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg(v_declName_50_, v___y_51_);
v_res_53_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_53_, 0, _res.v0);
}
lean_dec(v___y_51_);
return v_res_53_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1(lean_object* v_declName_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_, lean_object* v___y_60_){
_start:
{
return l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg(v_declName_54_, v___y_60_);
}
}
LEAN_EXPORT lean_object* l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___boxed(lean_object* v_declName_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_, lean_object* v___y_71_){
_start:
{
lean_object* v_res_72_; 
{
struct lean_results_1 _res = l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1(v_declName_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_);
v_res_72_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_72_, 0, _res.v0);
}
lean_dec(v___y_70_);
lean_dec_ref(v___y_69_);
lean_dec(v___y_68_);
lean_dec_ref(v___y_67_);
lean_dec(v___y_66_);
lean_dec_ref(v___y_65_);
return v_res_72_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg(lean_object* v_mvarId_73_, lean_object* v___y_74_){
_start:
{
lean_object* v___x_76_; lean_object* v_mctx_77_; lean_object* v___x_78_; uint8_t v_tag_79_; 
v___x_76_ = lean_st_ref_get(v___y_74_);
v_mctx_77_ = lean_ctor_get(v___x_76_, 0);
lean_inc_ref(v_mctx_77_);
lean_dec(v___x_76_);
v___x_78_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_77_, v_mvarId_73_);
lean_dec_ref(v_mctx_77_);
v_tag_79_ = 0;
struct lean_results_1 _res = {v___x_78_, v_tag_79_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg___boxed(lean_object* v_mvarId_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg(v_mvarId_80_, v___y_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec(v_mvarId_80_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2(lean_object* v_mvarId_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg(v_mvarId_84_, v___y_88_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___boxed(lean_object* v_mvarId_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_){
_start:
{
lean_object* v_res_102_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2(v_mvarId_94_, v___y_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___y_100_);
lean_dec_ref(v___y_99_);
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
lean_dec(v_mvarId_94_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0_spec__3(lean_object* v_f_103_, lean_object* v_a_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_){
_start:
{
lean_object* v___y_113_; lean_object* v___x_117_; uint8_t v_debug_118_; 
v___x_117_ = lean_st_ref_get(v___y_106_);
v_debug_118_ = lean_ctor_get_uint8(v___x_117_, sizeof(void*)*13);
lean_dec(v___x_117_);
if (v_debug_118_ == 0)
{
v___y_113_ = v___y_106_;
goto v___jp_112_;
}
else
{
lean_object* v___y_119_; uint8_t v___y_120_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_103_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v___y_119_ = _res.v0;
v___y_120_ = _res.v1;
}
if (v___y_120_ == 0)
{
lean_object* v___y_121_; uint8_t v___y_122_; 
lean_dec(v___y_119_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_104_, v___y_105_, v___y_106_, v___y_107_, v___y_108_, v___y_109_, v___y_110_);
v___y_121_ = _res.v0;
v___y_122_ = _res.v1;
}
if (v___y_122_ == 0)
{
lean_dec(v___y_121_);
v___y_113_ = v___y_106_;
goto v___jp_112_;
}
else
{
uint8_t v_tag_123_; 
lean_dec_ref(v_a_104_);
lean_dec_ref(v_f_103_);
v_tag_123_ = 1;
struct lean_results_1 _res = {v___y_121_, v_tag_123_};
return _res;
}
}
else
{
uint8_t v_tag_124_; 
lean_dec_ref(v_a_104_);
lean_dec_ref(v_f_103_);
v_tag_124_ = 1;
struct lean_results_1 _res = {v___y_119_, v_tag_124_};
return _res;
}
}
v___jp_112_:
{
lean_object* v___x_114_; 
v___x_114_ = l_Lean_Expr_app___override(v_f_103_, v_a_104_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_114_, v___y_113_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0_spec__3___boxed(lean_object* v_f_125_, lean_object* v_a_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_, lean_object* v___y_133_){
_start:
{
lean_object* v_res_134_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0_spec__3(v_f_125_, v_a_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v_res_134_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_134_, 0, _res.v0);
}
lean_dec(v___y_132_);
lean_dec_ref(v___y_131_);
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
return v_res_134_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0(lean_object* v_revArgs_135_, lean_object* v_start_136_, lean_object* v_b_137_, lean_object* v_i_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
uint8_t v___x_146_; 
v___x_146_ = lean_nat_dec_le(v_i_138_, v_start_136_);
if (v___x_146_ == 0)
{
lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v_i_149_; lean_object* v___x_150_; lean_object* v___y_151_; uint8_t v___y_152_; 
v___x_147_ = l_Lean_instInhabitedExpr;
v___x_148_ = lean_unsigned_to_nat(1u);
v_i_149_ = lean_nat_sub(v_i_138_, v___x_148_);
lean_dec(v_i_138_);
v___x_150_ = lean_array_get_borrowed(v___x_147_, v_revArgs_135_, v_i_149_);
lean_inc(v___x_150_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0_spec__3(v_b_137_, v___x_150_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_, v___y_144_);
v___y_151_ = _res.v0;
v___y_152_ = _res.v1;
}
if (v___y_152_ == 0)
{
v_b_137_ = v___y_151_;
v_i_138_ = v_i_149_;
goto _start;
}
else
{
lean_dec(v_i_149_);
struct lean_results_1 _res = {v___y_151_, v___y_152_};
return _res;
}
}
else
{
uint8_t v_tag_155_; 
lean_dec(v_i_138_);
v_tag_155_ = 0;
struct lean_results_1 _res = {v_b_137_, v_tag_155_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0___boxed(lean_object* v_revArgs_156_, lean_object* v_start_157_, lean_object* v_b_158_, lean_object* v_i_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_, lean_object* v___y_166_){
_start:
{
lean_object* v_res_167_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0(v_revArgs_156_, v_start_157_, v_b_158_, v_i_159_, v___y_160_, v___y_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v_res_167_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_167_, 0, _res.v0);
}
lean_dec(v___y_165_);
lean_dec_ref(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v___y_161_);
lean_dec_ref(v___y_160_);
lean_dec(v_start_157_);
lean_dec_ref(v_revArgs_156_);
return v_res_167_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0(lean_object* v_f_168_, lean_object* v_revArgs_169_, lean_object* v___y_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
lean_object* v___x_177_; lean_object* v___x_178_; 
v___x_177_ = lean_unsigned_to_nat(0u);
v___x_178_ = lean_array_get_size(v_revArgs_169_);
return l___private_Lean_Meta_Sym_AlphaShareBuilder_0__Lean_Meta_Sym_Internal_mkAppRevRangeS_go___at___00Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0_spec__0(v_revArgs_169_, v___x_177_, v_f_168_, v___x_178_, v___y_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_, v___y_175_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0___boxed(lean_object* v_f_181_, lean_object* v_revArgs_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_, lean_object* v___y_186_, lean_object* v___y_187_, lean_object* v___y_188_, lean_object* v___y_189_){
_start:
{
lean_object* v_res_190_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0(v_f_181_, v_revArgs_182_, v___y_183_, v___y_184_, v___y_185_, v___y_186_, v___y_187_, v___y_188_);
v_res_190_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_190_, 0, _res.v0);
}
lean_dec(v___y_188_);
lean_dec_ref(v___y_187_);
lean_dec(v___y_186_);
lean_dec_ref(v___y_185_);
lean_dec(v___y_184_);
lean_dec_ref(v___y_183_);
lean_dec_ref(v_revArgs_182_);
return v_res_190_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go(lean_object* v_lastReduction_193_, lean_object* v_f_194_, lean_object* v_rargs_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_){
_start:
{
lean_object* v___y_204_; 
switch(lean_ptr_tag(v_f_194_))
{
case 10:
{
lean_object* v_expr_233_; 
v_expr_233_ = lean_ctor_get(v_f_194_, 1);
lean_inc_ref(v_expr_233_);
lean_dec_ref_known(v_f_194_, 2);
v_f_194_ = v_expr_233_;
goto _start;
}
case 5:
{
lean_object* v_fn_236_; lean_object* v_arg_237_; lean_object* v___x_238_; 
v_fn_236_ = lean_ctor_get(v_f_194_, 0);
lean_inc_ref(v_fn_236_);
v_arg_237_ = lean_ctor_get(v_f_194_, 1);
lean_inc_ref(v_arg_237_);
lean_dec_ref_known(v_f_194_, 2);
v___x_238_ = lean_array_push(v_rargs_195_, v_arg_237_);
v_f_194_ = v_fn_236_;
v_rargs_195_ = v___x_238_;
goto _start;
}
case 6:
{
lean_object* v___x_241_; lean_object* v___x_242_; uint8_t v___x_243_; 
v___x_241_ = lean_array_get_size(v_rargs_195_);
v___x_242_ = lean_unsigned_to_nat(0u);
v___x_243_ = lean_nat_dec_eq(v___x_241_, v___x_242_);
if (v___x_243_ == 0)
{
lean_object* v___y_244_; uint8_t v___y_245_; 
lean_dec(v_lastReduction_193_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaRevS(v_f_194_, v_rargs_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_244_ = _res.v0;
v___y_245_ = _res.v1;
}
if (v___y_245_ == 0)
{
lean_object* v___x_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
lean_inc(v___y_244_);
v___x_246_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_246_, 0, v___y_244_);
v___x_247_ = l_Lean_Expr_getAppFn(v___y_244_);
v___x_248_ = l_Lean_Expr_isApp(v___y_244_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; 
lean_dec(v___y_244_);
v___x_249_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0));
v_lastReduction_193_ = v___x_246_;
v_f_194_ = v___x_247_;
v_rargs_195_ = v___x_249_;
goto _start;
}
else
{
lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_252_ = l_Lean_Expr_getAppNumArgs(v___y_244_);
v___x_253_ = lean_mk_empty_array_with_capacity(v___x_252_);
lean_dec(v___x_252_);
v___x_254_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_244_, v___x_253_);
lean_dec(v___y_244_);
v_lastReduction_193_ = v___x_246_;
v_f_194_ = v___x_247_;
v_rargs_195_ = v___x_254_;
goto _start;
}
}
else
{
uint8_t v_tag_257_; 
v_tag_257_ = 1;
struct lean_results_1 _res = {v___y_244_, v_tag_257_};
return _res;
}
}
else
{
uint8_t v_tag_258_; 
lean_dec_ref_known(v_f_194_, 3);
lean_dec_ref(v_rargs_195_);
v_tag_258_ = 0;
struct lean_results_1 _res = {v_lastReduction_193_, v_tag_258_};
return _res;
}
}
case 4:
{
lean_object* v_declName_259_; lean_object* v___y_260_; uint8_t v___y_261_; 
v_declName_259_ = lean_ctor_get(v_f_194_, 0);
lean_inc(v_declName_259_);
{
struct lean_results_1 _res = l_Lean_isProjectionFn___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__1___redArg(v_declName_259_, v_a_201_);
v___y_260_ = _res.v0;
v___y_261_ = _res.v1;
}
if (v___y_261_ == 0)
{
uint8_t v___x_262_; 
v___x_262_ = lean_unbox(v___y_260_);
lean_dec(v___y_260_);
if (v___x_262_ == 0)
{
lean_object* v___x_263_; lean_object* v___y_264_; uint8_t v___y_265_; 
v___x_263_ = l_Lean_mkAppRev(v_f_194_, v_rargs_195_);
lean_dec_ref(v_rargs_195_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reduceMatcherApp_x3f(v___x_263_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
lean_dec_ref(v___x_263_);
if (v___y_265_ == 0)
{
if (lean_obj_tag(v___y_264_) == 1)
{
lean_object* v_val_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
lean_dec(v_lastReduction_193_);
v_val_266_ = lean_ctor_get(v___y_264_, 0);
v___x_267_ = l_Lean_Expr_getAppFn(v_val_266_);
v___x_268_ = l_Lean_Expr_isApp(v_val_266_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
v___x_269_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0));
v_lastReduction_193_ = v___y_264_;
v_f_194_ = v___x_267_;
v_rargs_195_ = v___x_269_;
goto _start;
}
else
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; 
v___x_272_ = l_Lean_Expr_getAppNumArgs(v_val_266_);
v___x_273_ = lean_mk_empty_array_with_capacity(v___x_272_);
lean_dec(v___x_272_);
v___x_274_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_val_266_, v___x_273_);
v_lastReduction_193_ = v___y_264_;
v_f_194_ = v___x_267_;
v_rargs_195_ = v___x_274_;
goto _start;
}
}
else
{
uint8_t v_tag_277_; 
lean_dec(v___y_264_);
v_tag_277_ = 0;
struct lean_results_1 _res = {v_lastReduction_193_, v_tag_277_};
return _res;
}
}
else
{
lean_dec(v_lastReduction_193_);
struct lean_results_1 _res = {v___y_264_, v___y_265_};
return _res;
}
}
else
{
lean_object* v___x_278_; uint8_t v___x_279_; lean_object* v___y_280_; uint8_t v___y_281_; 
v___x_278_ = l_Lean_mkAppRev(v_f_194_, v_rargs_195_);
lean_dec_ref(v_rargs_195_);
v___x_279_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_unfoldDefinition_x3f(v___x_278_, v___x_279_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_280_ = _res.v0;
v___y_281_ = _res.v1;
}
if (v___y_281_ == 0)
{
if (lean_obj_tag(v___y_280_) == 1)
{
lean_object* v_val_282_; lean_object* v___y_283_; uint8_t v___y_284_; 
v_val_282_ = lean_ctor_get(v___y_280_, 0);
lean_inc(v_val_282_);
lean_dec_ref_known(v___y_280_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_282_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_283_ = _res.v0;
v___y_284_ = _res.v1;
}
if (v___y_284_ == 0)
{
lean_object* v___x_285_; uint8_t v___x_286_; 
v___x_285_ = l_Lean_Expr_getAppFn(v___y_283_);
v___x_286_ = l_Lean_Expr_isApp(v___y_283_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; 
lean_dec(v___y_283_);
v___x_287_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0));
v_f_194_ = v___x_285_;
v_rargs_195_ = v___x_287_;
goto _start;
}
else
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; 
v___x_290_ = l_Lean_Expr_getAppNumArgs(v___y_283_);
v___x_291_ = lean_mk_empty_array_with_capacity(v___x_290_);
lean_dec(v___x_290_);
v___x_292_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_283_, v___x_291_);
lean_dec(v___y_283_);
v_f_194_ = v___x_285_;
v_rargs_195_ = v___x_292_;
goto _start;
}
}
else
{
uint8_t v_tag_295_; 
lean_dec(v_lastReduction_193_);
v_tag_295_ = 1;
struct lean_results_1 _res = {v___y_283_, v_tag_295_};
return _res;
}
}
else
{
uint8_t v_tag_296_; 
lean_dec(v___y_280_);
v_tag_296_ = 0;
struct lean_results_1 _res = {v_lastReduction_193_, v_tag_296_};
return _res;
}
}
else
{
lean_dec(v_lastReduction_193_);
struct lean_results_1 _res = {v___y_280_, v___y_281_};
return _res;
}
}
}
else
{
uint8_t v_tag_297_; 
lean_dec_ref_known(v_f_194_, 2);
lean_dec_ref(v_rargs_195_);
lean_dec(v_lastReduction_193_);
v_tag_297_ = 1;
struct lean_results_1 _res = {v___y_260_, v_tag_297_};
return _res;
}
}
case 11:
{
lean_object* v___x_298_; uint8_t v_transparency_299_; uint8_t v___x_300_; uint8_t v___x_301_; 
v___x_298_ = l_Lean_Meta_Context_config(v_a_198_);
v_transparency_299_ = lean_ctor_get_uint8(v___x_298_, 9);
lean_dec_ref(v___x_298_);
v___x_300_ = 3;
v___x_301_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_299_, v___x_300_);
if (v___x_301_ == 0)
{
lean_object* v_keyedConfig_302_; uint8_t v_trackZetaDelta_303_; lean_object* v_zetaDeltaSet_304_; lean_object* v_lctx_305_; lean_object* v_localInstances_306_; lean_object* v_defEqCtx_x3f_307_; lean_object* v_synthPendingDepth_308_; lean_object* v_customCanUnfoldPredicate_x3f_309_; uint8_t v_univApprox_310_; uint8_t v_inTypeClassResolution_311_; uint8_t v_cacheInferType_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v_keyedConfig_302_ = lean_ctor_get(v_a_198_, 0);
v_trackZetaDelta_303_ = lean_ctor_get_uint8(v_a_198_, sizeof(void*)*7);
v_zetaDeltaSet_304_ = lean_ctor_get(v_a_198_, 1);
v_lctx_305_ = lean_ctor_get(v_a_198_, 2);
v_localInstances_306_ = lean_ctor_get(v_a_198_, 3);
v_defEqCtx_x3f_307_ = lean_ctor_get(v_a_198_, 4);
v_synthPendingDepth_308_ = lean_ctor_get(v_a_198_, 5);
v_customCanUnfoldPredicate_x3f_309_ = lean_ctor_get(v_a_198_, 6);
v_univApprox_310_ = lean_ctor_get_uint8(v_a_198_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_311_ = lean_ctor_get_uint8(v_a_198_, sizeof(void*)*7 + 2);
v_cacheInferType_312_ = lean_ctor_get_uint8(v_a_198_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_302_);
v___x_313_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_300_, v_keyedConfig_302_);
lean_inc(v_customCanUnfoldPredicate_x3f_309_);
lean_inc(v_synthPendingDepth_308_);
lean_inc(v_defEqCtx_x3f_307_);
lean_inc_ref(v_localInstances_306_);
lean_inc_ref(v_lctx_305_);
lean_inc(v_zetaDeltaSet_304_);
v___x_314_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_314_, 0, v___x_313_);
lean_ctor_set(v___x_314_, 1, v_zetaDeltaSet_304_);
lean_ctor_set(v___x_314_, 2, v_lctx_305_);
lean_ctor_set(v___x_314_, 3, v_localInstances_306_);
lean_ctor_set(v___x_314_, 4, v_defEqCtx_x3f_307_);
lean_ctor_set(v___x_314_, 5, v_synthPendingDepth_308_);
lean_ctor_set(v___x_314_, 6, v_customCanUnfoldPredicate_x3f_309_);
lean_ctor_set_uint8(v___x_314_, sizeof(void*)*7, v_trackZetaDelta_303_);
lean_ctor_set_uint8(v___x_314_, sizeof(void*)*7 + 1, v_univApprox_310_);
lean_ctor_set_uint8(v___x_314_, sizeof(void*)*7 + 2, v_inTypeClassResolution_311_);
lean_ctor_set_uint8(v___x_314_, sizeof(void*)*7 + 3, v_cacheInferType_312_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f(v_f_194_, v___x_314_, v_a_199_, v_a_200_, v_a_201_);
v___x_315_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_315_, 0, _res.v0);
}
lean_dec_ref_known(v___x_314_, 7);
v___y_204_ = v___x_315_;
goto v___jp_203_;
}
else
{
lean_object* v___x_316_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceProjAndUnfold_x3f(v_f_194_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___x_316_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_316_, 0, _res.v0);
}
v___y_204_ = v___x_316_;
goto v___jp_203_;
}
}
case 2:
{
lean_object* v_mvarId_317_; lean_object* v___y_318_; uint8_t v___y_319_; 
v_mvarId_317_ = lean_ctor_get(v_f_194_, 0);
lean_inc(v_mvarId_317_);
lean_dec_ref_known(v_f_194_, 1);
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__2___redArg(v_mvarId_317_, v_a_199_);
v___y_318_ = _res.v0;
v___y_319_ = _res.v1;
}
lean_dec(v_mvarId_317_);
if (v___y_319_ == 0)
{
if (lean_obj_tag(v___y_318_) == 1)
{
lean_object* v_val_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_343_; 
lean_dec(v_lastReduction_193_);
v_val_320_ = lean_ctor_get(v___y_318_, 0);
v_isSharedCheck_343_ = !lean_is_exclusive(v___y_318_);
if (v_isSharedCheck_343_ == 0)
{
v___x_322_ = v___y_318_;
v_isShared_323_ = v_isSharedCheck_343_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_val_320_);
lean_dec(v___y_318_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_343_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___y_324_; uint8_t v___y_325_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_val_320_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_324_ = _res.v0;
v___y_325_ = _res.v1;
}
if (v___y_325_ == 0)
{
lean_object* v___y_326_; uint8_t v___y_327_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_betaRevS(v___y_324_, v_rargs_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
if (v___y_327_ == 0)
{
lean_object* v___x_329_; 
lean_inc(v___y_326_);
if (v_isShared_323_ == 0)
{
lean_ctor_set(v___x_322_, 0, v___y_326_);
v___x_329_ = v___x_322_;
goto v_reusejp_328_;
}
else
{
lean_object* v_reuseFailAlloc_340_; 
v_reuseFailAlloc_340_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_340_, 0, v___y_326_);
v___x_329_ = v_reuseFailAlloc_340_;
goto v_reusejp_328_;
}
v_reusejp_328_:
{
lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_330_ = l_Lean_Expr_getAppFn(v___y_326_);
v___x_331_ = l_Lean_Expr_isApp(v___y_326_);
if (v___x_331_ == 0)
{
lean_object* v___x_332_; 
lean_dec(v___y_326_);
v___x_332_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0));
v_lastReduction_193_ = v___x_329_;
v_f_194_ = v___x_330_;
v_rargs_195_ = v___x_332_;
goto _start;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v___x_337_; 
v___x_335_ = l_Lean_Expr_getAppNumArgs(v___y_326_);
v___x_336_ = lean_mk_empty_array_with_capacity(v___x_335_);
lean_dec(v___x_335_);
v___x_337_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_326_, v___x_336_);
lean_dec(v___y_326_);
v_lastReduction_193_ = v___x_329_;
v_f_194_ = v___x_330_;
v_rargs_195_ = v___x_337_;
goto _start;
}
}
}
else
{
uint8_t v_tag_341_; 
lean_del_object(v___x_322_);
v_tag_341_ = 1;
struct lean_results_1 _res = {v___y_326_, v_tag_341_};
return _res;
}
}
else
{
uint8_t v_tag_342_; 
lean_del_object(v___x_322_);
lean_dec_ref(v_rargs_195_);
v_tag_342_ = 1;
struct lean_results_1 _res = {v___y_324_, v_tag_342_};
return _res;
}
}
}
else
{
uint8_t v_tag_344_; 
lean_dec(v___y_318_);
lean_dec_ref(v_rargs_195_);
v_tag_344_ = 0;
struct lean_results_1 _res = {v_lastReduction_193_, v_tag_344_};
return _res;
}
}
else
{
lean_dec_ref(v_rargs_195_);
lean_dec(v_lastReduction_193_);
struct lean_results_1 _res = {v___y_318_, v___y_319_};
return _res;
}
}
default: 
{
uint8_t v_tag_345_; 
lean_dec_ref(v_rargs_195_);
lean_dec_ref(v_f_194_);
v_tag_345_ = 0;
struct lean_results_1 _res = {v_lastReduction_193_, v_tag_345_};
return _res;
}
}
v___jp_203_:
{
if (lean_ptr_tag(v___y_204_) == 0)
{
lean_object* v_a_205_; 
v_a_205_ = lean_ctor_get(v___y_204_, 0);
lean_inc(v_a_205_);
lean_dec_ref_known(v___y_204_, 1);
if (!lean_is_scalar(v_a_205_))
{
lean_object* v_val_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_230_; 
lean_dec(v_lastReduction_193_);
v_val_207_ = lean_ctor_get(v_a_205_, 0);
v_isSharedCheck_230_ = !lean_is_exclusive(v_a_205_);
if (v_isSharedCheck_230_ == 0)
{
v___x_209_ = v_a_205_;
v_isShared_210_ = v_isSharedCheck_230_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_val_207_);
lean_dec(v_a_205_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_230_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___y_211_; uint8_t v___y_212_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommonInc(v_val_207_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_211_ = _res.v0;
v___y_212_ = _res.v1;
}
if (v___y_212_ == 0)
{
lean_object* v___y_213_; uint8_t v___y_214_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppRevS___at___00__private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go_spec__0(v___y_211_, v_rargs_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_, v_a_200_, v_a_201_);
v___y_213_ = _res.v0;
v___y_214_ = _res.v1;
}
lean_dec_ref(v_rargs_195_);
if (v___y_214_ == 0)
{
lean_object* v___x_216_; 
lean_inc(v___y_213_);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 0, v___y_213_);
v___x_216_ = v___x_209_;
goto v_reusejp_215_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v___y_213_);
v___x_216_ = v_reuseFailAlloc_227_;
goto v_reusejp_215_;
}
v_reusejp_215_:
{
lean_object* v___x_217_; uint8_t v___x_218_; 
v___x_217_ = l_Lean_Expr_getAppFn(v___y_213_);
v___x_218_ = l_Lean_Expr_isApp(v___y_213_);
if (v___x_218_ == 0)
{
lean_object* v___x_219_; 
lean_dec(v___y_213_);
v___x_219_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0));
v_lastReduction_193_ = v___x_216_;
v_f_194_ = v___x_217_;
v_rargs_195_ = v___x_219_;
goto _start;
}
else
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; 
v___x_222_ = l_Lean_Expr_getAppNumArgs(v___y_213_);
v___x_223_ = lean_mk_empty_array_with_capacity(v___x_222_);
lean_dec(v___x_222_);
v___x_224_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v___y_213_, v___x_223_);
lean_dec(v___y_213_);
v_lastReduction_193_ = v___x_216_;
v_f_194_ = v___x_217_;
v_rargs_195_ = v___x_224_;
goto _start;
}
}
}
else
{
uint8_t v_tag_228_; 
lean_del_object(v___x_209_);
v_tag_228_ = 1;
struct lean_results_1 _res = {v___y_213_, v_tag_228_};
return _res;
}
}
else
{
uint8_t v_tag_229_; 
lean_del_object(v___x_209_);
lean_dec_ref(v_rargs_195_);
v_tag_229_ = 1;
struct lean_results_1 _res = {v___y_211_, v_tag_229_};
return _res;
}
}
}
else
{
uint8_t v_tag_206_; 
lean_dec_ref(v_rargs_195_);
v_tag_206_ = 0;
struct lean_results_1 _res = {v_lastReduction_193_, v_tag_206_};
return _res;
}
}
else
{
lean_object* v_a_231_; uint8_t v_tag_232_; 
lean_dec_ref(v_rargs_195_);
lean_dec(v_lastReduction_193_);
v_a_231_ = lean_ctor_get(v___y_204_, 0);
lean_inc(v_a_231_);
lean_dec_ref_known(v___y_204_, 1);
v_tag_232_ = 1;
struct lean_results_1 _res = {v_a_231_, v_tag_232_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___boxed(lean_object* v_lastReduction_346_, lean_object* v_f_347_, lean_object* v_rargs_348_, lean_object* v_a_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go(v_lastReduction_346_, v_f_347_, v_rargs_348_, v_a_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec(v_a_354_);
lean_dec_ref(v_a_353_);
lean_dec(v_a_352_);
lean_dec_ref(v_a_351_);
lean_dec(v_a_350_);
lean_dec_ref(v_a_349_);
return v_res_356_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceHead_x3f(lean_object* v_e_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_, lean_object* v_a_361_, lean_object* v_a_362_, lean_object* v_a_363_){
_start:
{
lean_object* v___y_366_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___y_372_; uint8_t v___x_392_; 
v___x_369_ = lean_box(0);
v___x_370_ = l_Lean_Expr_getAppFn(v_e_357_);
v___x_392_ = l_Lean_Expr_isApp(v_e_357_);
if (v___x_392_ == 0)
{
lean_object* v___x_393_; 
v___x_393_ = ((lean_object*)(l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go___closed__0));
v___y_372_ = v___x_393_;
goto v___jp_371_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; 
v___x_394_ = l_Lean_Expr_getAppNumArgs(v_e_357_);
v___x_395_ = lean_mk_empty_array_with_capacity(v___x_394_);
lean_dec(v___x_394_);
v___x_396_ = l___private_Lean_Expr_0__Lean_Expr_getAppRevArgsAux(v_e_357_, v___x_395_);
v___y_372_ = v___x_396_;
goto v___jp_371_;
}
v___jp_365_:
{
if (lean_ptr_tag(v___y_366_) == 0)
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_366_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_366_);
lean_dec_ref(v___y_366_);
return _res;
}
else
{
lean_object* v_a_367_; uint8_t v_tag_368_; 
v_a_367_ = lean_ctor_get(v___y_366_, 0);
lean_inc(v_a_367_);
lean_dec_ref_known(v___y_366_, 1);
v_tag_368_ = 1;
struct lean_results_1 _res = {v_a_367_, v_tag_368_};
return _res;
}
}
v___jp_371_:
{
lean_object* v___x_373_; uint8_t v_transparency_374_; uint8_t v___x_375_; uint8_t v___x_376_; 
v___x_373_ = l_Lean_Meta_Context_config(v_a_360_);
v_transparency_374_ = lean_ctor_get_uint8(v___x_373_, 9);
lean_dec_ref(v___x_373_);
v___x_375_ = 2;
v___x_376_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_374_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v_keyedConfig_377_; uint8_t v_trackZetaDelta_378_; lean_object* v_zetaDeltaSet_379_; lean_object* v_lctx_380_; lean_object* v_localInstances_381_; lean_object* v_defEqCtx_x3f_382_; lean_object* v_synthPendingDepth_383_; lean_object* v_customCanUnfoldPredicate_x3f_384_; uint8_t v_univApprox_385_; uint8_t v_inTypeClassResolution_386_; uint8_t v_cacheInferType_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v_keyedConfig_377_ = lean_ctor_get(v_a_360_, 0);
v_trackZetaDelta_378_ = lean_ctor_get_uint8(v_a_360_, sizeof(void*)*7);
v_zetaDeltaSet_379_ = lean_ctor_get(v_a_360_, 1);
v_lctx_380_ = lean_ctor_get(v_a_360_, 2);
v_localInstances_381_ = lean_ctor_get(v_a_360_, 3);
v_defEqCtx_x3f_382_ = lean_ctor_get(v_a_360_, 4);
v_synthPendingDepth_383_ = lean_ctor_get(v_a_360_, 5);
v_customCanUnfoldPredicate_x3f_384_ = lean_ctor_get(v_a_360_, 6);
v_univApprox_385_ = lean_ctor_get_uint8(v_a_360_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_386_ = lean_ctor_get_uint8(v_a_360_, sizeof(void*)*7 + 2);
v_cacheInferType_387_ = lean_ctor_get_uint8(v_a_360_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_377_);
v___x_388_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_375_, v_keyedConfig_377_);
lean_inc(v_customCanUnfoldPredicate_x3f_384_);
lean_inc(v_synthPendingDepth_383_);
lean_inc(v_defEqCtx_x3f_382_);
lean_inc_ref(v_localInstances_381_);
lean_inc_ref(v_lctx_380_);
lean_inc(v_zetaDeltaSet_379_);
v___x_389_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_389_, 0, v___x_388_);
lean_ctor_set(v___x_389_, 1, v_zetaDeltaSet_379_);
lean_ctor_set(v___x_389_, 2, v_lctx_380_);
lean_ctor_set(v___x_389_, 3, v_localInstances_381_);
lean_ctor_set(v___x_389_, 4, v_defEqCtx_x3f_382_);
lean_ctor_set(v___x_389_, 5, v_synthPendingDepth_383_);
lean_ctor_set(v___x_389_, 6, v_customCanUnfoldPredicate_x3f_384_);
lean_ctor_set_uint8(v___x_389_, sizeof(void*)*7, v_trackZetaDelta_378_);
lean_ctor_set_uint8(v___x_389_, sizeof(void*)*7 + 1, v_univApprox_385_);
lean_ctor_set_uint8(v___x_389_, sizeof(void*)*7 + 2, v_inTypeClassResolution_386_);
lean_ctor_set_uint8(v___x_389_, sizeof(void*)*7 + 3, v_cacheInferType_387_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go(v___x_369_, v___x_370_, v___y_372_, v_a_358_, v_a_359_, v___x_389_, v_a_361_, v_a_362_, v_a_363_);
v___x_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_390_, 0, _res.v0);
}
lean_dec_ref_known(v___x_389_, 7);
v___y_366_ = v___x_390_;
goto v___jp_365_;
}
else
{
lean_object* v___x_391_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_VCGen_Reduce_0__Lean_Elab_Tactic_VCGen_reduceHead_x3f_go(v___x_369_, v___x_370_, v___y_372_, v_a_358_, v_a_359_, v_a_360_, v_a_361_, v_a_362_, v_a_363_);
v___x_391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_391_, 0, _res.v0);
}
v___y_366_ = v___x_391_;
goto v___jp_365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceHead_x3f___boxed(lean_object* v_e_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceHead_x3f(v_e_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_);
v_res_405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_405_, 0, _res.v0);
}
lean_dec(v_a_403_);
lean_dec_ref(v_a_402_);
lean_dec(v_a_401_);
lean_dec_ref(v_a_400_);
lean_dec(v_a_399_);
lean_dec_ref(v_a_398_);
lean_dec_ref(v_e_397_);
return v_res_405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Tactic_VCGen_reduceHead(lean_object* v_e_406_, lean_object* v_a_407_, lean_object* v_a_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
lean_object* v___y_414_; uint8_t v___y_415_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceHead_x3f(v_e_406_, v_a_407_, v_a_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_);
v___y_414_ = _res.v0;
v___y_415_ = _res.v1;
}
if (v___y_415_ == 0)
{
if (!lean_is_scalar(v___y_414_))
{
lean_object* v_val_417_; uint8_t v_tag_418_; 
lean_dec_ref(v_e_406_);
v_val_417_ = lean_ctor_get(v___y_414_, 0);
lean_inc(v_val_417_);
lean_dec_ref_known(v___y_414_, 1);
v_tag_418_ = 0;
struct lean_results_1 _res = {v_val_417_, v_tag_418_};
return _res;
}
else
{
uint8_t v_tag_416_; 
v_tag_416_ = 0;
struct lean_results_1 _res = {v_e_406_, v_tag_416_};
return _res;
}
}
else
{
uint8_t v_tag_419_; 
lean_dec_ref(v_e_406_);
v_tag_419_ = 1;
struct lean_results_1 _res = {v___y_414_, v_tag_419_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Tactic_VCGen_reduceHead___boxed(lean_object* v_e_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_, lean_object* v_a_425_, lean_object* v_a_426_, lean_object* v_a_427_){
_start:
{
lean_object* v_res_428_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_VCGen_reduceHead(v_e_420_, v_a_421_, v_a_422_, v_a_423_, v_a_424_, v_a_425_, v_a_426_);
v_res_428_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_428_, 0, _res.v0);
}
lean_dec(v_a_426_);
lean_dec_ref(v_a_425_);
lean_dec(v_a_424_);
lean_dec_ref(v_a_423_);
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
return v_res_428_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_VCGen_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_VCGen_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_SymM(uint8_t builtin);
lean_object* initialize_Lean_Meta_WHNF(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateS(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_Reduce(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_VCGen_Reduce(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_SymM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_WHNF(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_VCGen_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_VCGen_Reduce(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_VCGen_Reduce(builtin);
}
#ifdef __cplusplus
}
#endif
