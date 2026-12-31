// Lean compiler output
// Module: Lean.Meta.Sym.DSimp.App
// Imports: public import Lean.Meta.Sym.DSimp.DSimpM import Lean.Meta.Sym.DSimp.Result import Lean.Meta.Sym.AlphaShareBuilder import Lean.Meta.Sym.ProofInstInfo import Lean.Meta.Sym.InstantiateMVarsS import Init.Omega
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
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_share1___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_Internal_Sym_assertShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_sym_dsimp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_DSimp_instInhabitedDSimpM___redArg();
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getProofInstInfoOfExpr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___closed__0;
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "Lean.Meta.Sym.DSimp.App"};
static const lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 71, .m_capacity = 71, .m_length = 70, .m_data = "_private.Lean.Meta.Sym.DSimp.App.0.Lean.Meta.Sym.DSimp.dsimpAppArgs.go"};
static const lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__3;
static const lean_ctor_object l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpAppArgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpAppArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(lean_object* v_f_1_, lean_object* v_a_2_, lean_object* v___y_3_, lean_object* v___y_4_, lean_object* v___y_5_, lean_object* v___y_6_, lean_object* v___y_7_, lean_object* v___y_8_){
_start:
{
lean_object* v___y_11_; lean_object* v___x_15_; uint8_t v_debug_16_; 
v___x_15_ = lean_st_ref_get(v___y_4_);
v_debug_16_ = lean_ctor_get_uint8(v___x_15_, sizeof(void*)*13);
lean_dec(v___x_15_);
if (v_debug_16_ == 0)
{
v___y_11_ = v___y_4_;
goto v___jp_10_;
}
else
{
lean_object* v___y_17_; uint8_t v___y_18_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_f_1_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_);
v___y_17_ = _res.v0;
v___y_18_ = _res.v1;
}
if (v___y_18_ == 0)
{
lean_object* v___y_19_; uint8_t v___y_20_; 
lean_dec(v___y_17_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_Sym_assertShared(v_a_2_, v___y_3_, v___y_4_, v___y_5_, v___y_6_, v___y_7_, v___y_8_);
v___y_19_ = _res.v0;
v___y_20_ = _res.v1;
}
if (v___y_20_ == 0)
{
lean_dec(v___y_19_);
v___y_11_ = v___y_4_;
goto v___jp_10_;
}
else
{
uint8_t v_tag_21_; 
lean_dec_ref(v_a_2_);
lean_dec_ref(v_f_1_);
v_tag_21_ = 1;
struct lean_results_1 _res = {v___y_19_, v_tag_21_};
return _res;
}
}
else
{
uint8_t v_tag_22_; 
lean_dec_ref(v_a_2_);
lean_dec_ref(v_f_1_);
v_tag_22_ = 1;
struct lean_results_1 _res = {v___y_17_, v_tag_22_};
return _res;
}
}
v___jp_10_:
{
lean_object* v___x_12_; 
v___x_12_ = l_Lean_Expr_app___override(v_f_1_, v_a_2_);
return l_Lean_Meta_Sym_Internal_Sym_share1___redArg(v___x_12_, v___y_11_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg___boxed(lean_object* v_f_23_, lean_object* v_a_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_, lean_object* v___y_31_){
_start:
{
lean_object* v_res_32_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_f_23_, v_a_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_);
v_res_32_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_32_, 0, _res.v0);
}
lean_dec(v___y_30_);
lean_dec_ref(v___y_29_);
lean_dec(v___y_28_);
lean_dec_ref(v___y_27_);
lean_dec(v___y_26_);
lean_dec_ref(v___y_25_);
return v_res_32_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0(lean_object* v_f_33_, lean_object* v_a_34_, lean_object* v___y_35_, lean_object* v___y_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_){
_start:
{
return l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_f_33_, v_a_34_, v___y_38_, v___y_39_, v___y_40_, v___y_41_, v___y_42_, v___y_43_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___boxed(lean_object* v_f_47_, lean_object* v_a_48_, lean_object* v___y_49_, lean_object* v___y_50_, lean_object* v___y_51_, lean_object* v___y_52_, lean_object* v___y_53_, lean_object* v___y_54_, lean_object* v___y_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0(v_f_47_, v_a_48_, v___y_49_, v___y_50_, v___y_51_, v___y_52_, v___y_53_, v___y_54_, v___y_55_, v___y_56_, v___y_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec(v___y_57_);
lean_dec_ref(v___y_56_);
lean_dec(v___y_55_);
lean_dec_ref(v___y_54_);
lean_dec(v___y_53_);
lean_dec_ref(v___y_52_);
lean_dec(v___y_51_);
lean_dec_ref(v___y_50_);
lean_dec(v___y_49_);
return v_res_59_;
}
}
static lean_object* _init_l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___closed__0(void){
_start:
{
lean_object* v___x_60_; 
v___x_60_ = l_Lean_Meta_Sym_DSimp_instInhabitedDSimpM___redArg();
return v___x_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1(lean_object* v_msg_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_, lean_object* v___y_70_){
_start:
{
lean_object* v___x_72_; lean_object* v___x_13007__overap_73_; lean_object* v___x_74_; 
v___x_72_ = lean_obj_once(&l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___closed__0, &l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___closed__0_once, _init_l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___closed__0);
v___x_13007__overap_73_ = lean_panic_fn_borrowed(v___x_72_, v_msg_61_);
lean_inc(v___y_70_);
lean_inc_ref(v___y_69_);
lean_inc(v___y_68_);
lean_inc_ref(v___y_67_);
lean_inc(v___y_66_);
lean_inc_ref(v___y_65_);
lean_inc(v___y_64_);
lean_inc_ref(v___y_63_);
lean_inc(v___y_62_);
v___x_74_ = lean_apply_10(v___x_13007__overap_73_, v___y_62_, v___y_63_, v___y_64_, v___y_65_, v___y_66_, v___y_67_, v___y_68_, v___y_69_, v___y_70_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_74_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_74_);
lean_dec_ref(v___x_74_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1___boxed(lean_object* v_msg_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_){
_start:
{
lean_object* v_res_86_; 
{
struct lean_results_1 _res = l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1(v_msg_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_, v___y_82_, v___y_83_, v___y_84_);
v_res_86_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_86_, 0, _res.v0);
}
lean_dec(v___y_84_);
lean_dec_ref(v___y_83_);
lean_dec(v___y_82_);
lean_dec_ref(v___y_81_);
lean_dec(v___y_80_);
lean_dec_ref(v___y_79_);
lean_dec(v___y_78_);
lean_dec_ref(v___y_77_);
lean_dec(v___y_76_);
return v_res_86_;
}
}
static lean_object* _init_l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__3(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; 
v___x_90_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__2));
v___x_91_ = lean_unsigned_to_nat(24u);
v___x_92_ = lean_unsigned_to_nat(55u);
v___x_93_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__1));
v___x_94_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__0));
v___x_95_ = l_mkPanicMessageWithDecl(v___x_94_, v___x_93_, v___x_92_, v___x_91_, v___x_90_);
return v___x_95_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go(lean_object* v_argsInfo_x3f_98_, lean_object* v_i_99_, lean_object* v_e_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
lean_object* v___x_111_; uint8_t v___x_112_; lean_object* v_a_114_; lean_object* v___y_118_; lean_object* v_a_123_; lean_object* v___y_127_; lean_object* v_a_132_; lean_object* v___y_136_; 
v___x_111_ = lean_unsigned_to_nat(0u);
v___x_112_ = lean_nat_dec_eq(v_i_99_, v___x_111_);
if (v___x_112_ == 0)
{
if (lean_ptr_tag(v_e_100_) == 5)
{
lean_object* v_fn_140_; lean_object* v_arg_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___y_144_; uint8_t v___y_145_; 
v_fn_140_ = lean_ctor_get(v_e_100_, 0);
v_arg_141_ = lean_ctor_get(v_e_100_, 1);
v___x_142_ = lean_unsigned_to_nat(1u);
v___x_143_ = lean_nat_sub(v_i_99_, v___x_142_);
lean_inc_ref(v_fn_140_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go(v_argsInfo_x3f_98_, v___x_143_, v_fn_140_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
v___y_144_ = _res.v0;
v___y_145_ = _res.v1;
}
if (v___y_145_ == 0)
{
lean_object* v_ar_147_; lean_object* v___y_148_; lean_object* v___y_149_; lean_object* v___y_150_; lean_object* v___y_151_; lean_object* v___y_152_; lean_object* v___y_153_; lean_object* v___y_154_; lean_object* v___y_155_; lean_object* v___y_156_; 
if (!lean_is_scalar(v_argsInfo_x3f_98_))
{
lean_object* v_val_198_; lean_object* v___x_199_; uint8_t v___x_200_; 
v_val_198_ = lean_ctor_get(v_argsInfo_x3f_98_, 0);
v___x_199_ = lean_array_get_size(v_val_198_);
v___x_200_ = lean_nat_dec_lt(v___x_143_, v___x_199_);
if (v___x_200_ == 0)
{
lean_dec(v___x_143_);
goto v___jp_193_;
}
else
{
lean_object* v___x_201_; uint8_t v_isProof_202_; 
v___x_201_ = lean_array_fget_borrowed(v_val_198_, v___x_143_);
lean_dec(v___x_143_);
v_isProof_202_ = lean_ctor_get_uint8(v___x_201_, 0);
if (v_isProof_202_ == 0)
{
uint8_t v_isInstance_203_; 
v_isInstance_203_ = lean_ctor_get_uint8(v___x_201_, 1);
if (v_isInstance_203_ == 0)
{
goto v___jp_193_;
}
else
{
uint8_t v_instances_204_; 
v_instances_204_ = lean_ctor_get_uint8(v_a_102_, sizeof(void*)*1);
if (v_instances_204_ == 0)
{
goto v___jp_196_;
}
else
{
goto v___jp_193_;
}
}
}
else
{
goto v___jp_196_;
}
}
}
else
{
lean_dec(v___x_143_);
goto v___jp_193_;
}
v___jp_146_:
{
if (lean_obj_tag(v___y_144_) == 0)
{
lean_dec_ref_known(v___y_144_, 0);
if (lean_ptr_tag(v_ar_147_) == 0)
{
lean_object* v___x_158_; uint8_t v_isShared_159_; uint8_t v_isSharedCheck_164_; 
lean_dec_ref_known(v_e_100_, 2);
v_isSharedCheck_164_ = !lean_is_exclusive(v_ar_147_);
if (v_isSharedCheck_164_ == 0)
{
v___x_158_ = v_ar_147_;
v_isShared_159_ = v_isSharedCheck_164_;
goto v_resetjp_157_;
}
else
{
lean_dec(v_ar_147_);
v___x_158_ = lean_box(0);
v_isShared_159_ = v_isSharedCheck_164_;
goto v_resetjp_157_;
}
v_resetjp_157_:
{
lean_object* v___x_161_; 
if (v_isShared_159_ == 0)
{
v___x_161_ = v___x_158_;
goto v_reusejp_160_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(0, 0, 1);
v___x_161_ = v_reuseFailAlloc_163_;
goto v_reusejp_160_;
}
v_reusejp_160_:
{
uint8_t v_tag_162_; 
lean_ctor_set_uint8(v___x_161_, 0, v___x_112_);
v_tag_162_ = 0;
struct lean_results_1 _res = {v___x_161_, v_tag_162_};
return _res;
}
}
}
else
{
lean_object* v_e_x27_165_; size_t v___x_166_; size_t v___x_167_; uint8_t v___x_168_; 
v_e_x27_165_ = lean_ctor_get(v_ar_147_, 0);
lean_inc_ref(v_e_x27_165_);
lean_dec_ref_known(v_ar_147_, 1);
v___x_166_ = lean_ptr_addr(v_fn_140_);
v___x_167_ = lean_ptr_addr(v_fn_140_);
v___x_168_ = lean_usize_dec_eq(v___x_166_, v___x_167_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; 
lean_inc_ref(v_fn_140_);
lean_dec_ref_known(v_e_100_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_fn_140_, v_e_x27_165_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_169_, 0, _res.v0);
}
v___y_136_ = v___x_169_;
goto v___jp_135_;
}
else
{
size_t v___x_170_; size_t v___x_171_; uint8_t v___x_172_; 
v___x_170_ = lean_ptr_addr(v_arg_141_);
v___x_171_ = lean_ptr_addr(v_e_x27_165_);
v___x_172_ = lean_usize_dec_eq(v___x_170_, v___x_171_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; 
lean_inc_ref(v_fn_140_);
lean_dec_ref_known(v_e_100_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_fn_140_, v_e_x27_165_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_173_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_173_, 0, _res.v0);
}
v___y_136_ = v___x_173_;
goto v___jp_135_;
}
else
{
lean_dec_ref(v_e_x27_165_);
v_a_132_ = v_e_100_;
goto v___jp_131_;
}
}
}
}
else
{
if (lean_ptr_tag(v_ar_147_) == 0)
{
lean_object* v_e_x27_174_; size_t v___x_175_; size_t v___x_176_; uint8_t v___x_177_; 
lean_dec_ref_known(v_ar_147_, 0);
v_e_x27_174_ = lean_ctor_get(v___y_144_, 0);
lean_inc_ref(v_e_x27_174_);
lean_dec_ref_known(v___y_144_, 1);
v___x_175_ = lean_ptr_addr(v_fn_140_);
v___x_176_ = lean_ptr_addr(v_e_x27_174_);
v___x_177_ = lean_usize_dec_eq(v___x_175_, v___x_176_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; 
lean_inc_ref(v_arg_141_);
lean_dec_ref_known(v_e_100_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_e_x27_174_, v_arg_141_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_178_, 0, _res.v0);
}
v___y_127_ = v___x_178_;
goto v___jp_126_;
}
else
{
size_t v___x_179_; size_t v___x_180_; uint8_t v___x_181_; 
v___x_179_ = lean_ptr_addr(v_arg_141_);
v___x_180_ = lean_ptr_addr(v_arg_141_);
v___x_181_ = lean_usize_dec_eq(v___x_179_, v___x_180_);
if (v___x_181_ == 0)
{
lean_object* v___x_182_; 
lean_inc_ref(v_arg_141_);
lean_dec_ref_known(v_e_100_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_e_x27_174_, v_arg_141_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_182_, 0, _res.v0);
}
v___y_127_ = v___x_182_;
goto v___jp_126_;
}
else
{
lean_dec_ref(v_e_x27_174_);
v_a_123_ = v_e_100_;
goto v___jp_122_;
}
}
}
else
{
lean_object* v_e_x27_183_; lean_object* v_e_x27_184_; size_t v___x_185_; size_t v___x_186_; uint8_t v___x_187_; 
v_e_x27_183_ = lean_ctor_get(v___y_144_, 0);
lean_inc_ref(v_e_x27_183_);
lean_dec_ref_known(v___y_144_, 1);
v_e_x27_184_ = lean_ctor_get(v_ar_147_, 0);
lean_inc_ref(v_e_x27_184_);
lean_dec_ref_known(v_ar_147_, 1);
v___x_185_ = lean_ptr_addr(v_fn_140_);
v___x_186_ = lean_ptr_addr(v_e_x27_183_);
v___x_187_ = lean_usize_dec_eq(v___x_185_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; 
lean_dec_ref_known(v_e_100_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_e_x27_183_, v_e_x27_184_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_188_, 0, _res.v0);
}
v___y_118_ = v___x_188_;
goto v___jp_117_;
}
else
{
size_t v___x_189_; size_t v___x_190_; uint8_t v___x_191_; 
v___x_189_ = lean_ptr_addr(v_arg_141_);
v___x_190_ = lean_ptr_addr(v_e_x27_184_);
v___x_191_ = lean_usize_dec_eq(v___x_189_, v___x_190_);
if (v___x_191_ == 0)
{
lean_object* v___x_192_; 
lean_dec_ref_known(v_e_100_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_Internal_mkAppS___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__0___redArg(v_e_x27_183_, v_e_x27_184_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_);
v___x_192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_192_, 0, _res.v0);
}
v___y_118_ = v___x_192_;
goto v___jp_117_;
}
else
{
lean_dec_ref(v_e_x27_184_);
lean_dec_ref(v_e_x27_183_);
v_a_114_ = v_e_100_;
goto v___jp_113_;
}
}
}
}
}
v___jp_193_:
{
lean_object* v___x_194_; 
lean_inc_ref(v_arg_141_);
v___x_194_ = lean_sym_dsimp(v_arg_141_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
if (lean_ptr_tag(v___x_194_) == 0)
{
lean_object* v_a_195_; 
v_a_195_ = lean_ctor_get(v___x_194_, 0);
lean_inc(v_a_195_);
lean_dec_ref_known(v___x_194_, 1);
v_ar_147_ = v_a_195_;
v___y_148_ = v_a_101_;
v___y_149_ = v_a_102_;
v___y_150_ = v_a_103_;
v___y_151_ = v_a_104_;
v___y_152_ = v_a_105_;
v___y_153_ = v_a_106_;
v___y_154_ = v_a_107_;
v___y_155_ = v_a_108_;
v___y_156_ = v_a_109_;
goto v___jp_146_;
}
else
{
lean_dec(v___y_144_);
lean_dec_ref_known(v_e_100_, 2);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_194_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_194_);
lean_dec_ref(v___x_194_);
return _res;
}
}
v___jp_196_:
{
lean_object* v___x_197_; 
v___x_197_ = lean_alloc_ctor(0, 0, 1);
lean_ctor_set_uint8(v___x_197_, 0, v___x_112_);
v_ar_147_ = v___x_197_;
v___y_148_ = v_a_101_;
v___y_149_ = v_a_102_;
v___y_150_ = v_a_103_;
v___y_151_ = v_a_104_;
v___y_152_ = v_a_105_;
v___y_153_ = v_a_106_;
v___y_154_ = v_a_107_;
v___y_155_ = v_a_108_;
v___y_156_ = v_a_109_;
goto v___jp_146_;
}
}
else
{
lean_dec(v___x_143_);
lean_dec_ref_known(v_e_100_, 2);
struct lean_results_1 _res = {v___y_144_, v___y_145_};
return _res;
}
}
else
{
lean_object* v___x_205_; 
lean_dec_ref(v_e_100_);
v___x_205_ = lean_obj_once(&l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__3, &l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__3_once, _init_l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__3);
return l_panic___at___00__private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go_spec__1(v___x_205_, v_a_101_, v_a_102_, v_a_103_, v_a_104_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
}
}
else
{
lean_object* v___x_208_; uint8_t v_tag_209_; 
lean_dec_ref(v_e_100_);
v___x_208_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__4));
v_tag_209_ = 0;
struct lean_results_1 _res = {v___x_208_, v_tag_209_};
return _res;
}
v___jp_113_:
{
lean_object* v___x_115_; uint8_t v_tag_116_; 
v___x_115_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_115_, 0, v_a_114_);
lean_ctor_set_uint8(v___x_115_, sizeof(void*)*1, v___x_112_);
v_tag_116_ = 0;
struct lean_results_1 _res = {v___x_115_, v_tag_116_};
return _res;
}
v___jp_117_:
{
if (lean_ptr_tag(v___y_118_) == 0)
{
lean_object* v_a_119_; 
v_a_119_ = lean_ctor_get(v___y_118_, 0);
lean_inc(v_a_119_);
lean_dec_ref_known(v___y_118_, 1);
v_a_114_ = v_a_119_;
goto v___jp_113_;
}
else
{
lean_object* v_a_120_; uint8_t v_tag_121_; 
v_a_120_ = lean_ctor_get(v___y_118_, 0);
lean_inc(v_a_120_);
lean_dec_ref_known(v___y_118_, 1);
v_tag_121_ = 1;
struct lean_results_1 _res = {v_a_120_, v_tag_121_};
return _res;
}
}
v___jp_122_:
{
lean_object* v___x_124_; uint8_t v_tag_125_; 
v___x_124_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_124_, 0, v_a_123_);
lean_ctor_set_uint8(v___x_124_, sizeof(void*)*1, v___x_112_);
v_tag_125_ = 0;
struct lean_results_1 _res = {v___x_124_, v_tag_125_};
return _res;
}
v___jp_126_:
{
if (lean_ptr_tag(v___y_127_) == 0)
{
lean_object* v_a_128_; 
v_a_128_ = lean_ctor_get(v___y_127_, 0);
lean_inc(v_a_128_);
lean_dec_ref_known(v___y_127_, 1);
v_a_123_ = v_a_128_;
goto v___jp_122_;
}
else
{
lean_object* v_a_129_; uint8_t v_tag_130_; 
v_a_129_ = lean_ctor_get(v___y_127_, 0);
lean_inc(v_a_129_);
lean_dec_ref_known(v___y_127_, 1);
v_tag_130_ = 1;
struct lean_results_1 _res = {v_a_129_, v_tag_130_};
return _res;
}
}
v___jp_131_:
{
lean_object* v___x_133_; uint8_t v_tag_134_; 
v___x_133_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_133_, 0, v_a_132_);
lean_ctor_set_uint8(v___x_133_, sizeof(void*)*1, v___x_112_);
v_tag_134_ = 0;
struct lean_results_1 _res = {v___x_133_, v_tag_134_};
return _res;
}
v___jp_135_:
{
if (lean_ptr_tag(v___y_136_) == 0)
{
lean_object* v_a_137_; 
v_a_137_ = lean_ctor_get(v___y_136_, 0);
lean_inc(v_a_137_);
lean_dec_ref_known(v___y_136_, 1);
v_a_132_ = v_a_137_;
goto v___jp_131_;
}
else
{
lean_object* v_a_138_; uint8_t v_tag_139_; 
v_a_138_ = lean_ctor_get(v___y_136_, 0);
lean_inc(v_a_138_);
lean_dec_ref_known(v___y_136_, 1);
v_tag_139_ = 1;
struct lean_results_1 _res = {v_a_138_, v_tag_139_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___boxed(lean_object* v_argsInfo_x3f_210_, lean_object* v_i_211_, lean_object* v_e_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_, lean_object* v_a_216_, lean_object* v_a_217_, lean_object* v_a_218_, lean_object* v_a_219_, lean_object* v_a_220_, lean_object* v_a_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_res_223_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go(v_argsInfo_x3f_210_, v_i_211_, v_e_212_, v_a_213_, v_a_214_, v_a_215_, v_a_216_, v_a_217_, v_a_218_, v_a_219_, v_a_220_, v_a_221_);
v_res_223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_223_, 0, _res.v0);
}
lean_dec(v_a_221_);
lean_dec_ref(v_a_220_);
lean_dec(v_a_219_);
lean_dec_ref(v_a_218_);
lean_dec(v_a_217_);
lean_dec_ref(v_a_216_);
lean_dec(v_a_215_);
lean_dec_ref(v_a_214_);
lean_dec(v_a_213_);
lean_dec(v_i_211_);
lean_dec(v_argsInfo_x3f_210_);
return v_res_223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Sym_DSimp_dsimpAppArgs(lean_object* v_e_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_numArgs_235_; lean_object* v___x_236_; uint8_t v___x_237_; 
v_numArgs_235_ = l_Lean_Expr_getAppNumArgs(v_e_224_);
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = lean_nat_dec_eq(v_numArgs_235_, v___x_236_);
if (v___x_237_ == 0)
{
lean_object* v_f_238_; lean_object* v___y_240_; lean_object* v___y_241_; lean_object* v___y_242_; lean_object* v___y_243_; lean_object* v___y_244_; lean_object* v___y_245_; lean_object* v___y_246_; lean_object* v___y_247_; lean_object* v___y_248_; uint8_t v___x_265_; 
v_f_238_ = l_Lean_Expr_getAppFn(v_e_224_);
v___x_265_ = l_Lean_Expr_isMVar(v_f_238_);
if (v___x_265_ == 0)
{
v___y_240_ = v_a_225_;
v___y_241_ = v_a_226_;
v___y_242_ = v_a_227_;
v___y_243_ = v_a_228_;
v___y_244_ = v_a_229_;
v___y_245_ = v_a_230_;
v___y_246_ = v_a_231_;
v___y_247_ = v_a_232_;
v___y_248_ = v_a_233_;
goto v___jp_239_;
}
else
{
lean_object* v___y_266_; uint8_t v___y_267_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_instantiateAssignedMVarHeadS_x3f(v_e_224_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_, v_a_233_);
v___y_266_ = _res.v0;
v___y_267_ = _res.v1;
}
if (v___y_267_ == 0)
{
if (lean_obj_tag(v___y_266_) == 1)
{
lean_object* v_val_268_; lean_object* v___x_269_; uint8_t v_tag_270_; 
lean_dec_ref(v_f_238_);
lean_dec(v_numArgs_235_);
lean_dec_ref(v_e_224_);
v_val_268_ = lean_ctor_get(v___y_266_, 0);
lean_inc(v_val_268_);
lean_dec_ref_known(v___y_266_, 1);
v___x_269_ = lean_alloc_ctor(1, 1, 1);
lean_ctor_set(v___x_269_, 0, v_val_268_);
lean_ctor_set_uint8(v___x_269_, sizeof(void*)*1, v___x_237_);
v_tag_270_ = 0;
struct lean_results_1 _res = {v___x_269_, v_tag_270_};
return _res;
}
else
{
lean_dec(v___y_266_);
v___y_240_ = v_a_225_;
v___y_241_ = v_a_226_;
v___y_242_ = v_a_227_;
v___y_243_ = v_a_228_;
v___y_244_ = v_a_229_;
v___y_245_ = v_a_230_;
v___y_246_ = v_a_231_;
v___y_247_ = v_a_232_;
v___y_248_ = v_a_233_;
goto v___jp_239_;
}
}
else
{
uint8_t v_tag_271_; 
lean_dec_ref(v_f_238_);
lean_dec(v_numArgs_235_);
lean_dec_ref(v_e_224_);
v_tag_271_ = 1;
struct lean_results_1 _res = {v___y_266_, v_tag_271_};
return _res;
}
}
v___jp_239_:
{
lean_object* v___y_249_; uint8_t v___y_250_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getProofInstInfoOfExpr_x3f(v_f_238_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
if (!lean_is_scalar(v___y_249_))
{
lean_object* v_val_254_; lean_object* v___x_256_; uint8_t v_isShared_257_; uint8_t v_isSharedCheck_263_; 
v_val_254_ = lean_ctor_get(v___y_249_, 0);
v_isSharedCheck_263_ = !lean_is_exclusive(v___y_249_);
if (v_isSharedCheck_263_ == 0)
{
v___x_256_ = v___y_249_;
v_isShared_257_ = v_isSharedCheck_263_;
goto v_resetjp_255_;
}
else
{
lean_inc(v_val_254_);
lean_dec(v___y_249_);
v___x_256_ = lean_box(0);
v_isShared_257_ = v_isSharedCheck_263_;
goto v_resetjp_255_;
}
v_resetjp_255_:
{
lean_object* v___x_259_; 
if (v_isShared_257_ == 0)
{
v___x_259_ = v___x_256_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_262_; 
v_reuseFailAlloc_262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_262_, 0, v_val_254_);
v___x_259_ = v_reuseFailAlloc_262_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
lean_object* v___y_260_; uint8_t v___y_261_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go(v___x_259_, v_numArgs_235_, v_e_224_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_260_ = _res.v0;
v___y_261_ = _res.v1;
}
lean_dec(v_numArgs_235_);
lean_dec_ref(v___x_259_);
struct lean_results_1 _res = {v___y_260_, v___y_261_};
return _res;
}
}
}
else
{
lean_object* v___x_251_; lean_object* v___y_252_; uint8_t v___y_253_; 
v___x_251_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go(v___x_251_, v_numArgs_235_, v_e_224_, v___y_240_, v___y_241_, v___y_242_, v___y_243_, v___y_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
v___y_252_ = _res.v0;
v___y_253_ = _res.v1;
}
lean_dec(v_numArgs_235_);
struct lean_results_1 _res = {v___y_252_, v___y_253_};
return _res;
}
}
else
{
uint8_t v_tag_264_; 
lean_dec(v_numArgs_235_);
lean_dec_ref(v_e_224_);
v_tag_264_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_264_};
return _res;
}
}
}
else
{
lean_object* v___x_272_; uint8_t v_tag_273_; 
lean_dec(v_numArgs_235_);
lean_dec_ref(v_e_224_);
v___x_272_ = ((lean_object*)(l___private_Lean_Meta_Sym_DSimp_App_0__Lean_Meta_Sym_DSimp_dsimpAppArgs_go___closed__4));
v_tag_273_ = 0;
struct lean_results_1 _res = {v___x_272_, v_tag_273_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Sym_DSimp_dsimpAppArgs___boxed(lean_object* v_e_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_, lean_object* v_a_281_, lean_object* v_a_282_, lean_object* v_a_283_, lean_object* v_a_284_){
_start:
{
lean_object* v_res_285_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_DSimp_dsimpAppArgs(v_e_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_, v_a_280_, v_a_281_, v_a_282_, v_a_283_);
v_res_285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_285_, 0, _res.v0);
}
lean_dec(v_a_283_);
lean_dec_ref(v_a_282_);
lean_dec(v_a_281_);
lean_dec_ref(v_a_280_);
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
return v_res_285_;
}
}
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_Result(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_ProofInstInfo(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Sym_DSimp_App(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_ProofInstInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Sym_DSimp_App(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Sym_DSimp_DSimpM(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_DSimp_Result(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_AlphaShareBuilder(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_ProofInstInfo(uint8_t builtin);
lean_object* initialize_Lean_Meta_Sym_InstantiateMVarsS(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Sym_DSimp_App(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Sym_DSimp_DSimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_DSimp_Result(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_AlphaShareBuilder(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_ProofInstInfo(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Sym_InstantiateMVarsS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Sym_DSimp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Sym_DSimp_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Sym_DSimp_App(builtin);
}
#ifdef __cplusplus
}
#endif
