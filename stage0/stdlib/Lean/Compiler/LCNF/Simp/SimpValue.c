// Lean compiler output
// Module: Lean.Compiler.LCNF.Simp.SimpValue
// Imports: public import Lean.Compiler.LCNF.Simp.SimpM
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
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Compiler_getImplementedBy_x3f(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_getPhase___redArg(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(uint8_t, lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Compiler_LCNF_LetValue_toExpr(uint8_t, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCtorDiscrCore_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(uint8_t, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpProj_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Nat"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "add"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decLt"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(70, 116, 195, 81, 41, 93, 3, 179)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ble"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(18, 188, 15, 95, 29, 42, 30, 33)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5_value;
static const lean_string_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "decLe"};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6_value;
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(155, 221, 223, 104, 58, 13, 204, 158)}};
static const lean_ctor_object l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value_aux_0),((lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__6_value),LEAN_SCALAR_PTR_LITERAL(222, 181, 165, 207, 140, 26, 31, 233)}};
static const lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7 = (const lean_object*)&l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(lean_object* v_e_1_, lean_object* v_a_2_, lean_object* v_a_3_, lean_object* v_a_4_){
_start:
{
if (lean_obj_tag(v_e_1_) == 2)
{
lean_object* v_idx_6_; lean_object* v_struct_7_; lean_object* v___y_8_; uint8_t v___y_9_; 
v_idx_6_ = lean_ctor_get(v_e_1_, 1);
v_struct_7_ = lean_ctor_get(v_e_1_, 2);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_findCtor_x3f___redArg(v_struct_7_, v_a_2_, v_a_3_, v_a_4_);
v___y_8_ = _res.v0;
v___y_9_ = _res.v1;
}
if (v___y_9_ == 0)
{
if (lean_obj_tag(v___y_8_) == 1)
{
lean_object* v_val_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_27_; 
v_val_10_ = lean_ctor_get(v___y_8_, 0);
v_isSharedCheck_27_ = !lean_is_exclusive(v___y_8_);
if (v_isSharedCheck_27_ == 0)
{
v___x_12_ = v___y_8_;
v_isShared_13_ = v_isSharedCheck_27_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_val_10_);
lean_dec(v___y_8_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_27_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
if (lean_obj_tag(v_val_10_) == 0)
{
lean_object* v_val_14_; lean_object* v_args_15_; lean_object* v_numParams_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_22_; 
v_val_14_ = lean_ctor_get(v_val_10_, 0);
lean_inc_ref(v_val_14_);
v_args_15_ = lean_ctor_get(v_val_10_, 1);
lean_inc_ref(v_args_15_);
lean_dec_ref_known(v_val_10_, 2);
v_numParams_16_ = lean_ctor_get(v_val_14_, 3);
lean_inc(v_numParams_16_);
lean_dec_ref(v_val_14_);
v___x_17_ = lean_box(0);
v___x_18_ = lean_nat_add(v_numParams_16_, v_idx_6_);
lean_dec(v_numParams_16_);
v___x_19_ = lean_array_get(v___x_17_, v_args_15_, v___x_18_);
lean_dec(v___x_18_);
lean_dec_ref(v_args_15_);
v___x_20_ = l_Lean_Compiler_LCNF_Arg_toLetValue___redArg(v___x_19_);
lean_dec(v___x_19_);
if (v_isShared_13_ == 0)
{
lean_ctor_set(v___x_12_, 0, v___x_20_);
v___x_22_ = v___x_12_;
goto v_reusejp_21_;
}
else
{
lean_object* v_reuseFailAlloc_24_; 
v_reuseFailAlloc_24_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_24_, 0, v___x_20_);
v___x_22_ = v_reuseFailAlloc_24_;
goto v_reusejp_21_;
}
v_reusejp_21_:
{
uint8_t v_tag_23_; 
v_tag_23_ = 0;
struct lean_results_1 _res = {v___x_22_, v_tag_23_};
return _res;
}
}
else
{
lean_object* v___x_25_; uint8_t v_tag_26_; 
lean_dec_ref_known(v_val_10_, 1);
lean_del_object(v___x_12_);
v___x_25_ = lean_box(0);
v_tag_26_ = 0;
struct lean_results_1 _res = {v___x_25_, v_tag_26_};
return _res;
}
}
}
else
{
lean_object* v___x_28_; uint8_t v_tag_29_; 
lean_dec(v___y_8_);
v___x_28_ = lean_box(0);
v_tag_29_ = 0;
struct lean_results_1 _res = {v___x_28_, v_tag_29_};
return _res;
}
}
else
{
uint8_t v_tag_30_; 
v_tag_30_ = 1;
struct lean_results_1 _res = {v___y_8_, v_tag_30_};
return _res;
}
}
else
{
lean_object* v___x_31_; uint8_t v_tag_32_; 
v___x_31_ = lean_box(0);
v_tag_32_ = 0;
struct lean_results_1 _res = {v___x_31_, v_tag_32_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg___boxed(lean_object* v_e_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_){
_start:
{
lean_object* v_res_38_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(v_e_33_, v_a_34_, v_a_35_, v_a_36_);
v_res_38_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_38_, 0, _res.v0);
}
lean_dec(v_a_36_);
lean_dec(v_a_35_);
lean_dec_ref(v_a_34_);
lean_dec(v_e_33_);
return v_res_38_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpProj_x3f(lean_object* v_e_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_, lean_object* v_a_46_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(v_e_39_, v_a_42_, v_a_44_, v_a_46_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpProj_x3f___boxed(lean_object* v_e_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpProj_x3f(v_e_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_, v_a_57_);
v_res_59_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_59_, 0, _res.v0);
}
lean_dec(v_a_57_);
lean_dec_ref(v_a_56_);
lean_dec(v_a_55_);
lean_dec_ref(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_e_50_);
return v_res_59_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(lean_object* v_e_62_, lean_object* v_a_63_){
_start:
{
if (lean_obj_tag(v_e_62_) == 4)
{
lean_object* v_fvarId_65_; lean_object* v_args_66_; uint8_t v___x_67_; lean_object* v___y_68_; uint8_t v___y_69_; 
v_fvarId_65_ = lean_ctor_get(v_e_62_, 0);
v_args_66_ = lean_ctor_get(v_e_62_, 1);
v___x_67_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetDecl_x3f___redArg(v___x_67_, v_fvarId_65_, v_a_63_);
v___y_68_ = _res.v0;
v___y_69_ = _res.v1;
}
if (v___y_69_ == 0)
{
if (lean_obj_tag(v___y_68_) == 1)
{
lean_object* v_val_70_; lean_object* v___x_72_; uint8_t v_isShared_73_; uint8_t v_isSharedCheck_118_; 
v_val_70_ = lean_ctor_get(v___y_68_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v___y_68_);
if (v_isSharedCheck_118_ == 0)
{
v___x_72_ = v___y_68_;
v_isShared_73_ = v_isSharedCheck_118_;
goto v_resetjp_71_;
}
else
{
lean_inc(v_val_70_);
lean_dec(v___y_68_);
v___x_72_ = lean_box(0);
v_isShared_73_ = v_isSharedCheck_118_;
goto v_resetjp_71_;
}
v_resetjp_71_:
{
lean_object* v_value_74_; 
v_value_74_ = lean_ctor_get(v_val_70_, 3);
lean_inc(v_value_74_);
lean_dec(v_val_70_);
switch(lean_obj_tag(v_value_74_))
{
case 1:
{
lean_object* v___x_75_; uint8_t v_tag_76_; 
lean_del_object(v___x_72_);
v___x_75_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___closed__0));
v_tag_76_ = 0;
struct lean_results_1 _res = {v___x_75_, v_tag_76_};
return _res;
}
case 3:
{
lean_object* v_declName_77_; lean_object* v_us_78_; lean_object* v_args_79_; lean_object* v___x_81_; uint8_t v_isShared_82_; uint8_t v_isSharedCheck_96_; 
v_declName_77_ = lean_ctor_get(v_value_74_, 0);
v_us_78_ = lean_ctor_get(v_value_74_, 1);
v_args_79_ = lean_ctor_get(v_value_74_, 2);
v_isSharedCheck_96_ = !lean_is_exclusive(v_value_74_);
if (v_isSharedCheck_96_ == 0)
{
v___x_81_ = v_value_74_;
v_isShared_82_ = v_isSharedCheck_96_;
goto v_resetjp_80_;
}
else
{
lean_inc(v_args_79_);
lean_inc(v_us_78_);
lean_inc(v_declName_77_);
lean_dec(v_value_74_);
v___x_81_ = lean_box(0);
v_isShared_82_ = v_isSharedCheck_96_;
goto v_resetjp_80_;
}
v_resetjp_80_:
{
lean_object* v___x_83_; lean_object* v___x_84_; uint8_t v___x_85_; 
v___x_83_ = lean_array_get_size(v_args_66_);
v___x_84_ = lean_unsigned_to_nat(0u);
v___x_85_ = lean_nat_dec_eq(v___x_83_, v___x_84_);
if (v___x_85_ == 0)
{
lean_object* v___x_86_; lean_object* v___x_88_; 
v___x_86_ = l_Array_append___redArg(v_args_79_, v_args_66_);
if (v_isShared_82_ == 0)
{
lean_ctor_set(v___x_81_, 2, v___x_86_);
v___x_88_ = v___x_81_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_declName_77_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_us_78_);
lean_ctor_set(v_reuseFailAlloc_93_, 2, v___x_86_);
v___x_88_ = v_reuseFailAlloc_93_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
lean_object* v___x_90_; 
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 0, v___x_88_);
v___x_90_ = v___x_72_;
goto v_reusejp_89_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v___x_88_);
v___x_90_ = v_reuseFailAlloc_92_;
goto v_reusejp_89_;
}
v_reusejp_89_:
{
uint8_t v_tag_91_; 
v_tag_91_ = 0;
struct lean_results_1 _res = {v___x_90_, v_tag_91_};
return _res;
}
}
}
else
{
lean_object* v___x_94_; uint8_t v_tag_95_; 
lean_del_object(v___x_81_);
lean_dec_ref(v_args_79_);
lean_dec(v_us_78_);
lean_dec(v_declName_77_);
lean_del_object(v___x_72_);
v___x_94_ = lean_box(0);
v_tag_95_ = 0;
struct lean_results_1 _res = {v___x_94_, v_tag_95_};
return _res;
}
}
}
case 4:
{
lean_object* v_fvarId_97_; lean_object* v_args_98_; lean_object* v___x_100_; uint8_t v_isShared_101_; uint8_t v_isSharedCheck_115_; 
v_fvarId_97_ = lean_ctor_get(v_value_74_, 0);
v_args_98_ = lean_ctor_get(v_value_74_, 1);
v_isSharedCheck_115_ = !lean_is_exclusive(v_value_74_);
if (v_isSharedCheck_115_ == 0)
{
v___x_100_ = v_value_74_;
v_isShared_101_ = v_isSharedCheck_115_;
goto v_resetjp_99_;
}
else
{
lean_inc(v_args_98_);
lean_inc(v_fvarId_97_);
lean_dec(v_value_74_);
v___x_100_ = lean_box(0);
v_isShared_101_ = v_isSharedCheck_115_;
goto v_resetjp_99_;
}
v_resetjp_99_:
{
lean_object* v___x_102_; lean_object* v___x_103_; uint8_t v___x_104_; 
v___x_102_ = lean_array_get_size(v_args_66_);
v___x_103_ = lean_unsigned_to_nat(0u);
v___x_104_ = lean_nat_dec_eq(v___x_102_, v___x_103_);
if (v___x_104_ == 0)
{
lean_object* v___x_105_; lean_object* v___x_107_; 
v___x_105_ = l_Array_append___redArg(v_args_98_, v_args_66_);
if (v_isShared_101_ == 0)
{
lean_ctor_set(v___x_100_, 1, v___x_105_);
v___x_107_ = v___x_100_;
goto v_reusejp_106_;
}
else
{
lean_object* v_reuseFailAlloc_112_; 
v_reuseFailAlloc_112_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_reuseFailAlloc_112_, 0, v_fvarId_97_);
lean_ctor_set(v_reuseFailAlloc_112_, 1, v___x_105_);
v___x_107_ = v_reuseFailAlloc_112_;
goto v_reusejp_106_;
}
v_reusejp_106_:
{
lean_object* v___x_109_; 
if (v_isShared_73_ == 0)
{
lean_ctor_set(v___x_72_, 0, v___x_107_);
v___x_109_ = v___x_72_;
goto v_reusejp_108_;
}
else
{
lean_object* v_reuseFailAlloc_111_; 
v_reuseFailAlloc_111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_111_, 0, v___x_107_);
v___x_109_ = v_reuseFailAlloc_111_;
goto v_reusejp_108_;
}
v_reusejp_108_:
{
uint8_t v_tag_110_; 
v_tag_110_ = 0;
struct lean_results_1 _res = {v___x_109_, v_tag_110_};
return _res;
}
}
}
else
{
lean_object* v___x_113_; uint8_t v_tag_114_; 
lean_del_object(v___x_100_);
lean_dec_ref(v_args_98_);
lean_dec(v_fvarId_97_);
lean_del_object(v___x_72_);
v___x_113_ = lean_box(0);
v_tag_114_ = 0;
struct lean_results_1 _res = {v___x_113_, v_tag_114_};
return _res;
}
}
}
default: 
{
lean_object* v___x_116_; uint8_t v_tag_117_; 
lean_dec(v_value_74_);
lean_del_object(v___x_72_);
v___x_116_ = lean_box(0);
v_tag_117_ = 0;
struct lean_results_1 _res = {v___x_116_, v_tag_117_};
return _res;
}
}
}
}
else
{
lean_object* v___x_119_; uint8_t v_tag_120_; 
lean_dec(v___y_68_);
v___x_119_ = lean_box(0);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___x_119_, v_tag_120_};
return _res;
}
}
else
{
uint8_t v_tag_121_; 
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_68_, v_tag_121_};
return _res;
}
}
else
{
lean_object* v___x_122_; uint8_t v_tag_123_; 
v___x_122_ = lean_box(0);
v_tag_123_ = 0;
struct lean_results_1 _res = {v___x_122_, v_tag_123_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg___boxed(lean_object* v_e_124_, lean_object* v_a_125_, lean_object* v_a_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(v_e_124_, v_a_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v_a_125_);
lean_dec(v_e_124_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f(lean_object* v_e_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(v_e_128_, v_a_133_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___boxed(lean_object* v_e_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_res_148_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f(v_e_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_);
v_res_148_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_148_, 0, _res.v0);
}
lean_dec(v_a_146_);
lean_dec_ref(v_a_145_);
lean_dec(v_a_144_);
lean_dec_ref(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_e_139_);
return v_res_148_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(lean_object* v_e_151_, lean_object* v_a_152_, lean_object* v_a_153_, lean_object* v_a_154_, lean_object* v_a_155_, lean_object* v_a_156_){
_start:
{
if (lean_obj_tag(v_e_151_) == 3)
{
lean_object* v_declName_161_; lean_object* v___x_162_; lean_object* v_env_163_; uint8_t v___x_164_; lean_object* v___x_165_; 
v_declName_161_ = lean_ctor_get(v_e_151_, 0);
v___x_162_ = lean_st_ref_get(v_a_156_);
v_env_163_ = lean_ctor_get(v___x_162_, 0);
lean_inc_ref(v_env_163_);
lean_dec(v___x_162_);
v___x_164_ = 0;
v___x_165_ = l_Lean_Environment_find_x3f(v_env_163_, v_declName_161_, v___x_164_);
lean_dec_ref(v_env_163_);
if (lean_obj_tag(v___x_165_) == 1)
{
lean_object* v_val_166_; 
v_val_166_ = lean_ctor_get(v___x_165_, 0);
lean_inc(v_val_166_);
lean_dec_ref_known(v___x_165_, 1);
if (lean_obj_tag(v_val_166_) == 6)
{
uint8_t v___x_167_; lean_object* v___x_168_; lean_object* v___y_169_; uint8_t v___y_170_; 
lean_dec_ref_known(v_val_166_, 1);
v___x_167_ = 0;
v___x_168_ = l_Lean_Compiler_LCNF_LetValue_toExpr(v___x_167_, v_e_151_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpCtorDiscrCore_x3f(v___x_168_, v_a_152_, v_a_153_, v_a_154_, v_a_155_, v_a_156_);
v___y_169_ = _res.v0;
v___y_170_ = _res.v1;
}
if (v___y_170_ == 0)
{
if (lean_obj_tag(v___y_169_) == 1)
{
lean_object* v_val_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_181_; 
v_val_171_ = lean_ctor_get(v___y_169_, 0);
v_isSharedCheck_181_ = !lean_is_exclusive(v___y_169_);
if (v_isSharedCheck_181_ == 0)
{
v___x_173_ = v___y_169_;
v_isShared_174_ = v_isSharedCheck_181_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_val_171_);
lean_dec(v___y_169_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_181_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_178_; 
v___x_175_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___closed__0));
v___x_176_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_176_, 0, v_val_171_);
lean_ctor_set(v___x_176_, 1, v___x_175_);
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_176_);
v___x_178_ = v___x_173_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v___x_176_);
v___x_178_ = v_reuseFailAlloc_180_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
uint8_t v_tag_179_; 
v_tag_179_ = 0;
struct lean_results_1 _res = {v___x_178_, v_tag_179_};
return _res;
}
}
}
else
{
lean_object* v___x_182_; uint8_t v_tag_183_; 
lean_dec(v___y_169_);
v___x_182_ = lean_box(0);
v_tag_183_ = 0;
struct lean_results_1 _res = {v___x_182_, v_tag_183_};
return _res;
}
}
else
{
uint8_t v_tag_184_; 
v_tag_184_ = 1;
struct lean_results_1 _res = {v___y_169_, v_tag_184_};
return _res;
}
}
else
{
lean_dec(v_val_166_);
lean_dec_ref_known(v_e_151_, 3);
goto v___jp_158_;
}
}
else
{
lean_dec(v___x_165_);
lean_dec_ref_known(v_e_151_, 3);
goto v___jp_158_;
}
}
else
{
lean_object* v___x_185_; uint8_t v_tag_186_; 
lean_dec(v_e_151_);
v___x_185_ = lean_box(0);
v_tag_186_ = 0;
struct lean_results_1 _res = {v___x_185_, v_tag_186_};
return _res;
}
v___jp_158_:
{
lean_object* v___x_159_; uint8_t v_tag_160_; 
v___x_159_ = lean_box(0);
v_tag_160_ = 0;
struct lean_results_1 _res = {v___x_159_, v_tag_160_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg___boxed(lean_object* v_e_187_, lean_object* v_a_188_, lean_object* v_a_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_){
_start:
{
lean_object* v_res_194_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(v_e_187_, v_a_188_, v_a_189_, v_a_190_, v_a_191_, v_a_192_);
v_res_194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_194_, 0, _res.v0);
}
lean_dec(v_a_192_);
lean_dec_ref(v_a_191_);
lean_dec(v_a_190_);
lean_dec_ref(v_a_189_);
lean_dec_ref(v_a_188_);
return v_res_194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f(lean_object* v_e_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_, lean_object* v_a_201_, lean_object* v_a_202_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(v_e_195_, v_a_198_, v_a_199_, v_a_200_, v_a_201_, v_a_202_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___boxed(lean_object* v_e_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v_res_215_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f(v_e_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_);
v_res_215_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_215_, 0, _res.v0);
}
lean_dec(v_a_213_);
lean_dec_ref(v_a_212_);
lean_dec(v_a_211_);
lean_dec_ref(v_a_210_);
lean_dec_ref(v_a_209_);
lean_dec(v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_215_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg(lean_object* v_e_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
if (lean_obj_tag(v_e_230_) == 3)
{
lean_object* v_declName_244_; lean_object* v_args_245_; lean_object* v___x_246_; lean_object* v___x_315_; uint8_t v___x_316_; 
v_declName_244_ = lean_ctor_get(v_e_230_, 0);
v_args_245_ = lean_ctor_get(v_e_230_, 2);
v___x_246_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0));
v___x_315_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5));
v___x_316_ = lean_name_eq(v_declName_244_, v___x_315_);
if (v___x_316_ == 0)
{
lean_object* v___x_317_; uint8_t v___x_318_; 
v___x_317_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7));
v___x_318_ = lean_name_eq(v_declName_244_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; uint8_t v_tag_320_; 
v___x_319_ = lean_box(0);
v_tag_320_ = 0;
struct lean_results_1 _res = {v___x_319_, v_tag_320_};
return _res;
}
else
{
goto v___jp_247_;
}
}
else
{
goto v___jp_247_;
}
v___jp_247_:
{
uint8_t v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
v___x_248_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_231_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_251_ = lean_obj_tag_nat(v___y_249_);
lean_dec(v___y_249_);
v___x_252_ = lean_unsigned_to_nat(1u);
v___x_253_ = lean_nat_dec_eq(v___x_251_, v___x_252_);
if (v___x_253_ == 0)
{
lean_object* v___x_254_; uint8_t v_tag_255_; 
v___x_254_ = lean_box(0);
v_tag_255_ = 0;
struct lean_results_1 _res = {v___x_254_, v_tag_255_};
return _res;
}
else
{
lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_256_ = lean_array_get_size(v_args_245_);
v___x_257_ = lean_unsigned_to_nat(2u);
v___x_258_ = lean_nat_dec_eq(v___x_256_, v___x_257_);
if (v___x_258_ == 0)
{
goto v___jp_241_;
}
else
{
lean_object* v___x_259_; lean_object* v___x_260_; 
v___x_259_ = lean_unsigned_to_nat(0u);
v___x_260_ = lean_array_fget_borrowed(v_args_245_, v___x_259_);
if (lean_obj_tag(v___x_260_) == 1)
{
lean_object* v_fvarId_261_; lean_object* v___x_262_; uint8_t v___x_263_; lean_object* v___y_264_; uint8_t v___y_265_; 
v_fvarId_261_ = lean_ctor_get(v___x_260_, 0);
v___x_262_ = lean_array_fget_borrowed(v_args_245_, v___x_252_);
v___x_263_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_263_, v_fvarId_261_, v_a_232_);
v___y_264_ = _res.v0;
v___y_265_ = _res.v1;
}
if (v___y_265_ == 0)
{
if (lean_obj_tag(v___y_264_) == 1)
{
lean_object* v_val_266_; 
v_val_266_ = lean_ctor_get(v___y_264_, 0);
lean_inc(v_val_266_);
lean_dec_ref_known(v___y_264_, 1);
if (lean_obj_tag(v_val_266_) == 3)
{
lean_object* v_declName_267_; 
v_declName_267_ = lean_ctor_get(v_val_266_, 0);
lean_inc(v_declName_267_);
if (lean_obj_tag(v_declName_267_) == 1)
{
lean_object* v_pre_268_; 
v_pre_268_ = lean_ctor_get(v_declName_267_, 0);
lean_inc(v_pre_268_);
if (lean_obj_tag(v_pre_268_) == 1)
{
lean_object* v_pre_269_; 
v_pre_269_ = lean_ctor_get(v_pre_268_, 0);
if (lean_obj_tag(v_pre_269_) == 0)
{
lean_object* v_args_270_; lean_object* v___x_272_; uint8_t v_isShared_273_; uint8_t v_isSharedCheck_311_; 
v_args_270_ = lean_ctor_get(v_val_266_, 2);
v_isSharedCheck_311_ = !lean_is_exclusive(v_val_266_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; lean_object* v_unused_313_; 
v_unused_312_ = lean_ctor_get(v_val_266_, 1);
lean_dec(v_unused_312_);
v_unused_313_ = lean_ctor_get(v_val_266_, 0);
lean_dec(v_unused_313_);
v___x_272_ = v_val_266_;
v_isShared_273_ = v_isSharedCheck_311_;
goto v_resetjp_271_;
}
else
{
lean_inc(v_args_270_);
lean_dec(v_val_266_);
v___x_272_ = lean_box(0);
v_isShared_273_ = v_isSharedCheck_311_;
goto v_resetjp_271_;
}
v_resetjp_271_:
{
lean_object* v_str_274_; lean_object* v_str_275_; uint8_t v___x_276_; 
v_str_274_ = lean_ctor_get(v_declName_267_, 1);
lean_inc_ref(v_str_274_);
lean_dec_ref_known(v_declName_267_, 2);
v_str_275_ = lean_ctor_get(v_pre_268_, 1);
lean_inc_ref(v_str_275_);
lean_dec_ref_known(v_pre_268_, 2);
v___x_276_ = lean_string_dec_eq(v_str_275_, v___x_246_);
lean_dec_ref(v_str_275_);
if (v___x_276_ == 0)
{
lean_dec_ref(v_str_274_);
lean_del_object(v___x_272_);
lean_dec_ref(v_args_270_);
goto v___jp_238_;
}
else
{
lean_object* v___x_277_; uint8_t v___x_278_; 
v___x_277_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1));
v___x_278_ = lean_string_dec_eq(v_str_274_, v___x_277_);
lean_dec_ref(v_str_274_);
if (v___x_278_ == 0)
{
lean_del_object(v___x_272_);
lean_dec_ref(v_args_270_);
goto v___jp_238_;
}
else
{
lean_object* v___x_279_; uint8_t v___x_280_; 
v___x_279_ = lean_array_get_size(v_args_270_);
v___x_280_ = lean_nat_dec_eq(v___x_279_, v___x_257_);
if (v___x_280_ == 0)
{
lean_del_object(v___x_272_);
lean_dec_ref(v_args_270_);
goto v___jp_238_;
}
else
{
lean_object* v___x_281_; 
v___x_281_ = lean_array_fget_borrowed(v_args_270_, v___x_252_);
if (lean_obj_tag(v___x_281_) == 1)
{
lean_object* v_fvarId_282_; lean_object* v___x_283_; lean_object* v___y_284_; uint8_t v___y_285_; 
v_fvarId_282_ = lean_ctor_get(v___x_281_, 0);
lean_inc(v_fvarId_282_);
v___x_283_ = lean_array_fget(v_args_270_, v___x_259_);
lean_dec_ref(v_args_270_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_263_, v_fvarId_282_, v_a_232_);
v___y_284_ = _res.v0;
v___y_285_ = _res.v1;
}
lean_dec(v_fvarId_282_);
if (v___y_285_ == 0)
{
if (lean_obj_tag(v___y_284_) == 1)
{
lean_object* v_val_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_310_; 
v_val_286_ = lean_ctor_get(v___y_284_, 0);
v_isSharedCheck_310_ = !lean_is_exclusive(v___y_284_);
if (v_isSharedCheck_310_ == 0)
{
v___x_288_ = v___y_284_;
v_isShared_289_ = v_isSharedCheck_310_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_val_286_);
lean_dec(v___y_284_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_310_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
if (lean_obj_tag(v_val_286_) == 0)
{
lean_object* v_value_290_; 
v_value_290_ = lean_ctor_get(v_val_286_, 0);
lean_inc_ref(v_value_290_);
lean_dec_ref_known(v_val_286_, 1);
if (lean_ptr_tag(v_value_290_) == 0)
{
lean_object* v_val_291_; uint8_t v___x_292_; 
v_val_291_ = lean_ctor_get(v_value_290_, 0);
lean_inc(v_val_291_);
lean_dec_ref_known(v_value_290_, 1);
v___x_292_ = lean_nat_dec_eq(v_val_291_, v___x_252_);
lean_dec(v_val_291_);
if (v___x_292_ == 0)
{
lean_del_object(v___x_288_);
lean_dec(v___x_283_);
lean_del_object(v___x_272_);
goto v___jp_235_;
}
else
{
lean_object* v___x_293_; lean_object* v_env_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
v___x_293_ = lean_st_ref_get(v_a_233_);
v_env_294_ = lean_ctor_get(v___x_293_, 0);
lean_inc_ref(v_env_294_);
lean_dec(v___x_293_);
v___x_295_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3));
v___x_296_ = l_Lean_Environment_contains(v_env_294_, v___x_295_, v___x_248_);
lean_dec_ref(v_env_294_);
if (v___x_296_ == 0)
{
lean_object* v___x_297_; uint8_t v_tag_298_; 
lean_del_object(v___x_288_);
lean_dec(v___x_283_);
lean_del_object(v___x_272_);
v___x_297_ = lean_box(0);
v_tag_298_ = 0;
struct lean_results_1 _res = {v___x_297_, v_tag_298_};
return _res;
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_304_; 
v___x_299_ = lean_box(0);
v___x_300_ = lean_mk_empty_array_with_capacity(v___x_257_);
v___x_301_ = lean_array_push(v___x_300_, v___x_283_);
lean_inc(v___x_262_);
v___x_302_ = lean_array_push(v___x_301_, v___x_262_);
if (v_isShared_273_ == 0)
{
lean_ctor_set(v___x_272_, 2, v___x_302_);
lean_ctor_set(v___x_272_, 1, v___x_299_);
lean_ctor_set(v___x_272_, 0, v___x_295_);
v___x_304_ = v___x_272_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v___x_295_);
lean_ctor_set(v_reuseFailAlloc_309_, 1, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_309_, 2, v___x_302_);
v___x_304_ = v_reuseFailAlloc_309_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_306_; 
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_304_);
v___x_306_ = v___x_288_;
goto v_reusejp_305_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_304_);
v___x_306_ = v_reuseFailAlloc_308_;
goto v_reusejp_305_;
}
v_reusejp_305_:
{
uint8_t v_tag_307_; 
v_tag_307_ = 0;
struct lean_results_1 _res = {v___x_306_, v_tag_307_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_value_290_);
lean_del_object(v___x_288_);
lean_dec(v___x_283_);
lean_del_object(v___x_272_);
goto v___jp_235_;
}
}
else
{
lean_del_object(v___x_288_);
lean_dec(v_val_286_);
lean_dec(v___x_283_);
lean_del_object(v___x_272_);
goto v___jp_235_;
}
}
}
else
{
lean_dec(v___y_284_);
lean_dec(v___x_283_);
lean_del_object(v___x_272_);
goto v___jp_235_;
}
}
else
{
lean_dec(v___x_283_);
lean_del_object(v___x_272_);
struct lean_results_1 _res = {v___y_284_, v___y_285_};
return _res;
}
}
else
{
lean_del_object(v___x_272_);
lean_dec_ref(v_args_270_);
goto v___jp_238_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_268_, 2);
lean_dec_ref_known(v_declName_267_, 2);
lean_dec_ref_known(v_val_266_, 3);
goto v___jp_238_;
}
}
else
{
lean_dec_ref_known(v_declName_267_, 2);
lean_dec(v_pre_268_);
lean_dec_ref_known(v_val_266_, 3);
goto v___jp_238_;
}
}
else
{
lean_dec(v_declName_267_);
lean_dec_ref_known(v_val_266_, 3);
goto v___jp_238_;
}
}
else
{
lean_dec(v_val_266_);
goto v___jp_238_;
}
}
else
{
lean_dec(v___y_264_);
goto v___jp_238_;
}
}
else
{
struct lean_results_1 _res = {v___y_264_, v___y_265_};
return _res;
}
}
else
{
goto v___jp_241_;
}
}
}
}
else
{
uint8_t v_tag_314_; 
v_tag_314_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_314_};
return _res;
}
}
}
else
{
lean_object* v___x_321_; uint8_t v_tag_322_; 
v___x_321_ = lean_box(0);
v_tag_322_ = 0;
struct lean_results_1 _res = {v___x_321_, v_tag_322_};
return _res;
}
v___jp_235_:
{
lean_object* v___x_236_; uint8_t v_tag_237_; 
v___x_236_ = lean_box(0);
v_tag_237_ = 0;
struct lean_results_1 _res = {v___x_236_, v_tag_237_};
return _res;
}
v___jp_238_:
{
lean_object* v___x_239_; uint8_t v_tag_240_; 
v___x_239_ = lean_box(0);
v_tag_240_ = 0;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
v___jp_241_:
{
lean_object* v___x_242_; uint8_t v_tag_243_; 
v___x_242_ = lean_box(0);
v_tag_243_ = 0;
struct lean_results_1 _res = {v___x_242_, v_tag_243_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___boxed(lean_object* v_e_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_){
_start:
{
lean_object* v_res_328_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg(v_e_323_, v_a_324_, v_a_325_, v_a_326_);
v_res_328_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_328_, 0, _res.v0);
}
lean_dec(v_a_326_);
lean_dec(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_e_323_);
return v_res_328_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f(lean_object* v_e_329_, lean_object* v_a_330_, lean_object* v_a_331_, lean_object* v_a_332_, lean_object* v_a_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_){
_start:
{
if (lean_obj_tag(v_e_329_) == 3)
{
lean_object* v_declName_347_; lean_object* v_args_348_; lean_object* v___x_349_; lean_object* v___x_418_; uint8_t v___x_419_; 
v_declName_347_ = lean_ctor_get(v_e_329_, 0);
v_args_348_ = lean_ctor_get(v_e_329_, 2);
v___x_349_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0));
v___x_418_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5));
v___x_419_ = lean_name_eq(v_declName_347_, v___x_418_);
if (v___x_419_ == 0)
{
lean_object* v___x_420_; uint8_t v___x_421_; 
v___x_420_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7));
v___x_421_ = lean_name_eq(v_declName_347_, v___x_420_);
if (v___x_421_ == 0)
{
lean_object* v___x_422_; uint8_t v_tag_423_; 
v___x_422_ = lean_box(0);
v_tag_423_ = 0;
struct lean_results_1 _res = {v___x_422_, v_tag_423_};
return _res;
}
else
{
goto v___jp_350_;
}
}
else
{
goto v___jp_350_;
}
v___jp_350_:
{
uint8_t v___x_351_; lean_object* v___y_352_; uint8_t v___y_353_; 
v___x_351_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_333_);
v___y_352_ = _res.v0;
v___y_353_ = _res.v1;
}
if (v___y_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_354_ = lean_obj_tag_nat(v___y_352_);
lean_dec(v___y_352_);
v___x_355_ = lean_unsigned_to_nat(1u);
v___x_356_ = lean_nat_dec_eq(v___x_354_, v___x_355_);
if (v___x_356_ == 0)
{
lean_object* v___x_357_; uint8_t v_tag_358_; 
v___x_357_ = lean_box(0);
v_tag_358_ = 0;
struct lean_results_1 _res = {v___x_357_, v_tag_358_};
return _res;
}
else
{
lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; 
v___x_359_ = lean_array_get_size(v_args_348_);
v___x_360_ = lean_unsigned_to_nat(2u);
v___x_361_ = lean_nat_dec_eq(v___x_359_, v___x_360_);
if (v___x_361_ == 0)
{
goto v___jp_344_;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; 
v___x_362_ = lean_unsigned_to_nat(0u);
v___x_363_ = lean_array_fget_borrowed(v_args_348_, v___x_362_);
if (lean_obj_tag(v___x_363_) == 1)
{
lean_object* v_fvarId_364_; lean_object* v___x_365_; uint8_t v___x_366_; lean_object* v___y_367_; uint8_t v___y_368_; 
v_fvarId_364_ = lean_ctor_get(v___x_363_, 0);
v___x_365_ = lean_array_fget_borrowed(v_args_348_, v___x_355_);
v___x_366_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_366_, v_fvarId_364_, v_a_334_);
v___y_367_ = _res.v0;
v___y_368_ = _res.v1;
}
if (v___y_368_ == 0)
{
if (lean_obj_tag(v___y_367_) == 1)
{
lean_object* v_val_369_; 
v_val_369_ = lean_ctor_get(v___y_367_, 0);
lean_inc(v_val_369_);
lean_dec_ref_known(v___y_367_, 1);
if (lean_obj_tag(v_val_369_) == 3)
{
lean_object* v_declName_370_; 
v_declName_370_ = lean_ctor_get(v_val_369_, 0);
lean_inc(v_declName_370_);
if (lean_obj_tag(v_declName_370_) == 1)
{
lean_object* v_pre_371_; 
v_pre_371_ = lean_ctor_get(v_declName_370_, 0);
lean_inc(v_pre_371_);
if (lean_obj_tag(v_pre_371_) == 1)
{
lean_object* v_pre_372_; 
v_pre_372_ = lean_ctor_get(v_pre_371_, 0);
if (lean_obj_tag(v_pre_372_) == 0)
{
lean_object* v_args_373_; lean_object* v___x_375_; uint8_t v_isShared_376_; uint8_t v_isSharedCheck_414_; 
v_args_373_ = lean_ctor_get(v_val_369_, 2);
v_isSharedCheck_414_ = !lean_is_exclusive(v_val_369_);
if (v_isSharedCheck_414_ == 0)
{
lean_object* v_unused_415_; lean_object* v_unused_416_; 
v_unused_415_ = lean_ctor_get(v_val_369_, 1);
lean_dec(v_unused_415_);
v_unused_416_ = lean_ctor_get(v_val_369_, 0);
lean_dec(v_unused_416_);
v___x_375_ = v_val_369_;
v_isShared_376_ = v_isSharedCheck_414_;
goto v_resetjp_374_;
}
else
{
lean_inc(v_args_373_);
lean_dec(v_val_369_);
v___x_375_ = lean_box(0);
v_isShared_376_ = v_isSharedCheck_414_;
goto v_resetjp_374_;
}
v_resetjp_374_:
{
lean_object* v_str_377_; lean_object* v_str_378_; uint8_t v___x_379_; 
v_str_377_ = lean_ctor_get(v_declName_370_, 1);
lean_inc_ref(v_str_377_);
lean_dec_ref_known(v_declName_370_, 2);
v_str_378_ = lean_ctor_get(v_pre_371_, 1);
lean_inc_ref(v_str_378_);
lean_dec_ref_known(v_pre_371_, 2);
v___x_379_ = lean_string_dec_eq(v_str_378_, v___x_349_);
lean_dec_ref(v_str_378_);
if (v___x_379_ == 0)
{
lean_dec_ref(v_str_377_);
lean_del_object(v___x_375_);
lean_dec_ref(v_args_373_);
goto v___jp_341_;
}
else
{
lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_380_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1));
v___x_381_ = lean_string_dec_eq(v_str_377_, v___x_380_);
lean_dec_ref(v_str_377_);
if (v___x_381_ == 0)
{
lean_del_object(v___x_375_);
lean_dec_ref(v_args_373_);
goto v___jp_341_;
}
else
{
lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_382_ = lean_array_get_size(v_args_373_);
v___x_383_ = lean_nat_dec_eq(v___x_382_, v___x_360_);
if (v___x_383_ == 0)
{
lean_del_object(v___x_375_);
lean_dec_ref(v_args_373_);
goto v___jp_341_;
}
else
{
lean_object* v___x_384_; 
v___x_384_ = lean_array_fget_borrowed(v_args_373_, v___x_355_);
if (lean_obj_tag(v___x_384_) == 1)
{
lean_object* v_fvarId_385_; lean_object* v___x_386_; lean_object* v___y_387_; uint8_t v___y_388_; 
v_fvarId_385_ = lean_ctor_get(v___x_384_, 0);
lean_inc(v_fvarId_385_);
v___x_386_ = lean_array_fget(v_args_373_, v___x_362_);
lean_dec_ref(v_args_373_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_366_, v_fvarId_385_, v_a_334_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
lean_dec(v_fvarId_385_);
if (v___y_388_ == 0)
{
if (lean_obj_tag(v___y_387_) == 1)
{
lean_object* v_val_389_; lean_object* v___x_391_; uint8_t v_isShared_392_; uint8_t v_isSharedCheck_413_; 
v_val_389_ = lean_ctor_get(v___y_387_, 0);
v_isSharedCheck_413_ = !lean_is_exclusive(v___y_387_);
if (v_isSharedCheck_413_ == 0)
{
v___x_391_ = v___y_387_;
v_isShared_392_ = v_isSharedCheck_413_;
goto v_resetjp_390_;
}
else
{
lean_inc(v_val_389_);
lean_dec(v___y_387_);
v___x_391_ = lean_box(0);
v_isShared_392_ = v_isSharedCheck_413_;
goto v_resetjp_390_;
}
v_resetjp_390_:
{
if (lean_obj_tag(v_val_389_) == 0)
{
lean_object* v_value_393_; 
v_value_393_ = lean_ctor_get(v_val_389_, 0);
lean_inc_ref(v_value_393_);
lean_dec_ref_known(v_val_389_, 1);
if (lean_ptr_tag(v_value_393_) == 0)
{
lean_object* v_val_394_; uint8_t v___x_395_; 
v_val_394_ = lean_ctor_get(v_value_393_, 0);
lean_inc(v_val_394_);
lean_dec_ref_known(v_value_393_, 1);
v___x_395_ = lean_nat_dec_eq(v_val_394_, v___x_355_);
lean_dec(v_val_394_);
if (v___x_395_ == 0)
{
lean_del_object(v___x_391_);
lean_dec(v___x_386_);
lean_del_object(v___x_375_);
goto v___jp_338_;
}
else
{
lean_object* v___x_396_; lean_object* v_env_397_; lean_object* v___x_398_; uint8_t v___x_399_; 
v___x_396_ = lean_st_ref_get(v_a_336_);
v_env_397_ = lean_ctor_get(v___x_396_, 0);
lean_inc_ref(v_env_397_);
lean_dec(v___x_396_);
v___x_398_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3));
v___x_399_ = l_Lean_Environment_contains(v_env_397_, v___x_398_, v___x_351_);
lean_dec_ref(v_env_397_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; uint8_t v_tag_401_; 
lean_del_object(v___x_391_);
lean_dec(v___x_386_);
lean_del_object(v___x_375_);
v___x_400_ = lean_box(0);
v_tag_401_ = 0;
struct lean_results_1 _res = {v___x_400_, v_tag_401_};
return _res;
}
else
{
lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_407_; 
v___x_402_ = lean_box(0);
v___x_403_ = lean_mk_empty_array_with_capacity(v___x_360_);
v___x_404_ = lean_array_push(v___x_403_, v___x_386_);
lean_inc(v___x_365_);
v___x_405_ = lean_array_push(v___x_404_, v___x_365_);
if (v_isShared_376_ == 0)
{
lean_ctor_set(v___x_375_, 2, v___x_405_);
lean_ctor_set(v___x_375_, 1, v___x_402_);
lean_ctor_set(v___x_375_, 0, v___x_398_);
v___x_407_ = v___x_375_;
goto v_reusejp_406_;
}
else
{
lean_object* v_reuseFailAlloc_412_; 
v_reuseFailAlloc_412_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_412_, 0, v___x_398_);
lean_ctor_set(v_reuseFailAlloc_412_, 1, v___x_402_);
lean_ctor_set(v_reuseFailAlloc_412_, 2, v___x_405_);
v___x_407_ = v_reuseFailAlloc_412_;
goto v_reusejp_406_;
}
v_reusejp_406_:
{
lean_object* v___x_409_; 
if (v_isShared_392_ == 0)
{
lean_ctor_set(v___x_391_, 0, v___x_407_);
v___x_409_ = v___x_391_;
goto v_reusejp_408_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_407_);
v___x_409_ = v_reuseFailAlloc_411_;
goto v_reusejp_408_;
}
v_reusejp_408_:
{
uint8_t v_tag_410_; 
v_tag_410_ = 0;
struct lean_results_1 _res = {v___x_409_, v_tag_410_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_value_393_);
lean_del_object(v___x_391_);
lean_dec(v___x_386_);
lean_del_object(v___x_375_);
goto v___jp_338_;
}
}
else
{
lean_del_object(v___x_391_);
lean_dec(v_val_389_);
lean_dec(v___x_386_);
lean_del_object(v___x_375_);
goto v___jp_338_;
}
}
}
else
{
lean_dec(v___y_387_);
lean_dec(v___x_386_);
lean_del_object(v___x_375_);
goto v___jp_338_;
}
}
else
{
lean_dec(v___x_386_);
lean_del_object(v___x_375_);
struct lean_results_1 _res = {v___y_387_, v___y_388_};
return _res;
}
}
else
{
lean_del_object(v___x_375_);
lean_dec_ref(v_args_373_);
goto v___jp_341_;
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_371_, 2);
lean_dec_ref_known(v_declName_370_, 2);
lean_dec_ref_known(v_val_369_, 3);
goto v___jp_341_;
}
}
else
{
lean_dec_ref_known(v_declName_370_, 2);
lean_dec(v_pre_371_);
lean_dec_ref_known(v_val_369_, 3);
goto v___jp_341_;
}
}
else
{
lean_dec_ref_known(v_val_369_, 3);
lean_dec(v_declName_370_);
goto v___jp_341_;
}
}
else
{
lean_dec(v_val_369_);
goto v___jp_341_;
}
}
else
{
lean_dec(v___y_367_);
goto v___jp_341_;
}
}
else
{
struct lean_results_1 _res = {v___y_367_, v___y_368_};
return _res;
}
}
else
{
goto v___jp_344_;
}
}
}
}
else
{
uint8_t v_tag_417_; 
v_tag_417_ = 1;
struct lean_results_1 _res = {v___y_352_, v_tag_417_};
return _res;
}
}
}
else
{
lean_object* v___x_424_; uint8_t v_tag_425_; 
v___x_424_ = lean_box(0);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_424_, v_tag_425_};
return _res;
}
v___jp_338_:
{
lean_object* v___x_339_; uint8_t v_tag_340_; 
v___x_339_ = lean_box(0);
v_tag_340_ = 0;
struct lean_results_1 _res = {v___x_339_, v_tag_340_};
return _res;
}
v___jp_341_:
{
lean_object* v___x_342_; uint8_t v_tag_343_; 
v___x_342_ = lean_box(0);
v_tag_343_ = 0;
struct lean_results_1 _res = {v___x_342_, v_tag_343_};
return _res;
}
v___jp_344_:
{
lean_object* v___x_345_; uint8_t v_tag_346_; 
v___x_345_ = lean_box(0);
v_tag_346_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_346_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___boxed(lean_object* v_e_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_){
_start:
{
lean_object* v_res_435_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f(v_e_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_);
v_res_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_435_, 0, _res.v0);
}
lean_dec(v_a_433_);
lean_dec_ref(v_a_432_);
lean_dec(v_a_431_);
lean_dec_ref(v_a_430_);
lean_dec_ref(v_a_429_);
lean_dec(v_a_428_);
lean_dec_ref(v_a_427_);
lean_dec(v_e_426_);
return v_res_435_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(lean_object* v_e_436_, lean_object* v_a_437_, lean_object* v_a_438_){
_start:
{
lean_object* v_config_440_; uint8_t v_implementedBy_441_; 
v_config_440_ = lean_ctor_get(v_a_437_, 1);
v_implementedBy_441_ = lean_ctor_get_uint8(v_config_440_, 2);
if (v_implementedBy_441_ == 0)
{
lean_object* v___x_442_; uint8_t v_tag_443_; 
lean_dec(v_e_436_);
v___x_442_ = lean_box(0);
v_tag_443_ = 0;
struct lean_results_1 _res = {v___x_442_, v_tag_443_};
return _res;
}
else
{
if (lean_obj_tag(v_e_436_) == 3)
{
lean_object* v_declName_444_; lean_object* v_us_445_; lean_object* v_args_446_; lean_object* v___x_448_; uint8_t v_isShared_449_; uint8_t v_isSharedCheck_467_; 
v_declName_444_ = lean_ctor_get(v_e_436_, 0);
v_us_445_ = lean_ctor_get(v_e_436_, 1);
v_args_446_ = lean_ctor_get(v_e_436_, 2);
v_isSharedCheck_467_ = !lean_is_exclusive(v_e_436_);
if (v_isSharedCheck_467_ == 0)
{
v___x_448_ = v_e_436_;
v_isShared_449_ = v_isSharedCheck_467_;
goto v_resetjp_447_;
}
else
{
lean_inc(v_args_446_);
lean_inc(v_us_445_);
lean_inc(v_declName_444_);
lean_dec(v_e_436_);
v___x_448_ = lean_box(0);
v_isShared_449_ = v_isSharedCheck_467_;
goto v_resetjp_447_;
}
v_resetjp_447_:
{
lean_object* v___x_450_; lean_object* v_env_451_; lean_object* v___x_452_; 
v___x_450_ = lean_st_ref_get(v_a_438_);
v_env_451_ = lean_ctor_get(v___x_450_, 0);
lean_inc_ref(v_env_451_);
lean_dec(v___x_450_);
v___x_452_ = l_Lean_Compiler_getImplementedBy_x3f(v_env_451_, v_declName_444_);
lean_dec_ref(v_env_451_);
if (lean_obj_tag(v___x_452_) == 1)
{
lean_object* v_val_453_; lean_object* v___x_455_; uint8_t v_isShared_456_; uint8_t v_isSharedCheck_464_; 
v_val_453_ = lean_ctor_get(v___x_452_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v___x_452_);
if (v_isSharedCheck_464_ == 0)
{
v___x_455_ = v___x_452_;
v_isShared_456_ = v_isSharedCheck_464_;
goto v_resetjp_454_;
}
else
{
lean_inc(v_val_453_);
lean_dec(v___x_452_);
v___x_455_ = lean_box(0);
v_isShared_456_ = v_isSharedCheck_464_;
goto v_resetjp_454_;
}
v_resetjp_454_:
{
lean_object* v___x_458_; 
if (v_isShared_449_ == 0)
{
lean_ctor_set(v___x_448_, 0, v_val_453_);
v___x_458_ = v___x_448_;
goto v_reusejp_457_;
}
else
{
lean_object* v_reuseFailAlloc_463_; 
v_reuseFailAlloc_463_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_463_, 0, v_val_453_);
lean_ctor_set(v_reuseFailAlloc_463_, 1, v_us_445_);
lean_ctor_set(v_reuseFailAlloc_463_, 2, v_args_446_);
v___x_458_ = v_reuseFailAlloc_463_;
goto v_reusejp_457_;
}
v_reusejp_457_:
{
lean_object* v___x_460_; 
if (v_isShared_456_ == 0)
{
lean_ctor_set(v___x_455_, 0, v___x_458_);
v___x_460_ = v___x_455_;
goto v_reusejp_459_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v___x_458_);
v___x_460_ = v_reuseFailAlloc_462_;
goto v_reusejp_459_;
}
v_reusejp_459_:
{
uint8_t v_tag_461_; 
v_tag_461_ = 0;
struct lean_results_1 _res = {v___x_460_, v_tag_461_};
return _res;
}
}
}
}
else
{
lean_object* v___x_465_; uint8_t v_tag_466_; 
lean_dec(v___x_452_);
lean_del_object(v___x_448_);
lean_dec_ref(v_args_446_);
lean_dec(v_us_445_);
v___x_465_ = lean_box(0);
v_tag_466_ = 0;
struct lean_results_1 _res = {v___x_465_, v_tag_466_};
return _res;
}
}
}
else
{
lean_object* v___x_468_; uint8_t v_tag_469_; 
lean_dec(v_e_436_);
v___x_468_ = lean_box(0);
v_tag_469_ = 0;
struct lean_results_1 _res = {v___x_468_, v_tag_469_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg___boxed(lean_object* v_e_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_){
_start:
{
lean_object* v_res_474_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_470_, v_a_471_, v_a_472_);
v_res_474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_474_, 0, _res.v0);
}
lean_dec(v_a_472_);
lean_dec_ref(v_a_471_);
return v_res_474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f(lean_object* v_e_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_475_, v_a_476_, v_a_482_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___boxed(lean_object* v_e_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_){
_start:
{
lean_object* v_res_495_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f(v_e_486_, v_a_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_);
v_res_495_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_495_, 0, _res.v0);
}
lean_dec(v_a_493_);
lean_dec_ref(v_a_492_);
lean_dec(v_a_491_);
lean_dec_ref(v_a_490_);
lean_dec_ref(v_a_489_);
lean_dec(v_a_488_);
lean_dec_ref(v_a_487_);
return v_res_495_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(lean_object* v_e_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_){
_start:
{
switch(lean_obj_tag(v_e_496_))
{
case 2:
{
lean_object* v___y_504_; uint8_t v___y_505_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpProj_x3f___redArg(v_e_496_, v_a_498_, v_a_500_, v_a_502_);
v___y_504_ = _res.v0;
v___y_505_ = _res.v1;
}
lean_dec_ref_known(v_e_496_, 3);
struct lean_results_1 _res = {v___y_504_, v___y_505_};
return _res;
}
case 3:
{
lean_object* v_declName_506_; lean_object* v_args_507_; lean_object* v___y_508_; uint8_t v___y_509_; 
v_declName_506_ = lean_ctor_get(v_e_496_, 0);
v_args_507_ = lean_ctor_get(v_e_496_, 2);
lean_inc_ref(v_e_496_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpCtorDiscr_x3f___redArg(v_e_496_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_);
v___y_508_ = _res.v0;
v___y_509_ = _res.v1;
}
if (v___y_509_ == 0)
{
if (!lean_is_scalar(v___y_508_))
{
lean_dec_ref_known(v_e_496_, 3);
struct lean_results_1 _res = {v___y_508_, v___y_509_};
return _res;
}
else
{
lean_object* v___x_510_; lean_object* v___x_609_; uint8_t v___x_610_; 
v___x_510_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__0));
v___x_609_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__5));
v___x_610_ = lean_name_eq(v_declName_506_, v___x_609_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; uint8_t v___x_612_; 
v___x_611_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__7));
v___x_612_ = lean_name_eq(v_declName_506_, v___x_611_);
if (v___x_612_ == 0)
{
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
goto v___jp_511_;
}
}
else
{
goto v___jp_511_;
}
v___jp_511_:
{
uint8_t v___x_512_; lean_object* v___y_513_; uint8_t v___y_514_; 
v___x_512_ = 1;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_getPhase___redArg(v_a_499_);
v___y_513_ = _res.v0;
v___y_514_ = _res.v1;
}
if (v___y_514_ == 0)
{
lean_object* v___x_515_; lean_object* v___x_516_; uint8_t v___x_517_; 
v___x_515_ = lean_obj_tag_nat(v___y_513_);
lean_dec(v___y_513_);
v___x_516_ = lean_unsigned_to_nat(1u);
v___x_517_ = lean_nat_dec_eq(v___x_515_, v___x_516_);
if (v___x_517_ == 0)
{
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_520_ = lean_array_get_size(v_args_507_);
v___x_521_ = lean_unsigned_to_nat(2u);
v___x_522_ = lean_nat_dec_eq(v___x_520_, v___x_521_);
if (v___x_522_ == 0)
{
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_525_; lean_object* v___x_526_; 
v___x_525_ = lean_unsigned_to_nat(0u);
v___x_526_ = lean_array_fget_borrowed(v_args_507_, v___x_525_);
if (lean_obj_tag(v___x_526_) == 1)
{
lean_object* v_fvarId_527_; lean_object* v___x_528_; uint8_t v___x_529_; lean_object* v___y_530_; uint8_t v___y_531_; 
v_fvarId_527_ = lean_ctor_get(v___x_526_, 0);
v___x_528_ = lean_array_fget_borrowed(v_args_507_, v___x_516_);
v___x_529_ = 0;
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_529_, v_fvarId_527_, v_a_500_);
v___y_530_ = _res.v0;
v___y_531_ = _res.v1;
}
if (v___y_531_ == 0)
{
if (lean_obj_tag(v___y_530_) == 1)
{
lean_object* v_val_532_; 
v_val_532_ = lean_ctor_get(v___y_530_, 0);
lean_inc(v_val_532_);
lean_dec_ref_known(v___y_530_, 1);
if (lean_obj_tag(v_val_532_) == 3)
{
lean_object* v_declName_533_; 
v_declName_533_ = lean_ctor_get(v_val_532_, 0);
lean_inc(v_declName_533_);
if (lean_obj_tag(v_declName_533_) == 1)
{
lean_object* v_pre_534_; 
v_pre_534_ = lean_ctor_get(v_declName_533_, 0);
lean_inc(v_pre_534_);
if (lean_obj_tag(v_pre_534_) == 1)
{
lean_object* v_pre_535_; 
v_pre_535_ = lean_ctor_get(v_pre_534_, 0);
if (lean_obj_tag(v_pre_535_) == 0)
{
lean_object* v_args_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_593_; 
v_args_536_ = lean_ctor_get(v_val_532_, 2);
v_isSharedCheck_593_ = !lean_is_exclusive(v_val_532_);
if (v_isSharedCheck_593_ == 0)
{
lean_object* v_unused_594_; lean_object* v_unused_595_; 
v_unused_594_ = lean_ctor_get(v_val_532_, 1);
lean_dec(v_unused_594_);
v_unused_595_ = lean_ctor_get(v_val_532_, 0);
lean_dec(v_unused_595_);
v___x_538_ = v_val_532_;
v_isShared_539_ = v_isSharedCheck_593_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_args_536_);
lean_dec(v_val_532_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_593_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v_str_540_; lean_object* v_str_541_; uint8_t v___x_542_; 
v_str_540_ = lean_ctor_get(v_declName_533_, 1);
lean_inc_ref(v_str_540_);
lean_dec_ref_known(v_declName_533_, 2);
v_str_541_ = lean_ctor_get(v_pre_534_, 1);
lean_inc_ref(v_str_541_);
lean_dec_ref_known(v_pre_534_, 2);
v___x_542_ = lean_string_dec_eq(v_str_541_, v___x_510_);
lean_dec_ref(v_str_541_);
if (v___x_542_ == 0)
{
lean_dec_ref(v_str_540_);
lean_del_object(v___x_538_);
lean_dec_ref(v_args_536_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_545_; uint8_t v___x_546_; 
v___x_545_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__1));
v___x_546_ = lean_string_dec_eq(v_str_540_, v___x_545_);
lean_dec_ref(v_str_540_);
if (v___x_546_ == 0)
{
lean_del_object(v___x_538_);
lean_dec_ref(v_args_536_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_549_; uint8_t v___x_550_; 
v___x_549_ = lean_array_get_size(v_args_536_);
v___x_550_ = lean_nat_dec_eq(v___x_549_, v___x_521_);
if (v___x_550_ == 0)
{
lean_del_object(v___x_538_);
lean_dec_ref(v_args_536_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_553_; 
v___x_553_ = lean_array_fget_borrowed(v_args_536_, v___x_516_);
if (lean_obj_tag(v___x_553_) == 1)
{
lean_object* v_fvarId_554_; lean_object* v___x_555_; lean_object* v___y_556_; uint8_t v___y_557_; 
v_fvarId_554_ = lean_ctor_get(v___x_553_, 0);
lean_inc(v_fvarId_554_);
v___x_555_ = lean_array_fget(v_args_536_, v___x_525_);
lean_dec_ref(v_args_536_);
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_findLetValue_x3f___redArg(v___x_529_, v_fvarId_554_, v_a_500_);
v___y_556_ = _res.v0;
v___y_557_ = _res.v1;
}
lean_dec(v_fvarId_554_);
if (v___y_557_ == 0)
{
if (lean_obj_tag(v___y_556_) == 1)
{
lean_object* v_val_558_; lean_object* v___x_560_; uint8_t v_isShared_561_; uint8_t v_isSharedCheck_588_; 
v_val_558_ = lean_ctor_get(v___y_556_, 0);
v_isSharedCheck_588_ = !lean_is_exclusive(v___y_556_);
if (v_isSharedCheck_588_ == 0)
{
v___x_560_ = v___y_556_;
v_isShared_561_ = v_isSharedCheck_588_;
goto v_resetjp_559_;
}
else
{
lean_inc(v_val_558_);
lean_dec(v___y_556_);
v___x_560_ = lean_box(0);
v_isShared_561_ = v_isSharedCheck_588_;
goto v_resetjp_559_;
}
v_resetjp_559_:
{
if (lean_obj_tag(v_val_558_) == 0)
{
lean_object* v_value_562_; 
v_value_562_ = lean_ctor_get(v_val_558_, 0);
lean_inc_ref(v_value_562_);
lean_dec_ref_known(v_val_558_, 1);
if (lean_ptr_tag(v_value_562_) == 0)
{
lean_object* v_val_563_; uint8_t v___x_564_; 
v_val_563_ = lean_ctor_get(v_value_562_, 0);
lean_inc(v_val_563_);
lean_dec_ref_known(v_value_562_, 1);
v___x_564_ = lean_nat_dec_eq(v_val_563_, v___x_516_);
lean_dec(v_val_563_);
if (v___x_564_ == 0)
{
lean_del_object(v___x_560_);
lean_dec(v___x_555_);
lean_del_object(v___x_538_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_567_; lean_object* v_env_568_; lean_object* v___x_569_; uint8_t v___x_570_; 
v___x_567_ = lean_st_ref_get(v_a_502_);
v_env_568_ = lean_ctor_get(v___x_567_, 0);
lean_inc_ref(v_env_568_);
lean_dec(v___x_567_);
v___x_569_ = ((lean_object*)(l_Lean_Compiler_LCNF_Simp_simpNatSuccLe_x3f___redArg___closed__3));
v___x_570_ = l_Lean_Environment_contains(v_env_568_, v___x_569_, v___x_512_);
lean_dec_ref(v_env_568_);
if (v___x_570_ == 0)
{
lean_del_object(v___x_560_);
lean_dec(v___x_555_);
lean_del_object(v___x_538_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
else
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_578_; 
lean_inc(v___x_528_);
lean_dec_ref_known(v_e_496_, 3);
v___x_573_ = lean_box(0);
v___x_574_ = lean_mk_empty_array_with_capacity(v___x_521_);
v___x_575_ = lean_array_push(v___x_574_, v___x_555_);
v___x_576_ = lean_array_push(v___x_575_, v___x_528_);
if (v_isShared_539_ == 0)
{
lean_ctor_set(v___x_538_, 2, v___x_576_);
lean_ctor_set(v___x_538_, 1, v___x_573_);
lean_ctor_set(v___x_538_, 0, v___x_569_);
v___x_578_ = v___x_538_;
goto v_reusejp_577_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(3, 3, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v___x_569_);
lean_ctor_set(v_reuseFailAlloc_583_, 1, v___x_573_);
lean_ctor_set(v_reuseFailAlloc_583_, 2, v___x_576_);
v___x_578_ = v_reuseFailAlloc_583_;
goto v_reusejp_577_;
}
v_reusejp_577_:
{
lean_object* v___x_580_; 
if (v_isShared_561_ == 0)
{
lean_ctor_set(v___x_560_, 0, v___x_578_);
v___x_580_ = v___x_560_;
goto v_reusejp_579_;
}
else
{
lean_object* v_reuseFailAlloc_582_; 
v_reuseFailAlloc_582_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_582_, 0, v___x_578_);
v___x_580_ = v_reuseFailAlloc_582_;
goto v_reusejp_579_;
}
v_reusejp_579_:
{
uint8_t v_tag_581_; 
v_tag_581_ = 0;
struct lean_results_1 _res = {v___x_580_, v_tag_581_};
return _res;
}
}
}
}
}
else
{
lean_dec_ref(v_value_562_);
lean_del_object(v___x_560_);
lean_dec(v___x_555_);
lean_del_object(v___x_538_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_del_object(v___x_560_);
lean_dec(v_val_558_);
lean_dec(v___x_555_);
lean_del_object(v___x_538_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
}
else
{
lean_dec(v___y_556_);
lean_dec(v___x_555_);
lean_del_object(v___x_538_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_dec(v___x_555_);
lean_del_object(v___x_538_);
lean_dec_ref_known(v_e_496_, 3);
struct lean_results_1 _res = {v___y_556_, v___y_557_};
return _res;
}
}
else
{
lean_del_object(v___x_538_);
lean_dec_ref(v_args_536_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
}
}
}
}
else
{
lean_dec_ref_known(v_pre_534_, 2);
lean_dec_ref_known(v_declName_533_, 2);
lean_dec_ref_known(v_val_532_, 3);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_dec(v_pre_534_);
lean_dec_ref_known(v_declName_533_, 2);
lean_dec_ref_known(v_val_532_, 3);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_dec_ref_known(v_val_532_, 3);
lean_dec(v_declName_533_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_dec(v_val_532_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_dec(v___y_530_);
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
else
{
lean_dec_ref_known(v_e_496_, 3);
struct lean_results_1 _res = {v___y_530_, v___y_531_};
return _res;
}
}
else
{
return l_Lean_Compiler_LCNF_Simp_applyImplementedBy_x3f___redArg(v_e_496_, v_a_497_, v_a_502_);
}
}
}
}
else
{
uint8_t v_tag_608_; 
lean_dec_ref_known(v_e_496_, 3);
v_tag_608_ = 1;
struct lean_results_1 _res = {v___y_513_, v_tag_608_};
return _res;
}
}
}
}
else
{
lean_dec_ref_known(v_e_496_, 3);
struct lean_results_1 _res = {v___y_508_, v___y_509_};
return _res;
}
}
case 4:
{
lean_object* v___y_615_; uint8_t v___y_616_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpAppApp_x3f___redArg(v_e_496_, v_a_500_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
lean_dec_ref_known(v_e_496_, 2);
struct lean_results_1 _res = {v___y_615_, v___y_616_};
return _res;
}
default: 
{
lean_object* v___x_617_; uint8_t v_tag_618_; 
lean_dec(v_e_496_);
v___x_617_ = lean_box(0);
v_tag_618_ = 0;
struct lean_results_1 _res = {v___x_617_, v_tag_618_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg___boxed(lean_object* v_e_619_, lean_object* v_a_620_, lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v_a_623_, lean_object* v_a_624_, lean_object* v_a_625_, lean_object* v_a_626_){
_start:
{
lean_object* v_res_627_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(v_e_619_, v_a_620_, v_a_621_, v_a_622_, v_a_623_, v_a_624_, v_a_625_);
v_res_627_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_627_, 0, _res.v0);
}
lean_dec(v_a_625_);
lean_dec_ref(v_a_624_);
lean_dec(v_a_623_);
lean_dec_ref(v_a_622_);
lean_dec_ref(v_a_621_);
lean_dec_ref(v_a_620_);
return v_res_627_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Compiler_LCNF_Simp_simpValue_x3f(lean_object* v_e_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_){
_start:
{
return l_Lean_Compiler_LCNF_Simp_simpValue_x3f___redArg(v_e_628_, v_a_629_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_);
}
}
LEAN_EXPORT lean_object* l_Lean_Compiler_LCNF_Simp_simpValue_x3f___boxed(lean_object* v_e_639_, lean_object* v_a_640_, lean_object* v_a_641_, lean_object* v_a_642_, lean_object* v_a_643_, lean_object* v_a_644_, lean_object* v_a_645_, lean_object* v_a_646_, lean_object* v_a_647_){
_start:
{
lean_object* v_res_648_; 
{
struct lean_results_1 _res = l_Lean_Compiler_LCNF_Simp_simpValue_x3f(v_e_639_, v_a_640_, v_a_641_, v_a_642_, v_a_643_, v_a_644_, v_a_645_, v_a_646_);
v_res_648_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_648_, 0, _res.v0);
}
lean_dec(v_a_646_);
lean_dec_ref(v_a_645_);
lean_dec(v_a_644_);
lean_dec_ref(v_a_643_);
lean_dec_ref(v_a_642_);
lean_dec(v_a_641_);
lean_dec_ref(v_a_640_);
return v_res_648_;
}
}
lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpM(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Compiler_LCNF_Simp_SimpValue(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Compiler_LCNF_Simp_SimpM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Compiler_LCNF_Simp_SimpValue(builtin);
}
#ifdef __cplusplus
}
#endif
