// Lean compiler output
// Module: Init.Omega.IntList
// Imports: public import Init.Data.Int.DivMod.Bootstrap public import Init.Data.Nat.Gcd import Init.Data.Int.Lemmas import Init.Data.Int.Order import Init.Data.Nat.Dvd import Init.PropLemmas import Init.RCases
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
lean_object* lean_int_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* l_Int_bmod(lean_object*, lean_object*);
lean_object* l_List_mapTR_loop___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* l_List_get_x3fInternal___redArg(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* lean_nat_gcd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWithAll_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWithAll_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWith_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWith_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__instDecidableEqList_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__instDecidableEqList_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Omega_IntList_get___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Omega_IntList_get___closed__0;
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_set(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_set___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_leading(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_leading___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_add(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Omega_IntList_instAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Omega_IntList_add, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Omega_IntList_instAdd___closed__0 = (const lean_object*)&l_Lean_Omega_IntList_instAdd___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Omega_IntList_instAdd = (const lean_object*)&l_Lean_Omega_IntList_instAdd___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_mulImpl(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_mulImpl___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_mulImpl_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_mulImpl_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Omega_IntList_instMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Omega_IntList_mulImpl___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Omega_IntList_instMul___closed__0 = (const lean_object*)&l_Lean_Omega_IntList_instMul___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Omega_IntList_instMul = (const lean_object*)&l_Lean_Omega_IntList_instMul___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_neg_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_neg(lean_object*);
static const lean_closure_object l_Lean_Omega_IntList_instNeg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Omega_IntList_neg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Omega_IntList_instNeg___closed__0 = (const lean_object*)&l_Lean_Omega_IntList_instNeg___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Omega_IntList_instNeg = (const lean_object*)&l_Lean_Omega_IntList_instNeg___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sub(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Omega_IntList_instSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Omega_IntList_sub, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Omega_IntList_instSub___closed__0 = (const lean_object*)&l_Lean_Omega_IntList_instSub___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Omega_IntList_instSub = (const lean_object*)&l_Lean_Omega_IntList_instSub___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_smul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_smul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_instHMulInt___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_instHMulInt___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Omega_IntList_instHMulInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Omega_IntList_instHMulInt___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Omega_IntList_instHMulInt___closed__0 = (const lean_object*)&l_Lean_Omega_IntList_instHMulInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Omega_IntList_instHMulInt = (const lean_object*)&l_Lean_Omega_IntList_instHMulInt___closed__0_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_combo(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_combo___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sumImpl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sumImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_sumImpl_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_sumImpl_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_dot(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_dot___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sdiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sdiv___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_gcdImpl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_gcdImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod__dot__sub__dot__bmod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWithAll_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_x_2_, lean_object* v_h__1_3_, lean_object* v_h__2_4_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
if (lean_obj_tag(v_x_2_) == 0)
{
lean_object* v___x_5_; lean_object* v___x_6_; 
lean_dec(v_h__2_4_);
v___x_5_ = lean_box(0);
v___x_6_ = lean_apply_1(v_h__1_3_, v___x_5_);
return v___x_6_;
}
else
{
lean_object* v___x_7_; 
lean_dec(v_h__1_3_);
v___x_7_ = lean_apply_3(v_h__2_4_, v_x_1_, v_x_2_, lean_box(0));
return v___x_7_;
}
}
else
{
lean_object* v___x_8_; 
lean_dec(v_h__1_3_);
v___x_8_ = lean_apply_3(v_h__2_4_, v_x_1_, v_x_2_, lean_box(0));
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWithAll_match__1_splitter(lean_object* v_00_u03b1_9_, lean_object* v_00_u03b2_10_, lean_object* v_motive_11_, lean_object* v_x_12_, lean_object* v_x_13_, lean_object* v_h__1_14_, lean_object* v_h__2_15_){
_start:
{
if (lean_obj_tag(v_x_12_) == 0)
{
if (lean_obj_tag(v_x_13_) == 0)
{
lean_object* v___x_16_; lean_object* v___x_17_; 
lean_dec(v_h__2_15_);
v___x_16_ = lean_box(0);
v___x_17_ = lean_apply_1(v_h__1_14_, v___x_16_);
return v___x_17_;
}
else
{
lean_object* v___x_18_; 
lean_dec(v_h__1_14_);
v___x_18_ = lean_apply_3(v_h__2_15_, v_x_12_, v_x_13_, lean_box(0));
return v___x_18_;
}
}
else
{
lean_object* v___x_19_; 
lean_dec(v_h__1_14_);
v___x_19_ = lean_apply_3(v_h__2_15_, v_x_12_, v_x_13_, lean_box(0));
return v___x_19_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWith_match__1_splitter___redArg(lean_object* v_x_20_, lean_object* v_x_21_, lean_object* v_h__1_22_, lean_object* v_h__2_23_){
_start:
{
if (lean_obj_tag(v_x_20_) == 0)
{
lean_object* v___x_24_; 
lean_dec(v_h__1_22_);
v___x_24_ = lean_apply_3(v_h__2_23_, v_x_20_, v_x_21_, lean_box(0));
return v___x_24_;
}
else
{
if (lean_obj_tag(v_x_21_) == 0)
{
lean_object* v___x_25_; 
lean_dec(v_h__1_22_);
v___x_25_ = lean_apply_3(v_h__2_23_, v_x_20_, v_x_21_, lean_box(0));
return v___x_25_;
}
else
{
lean_object* v_val_26_; lean_object* v_val_27_; lean_object* v___x_28_; 
lean_dec(v_h__2_23_);
v_val_26_ = lean_ctor_get(v_x_20_, 0);
lean_inc(v_val_26_);
lean_dec_ref_known(v_x_20_, 1);
v_val_27_ = lean_ctor_get(v_x_21_, 0);
lean_inc(v_val_27_);
lean_dec_ref_known(v_x_21_, 1);
v___x_28_ = lean_apply_2(v_h__1_22_, v_val_26_, v_val_27_);
return v___x_28_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__List_getElem_x3f__zipWith_match__1_splitter(lean_object* v_00_u03b1_29_, lean_object* v_00_u03b2_30_, lean_object* v_motive_31_, lean_object* v_x_32_, lean_object* v_x_33_, lean_object* v_h__1_34_, lean_object* v_h__2_35_){
_start:
{
if (lean_obj_tag(v_x_32_) == 0)
{
lean_object* v___x_36_; 
lean_dec(v_h__1_34_);
v___x_36_ = lean_apply_3(v_h__2_35_, v_x_32_, v_x_33_, lean_box(0));
return v___x_36_;
}
else
{
if (lean_obj_tag(v_x_33_) == 0)
{
lean_object* v___x_37_; 
lean_dec(v_h__1_34_);
v___x_37_ = lean_apply_3(v_h__2_35_, v_x_32_, v_x_33_, lean_box(0));
return v___x_37_;
}
else
{
lean_object* v_val_38_; lean_object* v_val_39_; lean_object* v___x_40_; 
lean_dec(v_h__2_35_);
v_val_38_ = lean_ctor_get(v_x_32_, 0);
lean_inc(v_val_38_);
lean_dec_ref_known(v_x_32_, 1);
v_val_39_ = lean_ctor_get(v_x_33_, 0);
lean_inc(v_val_39_);
lean_dec_ref_known(v_x_33_, 1);
v___x_40_ = lean_apply_2(v_h__1_34_, v_val_38_, v_val_39_);
return v___x_40_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__instDecidableEqList_match__1_splitter___redArg(lean_object* v_ys_41_, lean_object* v_h__1_42_, lean_object* v_h__2_43_){
_start:
{
if (lean_obj_tag(v_ys_41_) == 0)
{
lean_object* v___x_44_; lean_object* v___x_45_; 
lean_dec(v_h__2_43_);
v___x_44_ = lean_box(0);
v___x_45_ = lean_apply_1(v_h__1_42_, v___x_44_);
return v___x_45_;
}
else
{
lean_object* v_head_46_; lean_object* v_tail_47_; lean_object* v___x_48_; 
lean_dec(v_h__1_42_);
v_head_46_ = lean_ctor_get(v_ys_41_, 0);
lean_inc(v_head_46_);
v_tail_47_ = lean_ctor_get(v_ys_41_, 1);
lean_inc(v_tail_47_);
lean_dec_ref_known(v_ys_41_, 2);
v___x_48_ = lean_apply_2(v_h__2_43_, v_head_46_, v_tail_47_);
return v___x_48_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__instDecidableEqList_match__1_splitter(lean_object* v_00_u03b1_49_, lean_object* v_motive_50_, lean_object* v_ys_51_, lean_object* v_h__1_52_, lean_object* v_h__2_53_){
_start:
{
if (lean_obj_tag(v_ys_51_) == 0)
{
lean_object* v___x_54_; lean_object* v___x_55_; 
lean_dec(v_h__2_53_);
v___x_54_ = lean_box(0);
v___x_55_ = lean_apply_1(v_h__1_52_, v___x_54_);
return v___x_55_;
}
else
{
lean_object* v_head_56_; lean_object* v_tail_57_; lean_object* v___x_58_; 
lean_dec(v_h__1_52_);
v_head_56_ = lean_ctor_get(v_ys_51_, 0);
lean_inc(v_head_56_);
v_tail_57_ = lean_ctor_get(v_ys_51_, 1);
lean_inc(v_tail_57_);
lean_dec_ref_known(v_ys_51_, 2);
v___x_58_ = lean_apply_2(v_h__2_53_, v_head_56_, v_tail_57_);
return v___x_58_;
}
}
}
static lean_object* _init_l_Lean_Omega_IntList_get___closed__0(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = lean_unsigned_to_nat(0u);
v___x_60_ = lean_nat_to_int(v___x_59_);
return v___x_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_get(lean_object* v_xs_61_, lean_object* v_i_62_){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = l_List_get_x3fInternal___redArg(v_xs_61_, v_i_62_);
if (lean_obj_tag(v___x_63_) == 0)
{
lean_object* v___x_64_; 
v___x_64_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
return v___x_64_;
}
else
{
lean_object* v_val_65_; 
v_val_65_ = lean_ctor_get(v___x_63_, 0);
lean_inc(v_val_65_);
lean_dec_ref_known(v___x_63_, 1);
return v_val_65_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_get___boxed(lean_object* v_xs_66_, lean_object* v_i_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Lean_Omega_IntList_get(v_xs_66_, v_i_67_);
lean_dec(v_xs_66_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_set(lean_object* v_xs_69_, lean_object* v_i_70_, lean_object* v_y_71_){
_start:
{
if (lean_obj_tag(v_xs_69_) == 0)
{
lean_object* v_zero_72_; uint8_t v_isZero_73_; 
v_zero_72_ = lean_unsigned_to_nat(0u);
v_isZero_73_ = lean_nat_dec_eq(v_i_70_, v_zero_72_);
if (v_isZero_73_ == 1)
{
lean_object* v___x_74_; 
v___x_74_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_74_, 0, v_y_71_);
lean_ctor_set(v___x_74_, 1, v_xs_69_);
return v___x_74_;
}
else
{
lean_object* v_one_75_; lean_object* v_n_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; 
v_one_75_ = lean_unsigned_to_nat(1u);
v_n_76_ = lean_nat_sub(v_i_70_, v_one_75_);
v___x_77_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_78_ = l_Lean_Omega_IntList_set(v_xs_69_, v_n_76_, v_y_71_);
lean_dec(v_n_76_);
v___x_79_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_79_, 0, v___x_77_);
lean_ctor_set(v___x_79_, 1, v___x_78_);
return v___x_79_;
}
}
else
{
lean_object* v_head_80_; lean_object* v_tail_81_; lean_object* v___x_83_; uint8_t v_isShared_84_; uint8_t v_isSharedCheck_96_; 
v_head_80_ = lean_ctor_get(v_xs_69_, 0);
v_tail_81_ = lean_ctor_get(v_xs_69_, 1);
v_isSharedCheck_96_ = !lean_is_exclusive(v_xs_69_);
if (v_isSharedCheck_96_ == 0)
{
v___x_83_ = v_xs_69_;
v_isShared_84_ = v_isSharedCheck_96_;
goto v_resetjp_82_;
}
else
{
lean_inc(v_tail_81_);
lean_inc(v_head_80_);
lean_dec(v_xs_69_);
v___x_83_ = lean_box(0);
v_isShared_84_ = v_isSharedCheck_96_;
goto v_resetjp_82_;
}
v_resetjp_82_:
{
lean_object* v_zero_85_; uint8_t v_isZero_86_; 
v_zero_85_ = lean_unsigned_to_nat(0u);
v_isZero_86_ = lean_nat_dec_eq(v_i_70_, v_zero_85_);
if (v_isZero_86_ == 1)
{
lean_object* v___x_88_; 
lean_dec(v_head_80_);
if (v_isShared_84_ == 0)
{
lean_ctor_set(v___x_83_, 0, v_y_71_);
v___x_88_ = v___x_83_;
goto v_reusejp_87_;
}
else
{
lean_object* v_reuseFailAlloc_89_; 
v_reuseFailAlloc_89_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_89_, 0, v_y_71_);
lean_ctor_set(v_reuseFailAlloc_89_, 1, v_tail_81_);
v___x_88_ = v_reuseFailAlloc_89_;
goto v_reusejp_87_;
}
v_reusejp_87_:
{
return v___x_88_;
}
}
else
{
lean_object* v_one_90_; lean_object* v_n_91_; lean_object* v___x_92_; lean_object* v___x_94_; 
v_one_90_ = lean_unsigned_to_nat(1u);
v_n_91_ = lean_nat_sub(v_i_70_, v_one_90_);
v___x_92_ = l_Lean_Omega_IntList_set(v_tail_81_, v_n_91_, v_y_71_);
lean_dec(v_n_91_);
if (v_isShared_84_ == 0)
{
lean_ctor_set(v___x_83_, 1, v___x_92_);
v___x_94_ = v___x_83_;
goto v_reusejp_93_;
}
else
{
lean_object* v_reuseFailAlloc_95_; 
v_reuseFailAlloc_95_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_95_, 0, v_head_80_);
lean_ctor_set(v_reuseFailAlloc_95_, 1, v___x_92_);
v___x_94_ = v_reuseFailAlloc_95_;
goto v_reusejp_93_;
}
v_reusejp_93_:
{
return v___x_94_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_set___boxed(lean_object* v_xs_97_, lean_object* v_i_98_, lean_object* v_y_99_){
_start:
{
lean_object* v_res_100_; 
v_res_100_ = l_Lean_Omega_IntList_set(v_xs_97_, v_i_98_, v_y_99_);
lean_dec(v_i_98_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(lean_object* v_x_101_){
_start:
{
if (lean_obj_tag(v_x_101_) == 0)
{
lean_object* v___x_102_; 
v___x_102_ = lean_box(0);
return v___x_102_;
}
else
{
lean_object* v_head_103_; lean_object* v_tail_104_; lean_object* v___x_105_; uint8_t v___x_106_; 
v_head_103_ = lean_ctor_get(v_x_101_, 0);
v_tail_104_ = lean_ctor_get(v_x_101_, 1);
v___x_105_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_106_ = lean_int_dec_eq(v_head_103_, v___x_105_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; 
lean_inc(v_head_103_);
v___x_107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_107_, 0, v_head_103_);
return v___x_107_;
}
else
{
v_x_101_ = v_tail_104_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0___boxed(lean_object* v_x_109_){
_start:
{
lean_object* v_res_110_; 
v_res_110_ = l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(v_x_109_);
lean_dec(v_x_109_);
return v_res_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_leading(lean_object* v_xs_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(v_xs_111_);
if (lean_obj_tag(v___x_112_) == 0)
{
lean_object* v___x_113_; 
v___x_113_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
return v___x_113_;
}
else
{
lean_object* v_val_114_; 
v_val_114_ = lean_ctor_get(v___x_112_, 0);
lean_inc(v_val_114_);
lean_dec_ref_known(v___x_112_, 1);
return v_val_114_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_leading___boxed(lean_object* v_xs_115_){
_start:
{
lean_object* v_res_116_; 
v_res_116_ = l_Lean_Omega_IntList_leading(v_xs_115_);
lean_dec(v_xs_115_);
return v_res_116_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0_spec__1(lean_object* v_a_117_, lean_object* v_a_118_){
_start:
{
if (lean_obj_tag(v_a_117_) == 0)
{
lean_object* v___x_119_; 
v___x_119_ = l_List_reverse___redArg(v_a_118_);
return v___x_119_;
}
else
{
lean_object* v_head_120_; lean_object* v_tail_121_; lean_object* v___x_123_; uint8_t v_isShared_124_; uint8_t v_isSharedCheck_131_; 
v_head_120_ = lean_ctor_get(v_a_117_, 0);
v_tail_121_ = lean_ctor_get(v_a_117_, 1);
v_isSharedCheck_131_ = !lean_is_exclusive(v_a_117_);
if (v_isSharedCheck_131_ == 0)
{
v___x_123_ = v_a_117_;
v_isShared_124_ = v_isSharedCheck_131_;
goto v_resetjp_122_;
}
else
{
lean_inc(v_tail_121_);
lean_inc(v_head_120_);
lean_dec(v_a_117_);
v___x_123_ = lean_box(0);
v_isShared_124_ = v_isSharedCheck_131_;
goto v_resetjp_122_;
}
v_resetjp_122_:
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_128_; 
v___x_125_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_126_ = lean_int_add(v___x_125_, v_head_120_);
lean_dec(v_head_120_);
if (v_isShared_124_ == 0)
{
lean_ctor_set(v___x_123_, 1, v_a_118_);
lean_ctor_set(v___x_123_, 0, v___x_126_);
v___x_128_ = v___x_123_;
goto v_reusejp_127_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v___x_126_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v_a_118_);
v___x_128_ = v_reuseFailAlloc_130_;
goto v_reusejp_127_;
}
v_reusejp_127_:
{
v_a_117_ = v_tail_121_;
v_a_118_ = v___x_128_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0(lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
if (lean_obj_tag(v_a_132_) == 0)
{
lean_object* v___x_134_; 
v___x_134_ = l_List_reverse___redArg(v_a_133_);
return v___x_134_;
}
else
{
lean_object* v_head_135_; lean_object* v_tail_136_; lean_object* v___x_138_; uint8_t v_isShared_139_; uint8_t v_isSharedCheck_146_; 
v_head_135_ = lean_ctor_get(v_a_132_, 0);
v_tail_136_ = lean_ctor_get(v_a_132_, 1);
v_isSharedCheck_146_ = !lean_is_exclusive(v_a_132_);
if (v_isSharedCheck_146_ == 0)
{
v___x_138_ = v_a_132_;
v_isShared_139_ = v_isSharedCheck_146_;
goto v_resetjp_137_;
}
else
{
lean_inc(v_tail_136_);
lean_inc(v_head_135_);
lean_dec(v_a_132_);
v___x_138_ = lean_box(0);
v_isShared_139_ = v_isSharedCheck_146_;
goto v_resetjp_137_;
}
v_resetjp_137_:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_143_; 
v___x_140_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_141_ = lean_int_add(v___x_140_, v_head_135_);
lean_dec(v_head_135_);
if (v_isShared_139_ == 0)
{
lean_ctor_set(v___x_138_, 1, v_a_133_);
lean_ctor_set(v___x_138_, 0, v___x_141_);
v___x_143_ = v___x_138_;
goto v_reusejp_142_;
}
else
{
lean_object* v_reuseFailAlloc_145_; 
v_reuseFailAlloc_145_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_145_, 0, v___x_141_);
lean_ctor_set(v_reuseFailAlloc_145_, 1, v_a_133_);
v___x_143_ = v_reuseFailAlloc_145_;
goto v_reusejp_142_;
}
v_reusejp_142_:
{
lean_object* v___x_144_; 
v___x_144_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0_spec__1(v_tail_136_, v___x_143_);
return v___x_144_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1_spec__3(lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
if (lean_obj_tag(v_a_147_) == 0)
{
lean_object* v___x_149_; 
v___x_149_ = l_List_reverse___redArg(v_a_148_);
return v___x_149_;
}
else
{
lean_object* v_head_150_; lean_object* v_tail_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_161_; 
v_head_150_ = lean_ctor_get(v_a_147_, 0);
v_tail_151_ = lean_ctor_get(v_a_147_, 1);
v_isSharedCheck_161_ = !lean_is_exclusive(v_a_147_);
if (v_isSharedCheck_161_ == 0)
{
v___x_153_ = v_a_147_;
v_isShared_154_ = v_isSharedCheck_161_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_tail_151_);
lean_inc(v_head_150_);
lean_dec(v_a_147_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_161_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v___x_155_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_156_ = lean_int_add(v_head_150_, v___x_155_);
lean_dec(v_head_150_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 1, v_a_148_);
lean_ctor_set(v___x_153_, 0, v___x_156_);
v___x_158_ = v___x_153_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_160_; 
v_reuseFailAlloc_160_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_160_, 0, v___x_156_);
lean_ctor_set(v_reuseFailAlloc_160_, 1, v_a_148_);
v___x_158_ = v_reuseFailAlloc_160_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
v_a_147_ = v_tail_151_;
v_a_148_ = v___x_158_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1(lean_object* v_a_162_, lean_object* v_a_163_){
_start:
{
if (lean_obj_tag(v_a_162_) == 0)
{
lean_object* v___x_164_; 
v___x_164_ = l_List_reverse___redArg(v_a_163_);
return v___x_164_;
}
else
{
lean_object* v_head_165_; lean_object* v_tail_166_; lean_object* v___x_168_; uint8_t v_isShared_169_; uint8_t v_isSharedCheck_176_; 
v_head_165_ = lean_ctor_get(v_a_162_, 0);
v_tail_166_ = lean_ctor_get(v_a_162_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v_a_162_);
if (v_isSharedCheck_176_ == 0)
{
v___x_168_ = v_a_162_;
v_isShared_169_ = v_isSharedCheck_176_;
goto v_resetjp_167_;
}
else
{
lean_inc(v_tail_166_);
lean_inc(v_head_165_);
lean_dec(v_a_162_);
v___x_168_ = lean_box(0);
v_isShared_169_ = v_isSharedCheck_176_;
goto v_resetjp_167_;
}
v_resetjp_167_:
{
lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_170_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_171_ = lean_int_add(v_head_165_, v___x_170_);
lean_dec(v_head_165_);
if (v_isShared_169_ == 0)
{
lean_ctor_set(v___x_168_, 1, v_a_163_);
lean_ctor_set(v___x_168_, 0, v___x_171_);
v___x_173_ = v___x_168_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_a_163_);
v___x_173_ = v_reuseFailAlloc_175_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
lean_object* v___x_174_; 
v___x_174_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1_spec__3(v_tail_166_, v___x_173_);
return v___x_174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(lean_object* v_x_177_, lean_object* v_x_178_){
_start:
{
if (lean_obj_tag(v_x_177_) == 0)
{
lean_object* v___x_179_; 
v___x_179_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0(v_x_178_, v_x_177_);
return v___x_179_;
}
else
{
if (lean_obj_tag(v_x_178_) == 0)
{
lean_object* v___x_180_; 
v___x_180_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1(v_x_177_, v_x_178_);
return v___x_180_;
}
else
{
lean_object* v_head_181_; lean_object* v_tail_182_; lean_object* v_head_183_; lean_object* v_tail_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_193_; 
v_head_181_ = lean_ctor_get(v_x_177_, 0);
lean_inc(v_head_181_);
v_tail_182_ = lean_ctor_get(v_x_177_, 1);
lean_inc(v_tail_182_);
lean_dec_ref_known(v_x_177_, 2);
v_head_183_ = lean_ctor_get(v_x_178_, 0);
v_tail_184_ = lean_ctor_get(v_x_178_, 1);
v_isSharedCheck_193_ = !lean_is_exclusive(v_x_178_);
if (v_isSharedCheck_193_ == 0)
{
v___x_186_ = v_x_178_;
v_isShared_187_ = v_isSharedCheck_193_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_tail_184_);
lean_inc(v_head_183_);
lean_dec(v_x_178_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_193_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_188_ = lean_int_add(v_head_181_, v_head_183_);
lean_dec(v_head_183_);
lean_dec(v_head_181_);
v___x_189_ = l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(v_tail_182_, v_tail_184_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v___x_189_);
lean_ctor_set(v___x_186_, 0, v___x_188_);
v___x_191_ = v___x_186_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_188_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v___x_189_);
v___x_191_ = v_reuseFailAlloc_192_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
return v___x_191_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_add(lean_object* v_xs_194_, lean_object* v_ys_195_){
_start:
{
lean_object* v___x_196_; 
v___x_196_ = l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(v_xs_194_, v_ys_195_);
return v___x_196_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_mulImpl(lean_object* v_x_199_, lean_object* v_x_200_){
_start:
{
if (lean_obj_tag(v_x_199_) == 0)
{
lean_dec(v_x_200_);
return v_x_199_;
}
else
{
if (lean_obj_tag(v_x_200_) == 0)
{
return v_x_200_;
}
else
{
lean_object* v_head_201_; lean_object* v_tail_202_; lean_object* v_head_203_; lean_object* v_tail_204_; lean_object* v___x_206_; uint8_t v_isShared_207_; uint8_t v_isSharedCheck_213_; 
v_head_201_ = lean_ctor_get(v_x_199_, 0);
v_tail_202_ = lean_ctor_get(v_x_199_, 1);
v_head_203_ = lean_ctor_get(v_x_200_, 0);
v_tail_204_ = lean_ctor_get(v_x_200_, 1);
v_isSharedCheck_213_ = !lean_is_exclusive(v_x_200_);
if (v_isSharedCheck_213_ == 0)
{
v___x_206_ = v_x_200_;
v_isShared_207_ = v_isSharedCheck_213_;
goto v_resetjp_205_;
}
else
{
lean_inc(v_tail_204_);
lean_inc(v_head_203_);
lean_dec(v_x_200_);
v___x_206_ = lean_box(0);
v_isShared_207_ = v_isSharedCheck_213_;
goto v_resetjp_205_;
}
v_resetjp_205_:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_211_; 
v___x_208_ = lean_int_mul(v_head_201_, v_head_203_);
lean_dec(v_head_203_);
v___x_209_ = l_Lean_Omega_IntList_mulImpl(v_tail_202_, v_tail_204_);
if (v_isShared_207_ == 0)
{
lean_ctor_set(v___x_206_, 1, v___x_209_);
lean_ctor_set(v___x_206_, 0, v___x_208_);
v___x_211_ = v___x_206_;
goto v_reusejp_210_;
}
else
{
lean_object* v_reuseFailAlloc_212_; 
v_reuseFailAlloc_212_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_212_, 0, v___x_208_);
lean_ctor_set(v_reuseFailAlloc_212_, 1, v___x_209_);
v___x_211_ = v_reuseFailAlloc_212_;
goto v_reusejp_210_;
}
v_reusejp_210_:
{
return v___x_211_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_mulImpl___boxed(lean_object* v_x_214_, lean_object* v_x_215_){
_start:
{
lean_object* v_res_216_; 
v_res_216_ = l_Lean_Omega_IntList_mulImpl(v_x_214_, v_x_215_);
lean_dec(v_x_214_);
return v_res_216_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_mulImpl_match__1_splitter___redArg(lean_object* v_x_217_, lean_object* v_x_218_, lean_object* v_h__1_219_, lean_object* v_h__2_220_){
_start:
{
if (lean_obj_tag(v_x_217_) == 0)
{
lean_object* v___x_221_; 
lean_dec(v_h__1_219_);
v___x_221_ = lean_apply_3(v_h__2_220_, v_x_217_, v_x_218_, lean_box(0));
return v___x_221_;
}
else
{
if (lean_obj_tag(v_x_218_) == 0)
{
lean_object* v___x_222_; 
lean_dec(v_h__1_219_);
v___x_222_ = lean_apply_3(v_h__2_220_, v_x_217_, v_x_218_, lean_box(0));
return v___x_222_;
}
else
{
lean_object* v_head_223_; lean_object* v_tail_224_; lean_object* v_head_225_; lean_object* v_tail_226_; lean_object* v___x_227_; 
lean_dec(v_h__2_220_);
v_head_223_ = lean_ctor_get(v_x_217_, 0);
lean_inc(v_head_223_);
v_tail_224_ = lean_ctor_get(v_x_217_, 1);
lean_inc(v_tail_224_);
lean_dec_ref_known(v_x_217_, 2);
v_head_225_ = lean_ctor_get(v_x_218_, 0);
lean_inc(v_head_225_);
v_tail_226_ = lean_ctor_get(v_x_218_, 1);
lean_inc(v_tail_226_);
lean_dec_ref_known(v_x_218_, 2);
v___x_227_ = lean_apply_4(v_h__1_219_, v_head_223_, v_tail_224_, v_head_225_, v_tail_226_);
return v___x_227_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_mulImpl_match__1_splitter(lean_object* v_motive_228_, lean_object* v_x_229_, lean_object* v_x_230_, lean_object* v_h__1_231_, lean_object* v_h__2_232_){
_start:
{
if (lean_obj_tag(v_x_229_) == 0)
{
lean_object* v___x_233_; 
lean_dec(v_h__1_231_);
v___x_233_ = lean_apply_3(v_h__2_232_, v_x_229_, v_x_230_, lean_box(0));
return v___x_233_;
}
else
{
if (lean_obj_tag(v_x_230_) == 0)
{
lean_object* v___x_234_; 
lean_dec(v_h__1_231_);
v___x_234_ = lean_apply_3(v_h__2_232_, v_x_229_, v_x_230_, lean_box(0));
return v___x_234_;
}
else
{
lean_object* v_head_235_; lean_object* v_tail_236_; lean_object* v_head_237_; lean_object* v_tail_238_; lean_object* v___x_239_; 
lean_dec(v_h__2_232_);
v_head_235_ = lean_ctor_get(v_x_229_, 0);
lean_inc(v_head_235_);
v_tail_236_ = lean_ctor_get(v_x_229_, 1);
lean_inc(v_tail_236_);
lean_dec_ref_known(v_x_229_, 2);
v_head_237_ = lean_ctor_get(v_x_230_, 0);
lean_inc(v_head_237_);
v_tail_238_ = lean_ctor_get(v_x_230_, 1);
lean_inc(v_tail_238_);
lean_dec_ref_known(v_x_230_, 2);
v___x_239_ = lean_apply_4(v_h__1_231_, v_head_235_, v_tail_236_, v_head_237_, v_tail_238_);
return v___x_239_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_neg_spec__0(lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
if (lean_obj_tag(v_a_242_) == 0)
{
lean_object* v___x_244_; 
v___x_244_ = l_List_reverse___redArg(v_a_243_);
return v___x_244_;
}
else
{
lean_object* v_head_245_; lean_object* v_tail_246_; lean_object* v___x_248_; uint8_t v_isShared_249_; uint8_t v_isSharedCheck_255_; 
v_head_245_ = lean_ctor_get(v_a_242_, 0);
v_tail_246_ = lean_ctor_get(v_a_242_, 1);
v_isSharedCheck_255_ = !lean_is_exclusive(v_a_242_);
if (v_isSharedCheck_255_ == 0)
{
v___x_248_ = v_a_242_;
v_isShared_249_ = v_isSharedCheck_255_;
goto v_resetjp_247_;
}
else
{
lean_inc(v_tail_246_);
lean_inc(v_head_245_);
lean_dec(v_a_242_);
v___x_248_ = lean_box(0);
v_isShared_249_ = v_isSharedCheck_255_;
goto v_resetjp_247_;
}
v_resetjp_247_:
{
lean_object* v___x_250_; lean_object* v___x_252_; 
v___x_250_ = lean_int_neg(v_head_245_);
lean_dec(v_head_245_);
if (v_isShared_249_ == 0)
{
lean_ctor_set(v___x_248_, 1, v_a_243_);
lean_ctor_set(v___x_248_, 0, v___x_250_);
v___x_252_ = v___x_248_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_254_; 
v_reuseFailAlloc_254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_254_, 0, v___x_250_);
lean_ctor_set(v_reuseFailAlloc_254_, 1, v_a_243_);
v___x_252_ = v_reuseFailAlloc_254_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
v_a_242_ = v_tail_246_;
v_a_243_ = v___x_252_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_neg(lean_object* v_xs_256_){
_start:
{
lean_object* v___x_257_; lean_object* v___x_258_; 
v___x_257_ = lean_box(0);
v___x_258_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_neg_spec__0(v_xs_256_, v___x_257_);
return v___x_258_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1_spec__3(lean_object* v_a_261_, lean_object* v_a_262_){
_start:
{
if (lean_obj_tag(v_a_261_) == 0)
{
lean_object* v___x_263_; 
v___x_263_ = l_List_reverse___redArg(v_a_262_);
return v___x_263_;
}
else
{
lean_object* v_head_264_; lean_object* v_tail_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_275_; 
v_head_264_ = lean_ctor_get(v_a_261_, 0);
v_tail_265_ = lean_ctor_get(v_a_261_, 1);
v_isSharedCheck_275_ = !lean_is_exclusive(v_a_261_);
if (v_isSharedCheck_275_ == 0)
{
v___x_267_ = v_a_261_;
v_isShared_268_ = v_isSharedCheck_275_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_tail_265_);
lean_inc(v_head_264_);
lean_dec(v_a_261_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_275_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_272_; 
v___x_269_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_270_ = lean_int_sub(v_head_264_, v___x_269_);
lean_dec(v_head_264_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 1, v_a_262_);
lean_ctor_set(v___x_267_, 0, v___x_270_);
v___x_272_ = v___x_267_;
goto v_reusejp_271_;
}
else
{
lean_object* v_reuseFailAlloc_274_; 
v_reuseFailAlloc_274_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_274_, 0, v___x_270_);
lean_ctor_set(v_reuseFailAlloc_274_, 1, v_a_262_);
v___x_272_ = v_reuseFailAlloc_274_;
goto v_reusejp_271_;
}
v_reusejp_271_:
{
v_a_261_ = v_tail_265_;
v_a_262_ = v___x_272_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1(lean_object* v_a_276_, lean_object* v_a_277_){
_start:
{
if (lean_obj_tag(v_a_276_) == 0)
{
lean_object* v___x_278_; 
v___x_278_ = l_List_reverse___redArg(v_a_277_);
return v___x_278_;
}
else
{
lean_object* v_head_279_; lean_object* v_tail_280_; lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_290_; 
v_head_279_ = lean_ctor_get(v_a_276_, 0);
v_tail_280_ = lean_ctor_get(v_a_276_, 1);
v_isSharedCheck_290_ = !lean_is_exclusive(v_a_276_);
if (v_isSharedCheck_290_ == 0)
{
v___x_282_ = v_a_276_;
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
else
{
lean_inc(v_tail_280_);
lean_inc(v_head_279_);
lean_dec(v_a_276_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_284_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_285_ = lean_int_sub(v_head_279_, v___x_284_);
lean_dec(v_head_279_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v_a_277_);
lean_ctor_set(v___x_282_, 0, v___x_285_);
v___x_287_ = v___x_282_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v_a_277_);
v___x_287_ = v_reuseFailAlloc_289_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
lean_object* v___x_288_; 
v___x_288_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1_spec__3(v_tail_280_, v___x_287_);
return v___x_288_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0_spec__1(lean_object* v_a_291_, lean_object* v_a_292_){
_start:
{
if (lean_obj_tag(v_a_291_) == 0)
{
lean_object* v___x_293_; 
v___x_293_ = l_List_reverse___redArg(v_a_292_);
return v___x_293_;
}
else
{
lean_object* v_head_294_; lean_object* v_tail_295_; lean_object* v___x_297_; uint8_t v_isShared_298_; uint8_t v_isSharedCheck_305_; 
v_head_294_ = lean_ctor_get(v_a_291_, 0);
v_tail_295_ = lean_ctor_get(v_a_291_, 1);
v_isSharedCheck_305_ = !lean_is_exclusive(v_a_291_);
if (v_isSharedCheck_305_ == 0)
{
v___x_297_ = v_a_291_;
v_isShared_298_ = v_isSharedCheck_305_;
goto v_resetjp_296_;
}
else
{
lean_inc(v_tail_295_);
lean_inc(v_head_294_);
lean_dec(v_a_291_);
v___x_297_ = lean_box(0);
v_isShared_298_ = v_isSharedCheck_305_;
goto v_resetjp_296_;
}
v_resetjp_296_:
{
lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_302_; 
v___x_299_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_300_ = lean_int_sub(v___x_299_, v_head_294_);
lean_dec(v_head_294_);
if (v_isShared_298_ == 0)
{
lean_ctor_set(v___x_297_, 1, v_a_292_);
lean_ctor_set(v___x_297_, 0, v___x_300_);
v___x_302_ = v___x_297_;
goto v_reusejp_301_;
}
else
{
lean_object* v_reuseFailAlloc_304_; 
v_reuseFailAlloc_304_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_304_, 0, v___x_300_);
lean_ctor_set(v_reuseFailAlloc_304_, 1, v_a_292_);
v___x_302_ = v_reuseFailAlloc_304_;
goto v_reusejp_301_;
}
v_reusejp_301_:
{
v_a_291_ = v_tail_295_;
v_a_292_ = v___x_302_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0(lean_object* v_a_306_, lean_object* v_a_307_){
_start:
{
if (lean_obj_tag(v_a_306_) == 0)
{
lean_object* v___x_308_; 
v___x_308_ = l_List_reverse___redArg(v_a_307_);
return v___x_308_;
}
else
{
lean_object* v_head_309_; lean_object* v_tail_310_; lean_object* v___x_312_; uint8_t v_isShared_313_; uint8_t v_isSharedCheck_320_; 
v_head_309_ = lean_ctor_get(v_a_306_, 0);
v_tail_310_ = lean_ctor_get(v_a_306_, 1);
v_isSharedCheck_320_ = !lean_is_exclusive(v_a_306_);
if (v_isSharedCheck_320_ == 0)
{
v___x_312_ = v_a_306_;
v_isShared_313_ = v_isSharedCheck_320_;
goto v_resetjp_311_;
}
else
{
lean_inc(v_tail_310_);
lean_inc(v_head_309_);
lean_dec(v_a_306_);
v___x_312_ = lean_box(0);
v_isShared_313_ = v_isSharedCheck_320_;
goto v_resetjp_311_;
}
v_resetjp_311_:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_314_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_315_ = lean_int_sub(v___x_314_, v_head_309_);
lean_dec(v_head_309_);
if (v_isShared_313_ == 0)
{
lean_ctor_set(v___x_312_, 1, v_a_307_);
lean_ctor_set(v___x_312_, 0, v___x_315_);
v___x_317_ = v___x_312_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v___x_315_);
lean_ctor_set(v_reuseFailAlloc_319_, 1, v_a_307_);
v___x_317_ = v_reuseFailAlloc_319_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; 
v___x_318_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0_spec__1(v_tail_310_, v___x_317_);
return v___x_318_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(lean_object* v_x_321_, lean_object* v_x_322_){
_start:
{
if (lean_obj_tag(v_x_321_) == 0)
{
lean_object* v___x_323_; 
v___x_323_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0(v_x_322_, v_x_321_);
return v___x_323_;
}
else
{
if (lean_obj_tag(v_x_322_) == 0)
{
lean_object* v___x_324_; 
v___x_324_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1(v_x_321_, v_x_322_);
return v___x_324_;
}
else
{
lean_object* v_head_325_; lean_object* v_tail_326_; lean_object* v_head_327_; lean_object* v_tail_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_337_; 
v_head_325_ = lean_ctor_get(v_x_321_, 0);
lean_inc(v_head_325_);
v_tail_326_ = lean_ctor_get(v_x_321_, 1);
lean_inc(v_tail_326_);
lean_dec_ref_known(v_x_321_, 2);
v_head_327_ = lean_ctor_get(v_x_322_, 0);
v_tail_328_ = lean_ctor_get(v_x_322_, 1);
v_isSharedCheck_337_ = !lean_is_exclusive(v_x_322_);
if (v_isSharedCheck_337_ == 0)
{
v___x_330_ = v_x_322_;
v_isShared_331_ = v_isSharedCheck_337_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_tail_328_);
lean_inc(v_head_327_);
lean_dec(v_x_322_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_337_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_332_ = lean_int_sub(v_head_325_, v_head_327_);
lean_dec(v_head_327_);
lean_dec(v_head_325_);
v___x_333_ = l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(v_tail_326_, v_tail_328_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 1, v___x_333_);
lean_ctor_set(v___x_330_, 0, v___x_332_);
v___x_335_ = v___x_330_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_336_; 
v_reuseFailAlloc_336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_336_, 0, v___x_332_);
lean_ctor_set(v_reuseFailAlloc_336_, 1, v___x_333_);
v___x_335_ = v_reuseFailAlloc_336_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
return v___x_335_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sub(lean_object* v_xs_338_, lean_object* v_ys_339_){
_start:
{
lean_object* v___x_340_; 
v___x_340_ = l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(v_xs_338_, v_ys_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(lean_object* v_i_343_, lean_object* v_a_344_, lean_object* v_a_345_){
_start:
{
if (lean_obj_tag(v_a_344_) == 0)
{
lean_object* v___x_346_; 
v___x_346_ = l_List_reverse___redArg(v_a_345_);
return v___x_346_;
}
else
{
lean_object* v_head_347_; lean_object* v_tail_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_357_; 
v_head_347_ = lean_ctor_get(v_a_344_, 0);
v_tail_348_ = lean_ctor_get(v_a_344_, 1);
v_isSharedCheck_357_ = !lean_is_exclusive(v_a_344_);
if (v_isSharedCheck_357_ == 0)
{
v___x_350_ = v_a_344_;
v_isShared_351_ = v_isSharedCheck_357_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_tail_348_);
lean_inc(v_head_347_);
lean_dec(v_a_344_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_357_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; lean_object* v___x_354_; 
v___x_352_ = lean_int_mul(v_i_343_, v_head_347_);
lean_dec(v_head_347_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v_a_345_);
lean_ctor_set(v___x_350_, 0, v___x_352_);
v___x_354_ = v___x_350_;
goto v_reusejp_353_;
}
else
{
lean_object* v_reuseFailAlloc_356_; 
v_reuseFailAlloc_356_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_356_, 0, v___x_352_);
lean_ctor_set(v_reuseFailAlloc_356_, 1, v_a_345_);
v___x_354_ = v_reuseFailAlloc_356_;
goto v_reusejp_353_;
}
v_reusejp_353_:
{
v_a_344_ = v_tail_348_;
v_a_345_ = v___x_354_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0___boxed(lean_object* v_i_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v_res_361_; 
v_res_361_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(v_i_358_, v_a_359_, v_a_360_);
lean_dec(v_i_358_);
return v_res_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_smul(lean_object* v_xs_362_, lean_object* v_i_363_){
_start:
{
lean_object* v___x_364_; lean_object* v___x_365_; 
v___x_364_ = lean_box(0);
v___x_365_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(v_i_363_, v_xs_362_, v___x_364_);
return v___x_365_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_smul___boxed(lean_object* v_xs_366_, lean_object* v_i_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lean_Omega_IntList_smul(v_xs_366_, v_i_367_);
lean_dec(v_i_367_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_instHMulInt___lam__0(lean_object* v_i_369_, lean_object* v_xs_370_){
_start:
{
lean_object* v___x_371_; 
v___x_371_ = l_Lean_Omega_IntList_smul(v_xs_370_, v_i_369_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_instHMulInt___lam__0___boxed(lean_object* v_i_372_, lean_object* v_xs_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Lean_Omega_IntList_instHMulInt___lam__0(v_i_372_, v_xs_373_);
lean_dec(v_i_372_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(lean_object* v_a_377_, lean_object* v_b_378_, lean_object* v_a_379_, lean_object* v_a_380_){
_start:
{
if (lean_obj_tag(v_a_379_) == 0)
{
lean_object* v___x_381_; 
v___x_381_ = l_List_reverse___redArg(v_a_380_);
return v___x_381_;
}
else
{
lean_object* v_head_382_; lean_object* v_tail_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_395_; 
v_head_382_ = lean_ctor_get(v_a_379_, 0);
v_tail_383_ = lean_ctor_get(v_a_379_, 1);
v_isSharedCheck_395_ = !lean_is_exclusive(v_a_379_);
if (v_isSharedCheck_395_ == 0)
{
v___x_385_ = v_a_379_;
v_isShared_386_ = v_isSharedCheck_395_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_tail_383_);
lean_inc(v_head_382_);
lean_dec(v_a_379_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_395_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_392_; 
v___x_387_ = lean_int_mul(v_a_377_, v_head_382_);
lean_dec(v_head_382_);
v___x_388_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_389_ = lean_int_mul(v_b_378_, v___x_388_);
v___x_390_ = lean_int_add(v___x_387_, v___x_389_);
lean_dec(v___x_389_);
lean_dec(v___x_387_);
if (v_isShared_386_ == 0)
{
lean_ctor_set(v___x_385_, 1, v_a_380_);
lean_ctor_set(v___x_385_, 0, v___x_390_);
v___x_392_ = v___x_385_;
goto v_reusejp_391_;
}
else
{
lean_object* v_reuseFailAlloc_394_; 
v_reuseFailAlloc_394_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_394_, 0, v___x_390_);
lean_ctor_set(v_reuseFailAlloc_394_, 1, v_a_380_);
v___x_392_ = v_reuseFailAlloc_394_;
goto v_reusejp_391_;
}
v_reusejp_391_:
{
v_a_379_ = v_tail_383_;
v_a_380_ = v___x_392_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3___boxed(lean_object* v_a_396_, lean_object* v_b_397_, lean_object* v_a_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
v_res_400_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(v_a_396_, v_b_397_, v_a_398_, v_a_399_);
lean_dec(v_b_397_);
lean_dec(v_a_396_);
return v_res_400_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(lean_object* v_a_401_, lean_object* v_b_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
if (lean_obj_tag(v_a_403_) == 0)
{
lean_object* v___x_405_; 
v___x_405_ = l_List_reverse___redArg(v_a_404_);
return v___x_405_;
}
else
{
lean_object* v_head_406_; lean_object* v_tail_407_; lean_object* v___x_409_; uint8_t v_isShared_410_; uint8_t v_isSharedCheck_419_; 
v_head_406_ = lean_ctor_get(v_a_403_, 0);
v_tail_407_ = lean_ctor_get(v_a_403_, 1);
v_isSharedCheck_419_ = !lean_is_exclusive(v_a_403_);
if (v_isSharedCheck_419_ == 0)
{
v___x_409_ = v_a_403_;
v_isShared_410_ = v_isSharedCheck_419_;
goto v_resetjp_408_;
}
else
{
lean_inc(v_tail_407_);
lean_inc(v_head_406_);
lean_dec(v_a_403_);
v___x_409_ = lean_box(0);
v_isShared_410_ = v_isSharedCheck_419_;
goto v_resetjp_408_;
}
v_resetjp_408_:
{
lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_416_; 
v___x_411_ = lean_int_mul(v_a_401_, v_head_406_);
lean_dec(v_head_406_);
v___x_412_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_413_ = lean_int_mul(v_b_402_, v___x_412_);
v___x_414_ = lean_int_add(v___x_411_, v___x_413_);
lean_dec(v___x_413_);
lean_dec(v___x_411_);
if (v_isShared_410_ == 0)
{
lean_ctor_set(v___x_409_, 1, v_a_404_);
lean_ctor_set(v___x_409_, 0, v___x_414_);
v___x_416_ = v___x_409_;
goto v_reusejp_415_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_414_);
lean_ctor_set(v_reuseFailAlloc_418_, 1, v_a_404_);
v___x_416_ = v_reuseFailAlloc_418_;
goto v_reusejp_415_;
}
v_reusejp_415_:
{
lean_object* v___x_417_; 
v___x_417_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(v_a_401_, v_b_402_, v_tail_407_, v___x_416_);
return v___x_417_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1___boxed(lean_object* v_a_420_, lean_object* v_b_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(v_a_420_, v_b_421_, v_a_422_, v_a_423_);
lean_dec(v_b_421_);
lean_dec(v_a_420_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(lean_object* v_a_425_, lean_object* v_b_426_, lean_object* v_a_427_, lean_object* v_a_428_){
_start:
{
if (lean_obj_tag(v_a_427_) == 0)
{
lean_object* v___x_429_; 
v___x_429_ = l_List_reverse___redArg(v_a_428_);
return v___x_429_;
}
else
{
lean_object* v_head_430_; lean_object* v_tail_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_443_; 
v_head_430_ = lean_ctor_get(v_a_427_, 0);
v_tail_431_ = lean_ctor_get(v_a_427_, 1);
v_isSharedCheck_443_ = !lean_is_exclusive(v_a_427_);
if (v_isSharedCheck_443_ == 0)
{
v___x_433_ = v_a_427_;
v_isShared_434_ = v_isSharedCheck_443_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_tail_431_);
lean_inc(v_head_430_);
lean_dec(v_a_427_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_443_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_440_; 
v___x_435_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_436_ = lean_int_mul(v_a_425_, v___x_435_);
v___x_437_ = lean_int_mul(v_b_426_, v_head_430_);
lean_dec(v_head_430_);
v___x_438_ = lean_int_add(v___x_436_, v___x_437_);
lean_dec(v___x_437_);
lean_dec(v___x_436_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 1, v_a_428_);
lean_ctor_set(v___x_433_, 0, v___x_438_);
v___x_440_ = v___x_433_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_438_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v_a_428_);
v___x_440_ = v_reuseFailAlloc_442_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
v_a_427_ = v_tail_431_;
v_a_428_ = v___x_440_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1___boxed(lean_object* v_a_444_, lean_object* v_b_445_, lean_object* v_a_446_, lean_object* v_a_447_){
_start:
{
lean_object* v_res_448_; 
v_res_448_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(v_a_444_, v_b_445_, v_a_446_, v_a_447_);
lean_dec(v_b_445_);
lean_dec(v_a_444_);
return v_res_448_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(lean_object* v_a_449_, lean_object* v_b_450_, lean_object* v_a_451_, lean_object* v_a_452_){
_start:
{
if (lean_obj_tag(v_a_451_) == 0)
{
lean_object* v___x_453_; 
v___x_453_ = l_List_reverse___redArg(v_a_452_);
return v___x_453_;
}
else
{
lean_object* v_head_454_; lean_object* v_tail_455_; lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_467_; 
v_head_454_ = lean_ctor_get(v_a_451_, 0);
v_tail_455_ = lean_ctor_get(v_a_451_, 1);
v_isSharedCheck_467_ = !lean_is_exclusive(v_a_451_);
if (v_isSharedCheck_467_ == 0)
{
v___x_457_ = v_a_451_;
v_isShared_458_ = v_isSharedCheck_467_;
goto v_resetjp_456_;
}
else
{
lean_inc(v_tail_455_);
lean_inc(v_head_454_);
lean_dec(v_a_451_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_467_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_464_; 
v___x_459_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_460_ = lean_int_mul(v_a_449_, v___x_459_);
v___x_461_ = lean_int_mul(v_b_450_, v_head_454_);
lean_dec(v_head_454_);
v___x_462_ = lean_int_add(v___x_460_, v___x_461_);
lean_dec(v___x_461_);
lean_dec(v___x_460_);
if (v_isShared_458_ == 0)
{
lean_ctor_set(v___x_457_, 1, v_a_452_);
lean_ctor_set(v___x_457_, 0, v___x_462_);
v___x_464_ = v___x_457_;
goto v_reusejp_463_;
}
else
{
lean_object* v_reuseFailAlloc_466_; 
v_reuseFailAlloc_466_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_466_, 0, v___x_462_);
lean_ctor_set(v_reuseFailAlloc_466_, 1, v_a_452_);
v___x_464_ = v_reuseFailAlloc_466_;
goto v_reusejp_463_;
}
v_reusejp_463_:
{
lean_object* v___x_465_; 
v___x_465_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(v_a_449_, v_b_450_, v_tail_455_, v___x_464_);
return v___x_465_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0___boxed(lean_object* v_a_468_, lean_object* v_b_469_, lean_object* v_a_470_, lean_object* v_a_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(v_a_468_, v_b_469_, v_a_470_, v_a_471_);
lean_dec(v_b_469_);
lean_dec(v_a_468_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(lean_object* v_a_473_, lean_object* v_b_474_, lean_object* v_x_475_, lean_object* v_x_476_){
_start:
{
if (lean_obj_tag(v_x_475_) == 0)
{
lean_object* v___x_477_; 
v___x_477_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(v_a_473_, v_b_474_, v_x_476_, v_x_475_);
return v___x_477_;
}
else
{
if (lean_obj_tag(v_x_476_) == 0)
{
lean_object* v___x_478_; 
v___x_478_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(v_a_473_, v_b_474_, v_x_475_, v_x_476_);
return v___x_478_;
}
else
{
lean_object* v_head_479_; lean_object* v_tail_480_; lean_object* v_head_481_; lean_object* v_tail_482_; lean_object* v___x_484_; uint8_t v_isShared_485_; uint8_t v_isSharedCheck_493_; 
v_head_479_ = lean_ctor_get(v_x_475_, 0);
lean_inc(v_head_479_);
v_tail_480_ = lean_ctor_get(v_x_475_, 1);
lean_inc(v_tail_480_);
lean_dec_ref_known(v_x_475_, 2);
v_head_481_ = lean_ctor_get(v_x_476_, 0);
v_tail_482_ = lean_ctor_get(v_x_476_, 1);
v_isSharedCheck_493_ = !lean_is_exclusive(v_x_476_);
if (v_isSharedCheck_493_ == 0)
{
v___x_484_ = v_x_476_;
v_isShared_485_ = v_isSharedCheck_493_;
goto v_resetjp_483_;
}
else
{
lean_inc(v_tail_482_);
lean_inc(v_head_481_);
lean_dec(v_x_476_);
v___x_484_ = lean_box(0);
v_isShared_485_ = v_isSharedCheck_493_;
goto v_resetjp_483_;
}
v_resetjp_483_:
{
lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_491_; 
v___x_486_ = lean_int_mul(v_a_473_, v_head_479_);
lean_dec(v_head_479_);
v___x_487_ = lean_int_mul(v_b_474_, v_head_481_);
lean_dec(v_head_481_);
v___x_488_ = lean_int_add(v___x_486_, v___x_487_);
lean_dec(v___x_487_);
lean_dec(v___x_486_);
v___x_489_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_473_, v_b_474_, v_tail_480_, v_tail_482_);
if (v_isShared_485_ == 0)
{
lean_ctor_set(v___x_484_, 1, v___x_489_);
lean_ctor_set(v___x_484_, 0, v___x_488_);
v___x_491_ = v___x_484_;
goto v_reusejp_490_;
}
else
{
lean_object* v_reuseFailAlloc_492_; 
v_reuseFailAlloc_492_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_492_, 0, v___x_488_);
lean_ctor_set(v_reuseFailAlloc_492_, 1, v___x_489_);
v___x_491_ = v_reuseFailAlloc_492_;
goto v_reusejp_490_;
}
v_reusejp_490_:
{
return v___x_491_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0___boxed(lean_object* v_a_494_, lean_object* v_b_495_, lean_object* v_x_496_, lean_object* v_x_497_){
_start:
{
lean_object* v_res_498_; 
v_res_498_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_494_, v_b_495_, v_x_496_, v_x_497_);
lean_dec(v_b_495_);
lean_dec(v_a_494_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_combo(lean_object* v_a_499_, lean_object* v_xs_500_, lean_object* v_b_501_, lean_object* v_ys_502_){
_start:
{
lean_object* v___x_503_; 
v___x_503_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_499_, v_b_501_, v_xs_500_, v_ys_502_);
return v___x_503_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_combo___boxed(lean_object* v_a_504_, lean_object* v_xs_505_, lean_object* v_b_506_, lean_object* v_ys_507_){
_start:
{
lean_object* v_res_508_; 
v_res_508_ = l_Lean_Omega_IntList_combo(v_a_504_, v_xs_505_, v_b_506_, v_ys_507_);
lean_dec(v_b_506_);
lean_dec(v_a_504_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sumImpl(lean_object* v_x_509_){
_start:
{
if (lean_obj_tag(v_x_509_) == 0)
{
lean_object* v___x_510_; 
v___x_510_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
return v___x_510_;
}
else
{
lean_object* v_head_511_; lean_object* v_tail_512_; lean_object* v___x_513_; lean_object* v___x_514_; 
v_head_511_ = lean_ctor_get(v_x_509_, 0);
v_tail_512_ = lean_ctor_get(v_x_509_, 1);
v___x_513_ = l_Lean_Omega_IntList_sumImpl(v_tail_512_);
v___x_514_ = lean_int_add(v_head_511_, v___x_513_);
lean_dec(v___x_513_);
return v___x_514_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sumImpl___boxed(lean_object* v_x_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l_Lean_Omega_IntList_sumImpl(v_x_515_);
lean_dec(v_x_515_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_sumImpl_match__1_splitter___redArg(lean_object* v_x_517_, lean_object* v_h__1_518_, lean_object* v_h__2_519_){
_start:
{
if (lean_obj_tag(v_x_517_) == 0)
{
lean_object* v___x_520_; lean_object* v___x_521_; 
lean_dec(v_h__2_519_);
v___x_520_ = lean_box(0);
v___x_521_ = lean_apply_1(v_h__1_518_, v___x_520_);
return v___x_521_;
}
else
{
lean_object* v_head_522_; lean_object* v_tail_523_; lean_object* v___x_524_; 
lean_dec(v_h__1_518_);
v_head_522_ = lean_ctor_get(v_x_517_, 0);
lean_inc(v_head_522_);
v_tail_523_ = lean_ctor_get(v_x_517_, 1);
lean_inc(v_tail_523_);
lean_dec_ref_known(v_x_517_, 2);
v___x_524_ = lean_apply_2(v_h__2_519_, v_head_522_, v_tail_523_);
return v___x_524_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Omega_IntList_0__Lean_Omega_IntList_sumImpl_match__1_splitter(lean_object* v_motive_525_, lean_object* v_x_526_, lean_object* v_h__1_527_, lean_object* v_h__2_528_){
_start:
{
if (lean_obj_tag(v_x_526_) == 0)
{
lean_object* v___x_529_; lean_object* v___x_530_; 
lean_dec(v_h__2_528_);
v___x_529_ = lean_box(0);
v___x_530_ = lean_apply_1(v_h__1_527_, v___x_529_);
return v___x_530_;
}
else
{
lean_object* v_head_531_; lean_object* v_tail_532_; lean_object* v___x_533_; 
lean_dec(v_h__1_527_);
v_head_531_ = lean_ctor_get(v_x_526_, 0);
lean_inc(v_head_531_);
v_tail_532_ = lean_ctor_get(v_x_526_, 1);
lean_inc(v_tail_532_);
lean_dec_ref_known(v_x_526_, 2);
v___x_533_ = lean_apply_2(v_h__2_528_, v_head_531_, v_tail_532_);
return v___x_533_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_dot(lean_object* v_xs_534_, lean_object* v_ys_535_){
_start:
{
lean_object* v___x_536_; lean_object* v___x_537_; 
v___x_536_ = l_Lean_Omega_IntList_mulImpl(v_xs_534_, v_ys_535_);
v___x_537_ = l_Lean_Omega_IntList_sumImpl(v___x_536_);
lean_dec(v___x_536_);
return v___x_537_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_dot___boxed(lean_object* v_xs_538_, lean_object* v_ys_539_){
_start:
{
lean_object* v_res_540_; 
v_res_540_ = l_Lean_Omega_IntList_dot(v_xs_538_, v_ys_539_);
lean_dec(v_xs_538_);
return v_res_540_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(lean_object* v_g_541_, lean_object* v_a_542_, lean_object* v_a_543_){
_start:
{
if (lean_obj_tag(v_a_542_) == 0)
{
lean_object* v___x_544_; 
v___x_544_ = l_List_reverse___redArg(v_a_543_);
return v___x_544_;
}
else
{
lean_object* v_head_545_; lean_object* v_tail_546_; lean_object* v___x_548_; uint8_t v_isShared_549_; uint8_t v_isSharedCheck_555_; 
v_head_545_ = lean_ctor_get(v_a_542_, 0);
v_tail_546_ = lean_ctor_get(v_a_542_, 1);
v_isSharedCheck_555_ = !lean_is_exclusive(v_a_542_);
if (v_isSharedCheck_555_ == 0)
{
v___x_548_ = v_a_542_;
v_isShared_549_ = v_isSharedCheck_555_;
goto v_resetjp_547_;
}
else
{
lean_inc(v_tail_546_);
lean_inc(v_head_545_);
lean_dec(v_a_542_);
v___x_548_ = lean_box(0);
v_isShared_549_ = v_isSharedCheck_555_;
goto v_resetjp_547_;
}
v_resetjp_547_:
{
lean_object* v___x_550_; lean_object* v___x_552_; 
v___x_550_ = lean_int_ediv(v_head_545_, v_g_541_);
lean_dec(v_head_545_);
if (v_isShared_549_ == 0)
{
lean_ctor_set(v___x_548_, 1, v_a_543_);
lean_ctor_set(v___x_548_, 0, v___x_550_);
v___x_552_ = v___x_548_;
goto v_reusejp_551_;
}
else
{
lean_object* v_reuseFailAlloc_554_; 
v_reuseFailAlloc_554_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_554_, 0, v___x_550_);
lean_ctor_set(v_reuseFailAlloc_554_, 1, v_a_543_);
v___x_552_ = v_reuseFailAlloc_554_;
goto v_reusejp_551_;
}
v_reusejp_551_:
{
v_a_542_ = v_tail_546_;
v_a_543_ = v___x_552_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0___boxed(lean_object* v_g_556_, lean_object* v_a_557_, lean_object* v_a_558_){
_start:
{
lean_object* v_res_559_; 
v_res_559_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(v_g_556_, v_a_557_, v_a_558_);
lean_dec(v_g_556_);
return v_res_559_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sdiv(lean_object* v_xs_560_, lean_object* v_g_561_){
_start:
{
lean_object* v___x_562_; lean_object* v___x_563_; 
v___x_562_ = lean_box(0);
v___x_563_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(v_g_561_, v_xs_560_, v___x_562_);
return v___x_563_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sdiv___boxed(lean_object* v_xs_564_, lean_object* v_g_565_){
_start:
{
lean_object* v_res_566_; 
v_res_566_ = l_Lean_Omega_IntList_sdiv(v_xs_564_, v_g_565_);
lean_dec(v_g_565_);
return v_res_566_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_gcdImpl(lean_object* v_x_567_){
_start:
{
if (lean_obj_tag(v_x_567_) == 0)
{
lean_object* v___x_568_; 
v___x_568_ = lean_unsigned_to_nat(0u);
return v___x_568_;
}
else
{
lean_object* v_head_569_; lean_object* v_tail_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
v_head_569_ = lean_ctor_get(v_x_567_, 0);
v_tail_570_ = lean_ctor_get(v_x_567_, 1);
v___x_571_ = lean_nat_abs(v_head_569_);
v___x_572_ = l_Lean_Omega_IntList_gcdImpl(v_tail_570_);
v___x_573_ = lean_nat_gcd(v___x_571_, v___x_572_);
lean_dec(v___x_572_);
lean_dec(v___x_571_);
return v___x_573_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_gcdImpl___boxed(lean_object* v_x_574_){
_start:
{
lean_object* v_res_575_; 
v_res_575_ = l_Lean_Omega_IntList_gcdImpl(v_x_574_);
lean_dec(v_x_574_);
return v_res_575_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod___lam__0(lean_object* v_m_576_, lean_object* v_x_577_){
_start:
{
lean_object* v___x_578_; 
v___x_578_ = l_Int_bmod(v_x_577_, v_m_576_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod___lam__0___boxed(lean_object* v_m_579_, lean_object* v_x_580_){
_start:
{
lean_object* v_res_581_; 
v_res_581_ = l_Lean_Omega_IntList_bmod___lam__0(v_m_579_, v_x_580_);
lean_dec(v_x_580_);
return v_res_581_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod(lean_object* v_x_582_, lean_object* v_m_583_){
_start:
{
lean_object* v___f_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
v___f_584_ = lean_alloc_closure((void*)(l_Lean_Omega_IntList_bmod___lam__0___boxed), 2, 1);
lean_closure_set(v___f_584_, 0, v_m_583_);
v___x_585_ = lean_box(0);
v___x_586_ = l_List_mapTR_loop___redArg(v___f_584_, v_x_582_, v___x_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod__dot__sub__dot__bmod(lean_object* v_m_587_, lean_object* v_a_588_, lean_object* v_b_589_){
_start:
{
lean_object* v___f_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; 
lean_inc(v_m_587_);
v___f_590_ = lean_alloc_closure((void*)(l_Lean_Omega_IntList_bmod___lam__0___boxed), 2, 1);
lean_closure_set(v___f_590_, 0, v_m_587_);
lean_inc(v_b_589_);
v___x_591_ = l_Lean_Omega_IntList_dot(v_a_588_, v_b_589_);
v___x_592_ = l_Int_bmod(v___x_591_, v_m_587_);
lean_dec(v___x_591_);
v___x_593_ = lean_box(0);
v___x_594_ = l_List_mapTR_loop___redArg(v___f_590_, v_a_588_, v___x_593_);
v___x_595_ = l_Lean_Omega_IntList_dot(v___x_594_, v_b_589_);
lean_dec(v___x_594_);
v___x_596_ = lean_int_sub(v___x_592_, v___x_595_);
lean_dec(v___x_595_);
lean_dec(v___x_592_);
return v___x_596_;
}
}
lean_object* runtime_initialize_Init_Data_Int_DivMod_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Gcd(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Dvd(uint8_t builtin);
lean_object* runtime_initialize_Init_PropLemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_RCases(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Omega_IntList(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Int_DivMod_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Omega_IntList(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Int_DivMod_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Gcd(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Order(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Dvd(uint8_t builtin);
lean_object* initialize_Init_PropLemmas(uint8_t builtin);
lean_object* initialize_Init_RCases(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Omega_IntList(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Int_DivMod_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Gcd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Dvd(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_PropLemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_RCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega_IntList(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Omega_IntList(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Omega_IntList(builtin);
}
#ifdef __cplusplus
}
#endif
