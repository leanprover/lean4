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
static lean_object* _init_l_Lean_Omega_IntList_get___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(0u);
v___x_2_ = lean_nat_to_int(v___x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_get(lean_object* v_xs_3_, lean_object* v_i_4_){
_start:
{
lean_object* v___x_5_; 
v___x_5_ = l_List_get_x3fInternal___redArg(v_xs_3_, v_i_4_);
if (lean_obj_tag(v___x_5_) == 0)
{
lean_object* v___x_6_; 
v___x_6_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
return v___x_6_;
}
else
{
lean_object* v_val_7_; 
v_val_7_ = lean_ctor_get(v___x_5_, 0);
lean_inc(v_val_7_);
lean_dec_ref_known(v___x_5_, 1);
return v_val_7_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_get___boxed(lean_object* v_xs_8_, lean_object* v_i_9_){
_start:
{
lean_object* v_res_10_; 
v_res_10_ = l_Lean_Omega_IntList_get(v_xs_8_, v_i_9_);
lean_dec(v_xs_8_);
return v_res_10_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_set(lean_object* v_xs_11_, lean_object* v_i_12_, lean_object* v_y_13_){
_start:
{
if (lean_obj_tag(v_xs_11_) == 0)
{
lean_object* v_zero_14_; uint8_t v_isZero_15_; 
v_zero_14_ = lean_unsigned_to_nat(0u);
v_isZero_15_ = lean_nat_dec_eq(v_i_12_, v_zero_14_);
if (v_isZero_15_ == 1)
{
lean_object* v___x_16_; 
v___x_16_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_16_, 0, v_y_13_);
lean_ctor_set(v___x_16_, 1, v_xs_11_);
return v___x_16_;
}
else
{
lean_object* v_one_17_; lean_object* v_n_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; 
v_one_17_ = lean_unsigned_to_nat(1u);
v_n_18_ = lean_nat_sub(v_i_12_, v_one_17_);
v___x_19_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_20_ = l_Lean_Omega_IntList_set(v_xs_11_, v_n_18_, v_y_13_);
lean_dec(v_n_18_);
v___x_21_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_21_, 0, v___x_19_);
lean_ctor_set(v___x_21_, 1, v___x_20_);
return v___x_21_;
}
}
else
{
lean_object* v_head_22_; lean_object* v_tail_23_; lean_object* v___x_25_; uint8_t v_isShared_26_; uint8_t v_isSharedCheck_38_; 
v_head_22_ = lean_ctor_get(v_xs_11_, 0);
v_tail_23_ = lean_ctor_get(v_xs_11_, 1);
v_isSharedCheck_38_ = !lean_is_exclusive(v_xs_11_);
if (v_isSharedCheck_38_ == 0)
{
v___x_25_ = v_xs_11_;
v_isShared_26_ = v_isSharedCheck_38_;
goto v_resetjp_24_;
}
else
{
lean_inc(v_tail_23_);
lean_inc(v_head_22_);
lean_dec(v_xs_11_);
v___x_25_ = lean_box(0);
v_isShared_26_ = v_isSharedCheck_38_;
goto v_resetjp_24_;
}
v_resetjp_24_:
{
lean_object* v_zero_27_; uint8_t v_isZero_28_; 
v_zero_27_ = lean_unsigned_to_nat(0u);
v_isZero_28_ = lean_nat_dec_eq(v_i_12_, v_zero_27_);
if (v_isZero_28_ == 1)
{
lean_object* v___x_30_; 
lean_dec(v_head_22_);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 0, v_y_13_);
v___x_30_ = v___x_25_;
goto v_reusejp_29_;
}
else
{
lean_object* v_reuseFailAlloc_31_; 
v_reuseFailAlloc_31_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_31_, 0, v_y_13_);
lean_ctor_set(v_reuseFailAlloc_31_, 1, v_tail_23_);
v___x_30_ = v_reuseFailAlloc_31_;
goto v_reusejp_29_;
}
v_reusejp_29_:
{
return v___x_30_;
}
}
else
{
lean_object* v_one_32_; lean_object* v_n_33_; lean_object* v___x_34_; lean_object* v___x_36_; 
v_one_32_ = lean_unsigned_to_nat(1u);
v_n_33_ = lean_nat_sub(v_i_12_, v_one_32_);
v___x_34_ = l_Lean_Omega_IntList_set(v_tail_23_, v_n_33_, v_y_13_);
lean_dec(v_n_33_);
if (v_isShared_26_ == 0)
{
lean_ctor_set(v___x_25_, 1, v___x_34_);
v___x_36_ = v___x_25_;
goto v_reusejp_35_;
}
else
{
lean_object* v_reuseFailAlloc_37_; 
v_reuseFailAlloc_37_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_37_, 0, v_head_22_);
lean_ctor_set(v_reuseFailAlloc_37_, 1, v___x_34_);
v___x_36_ = v_reuseFailAlloc_37_;
goto v_reusejp_35_;
}
v_reusejp_35_:
{
return v___x_36_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_set___boxed(lean_object* v_xs_39_, lean_object* v_i_40_, lean_object* v_y_41_){
_start:
{
lean_object* v_res_42_; 
v_res_42_ = l_Lean_Omega_IntList_set(v_xs_39_, v_i_40_, v_y_41_);
lean_dec(v_i_40_);
return v_res_42_;
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(lean_object* v_x_43_){
_start:
{
if (lean_obj_tag(v_x_43_) == 0)
{
lean_object* v___x_44_; 
v___x_44_ = lean_box(0);
return v___x_44_;
}
else
{
lean_object* v_head_45_; lean_object* v_tail_46_; lean_object* v___x_47_; uint8_t v___x_48_; 
v_head_45_ = lean_ctor_get(v_x_43_, 0);
v_tail_46_ = lean_ctor_get(v_x_43_, 1);
v___x_47_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_48_ = lean_int_dec_eq(v_head_45_, v___x_47_);
if (v___x_48_ == 0)
{
lean_object* v___x_49_; 
lean_inc(v_head_45_);
v___x_49_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_49_, 0, v_head_45_);
return v___x_49_;
}
else
{
v_x_43_ = v_tail_46_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0___boxed(lean_object* v_x_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(v_x_51_);
lean_dec(v_x_51_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_leading(lean_object* v_xs_53_){
_start:
{
lean_object* v___x_54_; 
v___x_54_ = l_List_find_x3f___at___00Lean_Omega_IntList_leading_spec__0(v_xs_53_);
if (lean_obj_tag(v___x_54_) == 0)
{
lean_object* v___x_55_; 
v___x_55_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
return v___x_55_;
}
else
{
lean_object* v_val_56_; 
v_val_56_ = lean_ctor_get(v___x_54_, 0);
lean_inc(v_val_56_);
lean_dec_ref_known(v___x_54_, 1);
return v_val_56_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_leading___boxed(lean_object* v_xs_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_Lean_Omega_IntList_leading(v_xs_57_);
lean_dec(v_xs_57_);
return v_res_58_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0_spec__1(lean_object* v_a_59_, lean_object* v_a_60_){
_start:
{
if (lean_obj_tag(v_a_59_) == 0)
{
lean_object* v___x_61_; 
v___x_61_ = l_List_reverse___redArg(v_a_60_);
return v___x_61_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v___x_65_; uint8_t v_isShared_66_; uint8_t v_isSharedCheck_73_; 
v_head_62_ = lean_ctor_get(v_a_59_, 0);
v_tail_63_ = lean_ctor_get(v_a_59_, 1);
v_isSharedCheck_73_ = !lean_is_exclusive(v_a_59_);
if (v_isSharedCheck_73_ == 0)
{
v___x_65_ = v_a_59_;
v_isShared_66_ = v_isSharedCheck_73_;
goto v_resetjp_64_;
}
else
{
lean_inc(v_tail_63_);
lean_inc(v_head_62_);
lean_dec(v_a_59_);
v___x_65_ = lean_box(0);
v_isShared_66_ = v_isSharedCheck_73_;
goto v_resetjp_64_;
}
v_resetjp_64_:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_70_; 
v___x_67_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_68_ = lean_int_add(v___x_67_, v_head_62_);
lean_dec(v_head_62_);
if (v_isShared_66_ == 0)
{
lean_ctor_set(v___x_65_, 1, v_a_60_);
lean_ctor_set(v___x_65_, 0, v___x_68_);
v___x_70_ = v___x_65_;
goto v_reusejp_69_;
}
else
{
lean_object* v_reuseFailAlloc_72_; 
v_reuseFailAlloc_72_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_72_, 0, v___x_68_);
lean_ctor_set(v_reuseFailAlloc_72_, 1, v_a_60_);
v___x_70_ = v_reuseFailAlloc_72_;
goto v_reusejp_69_;
}
v_reusejp_69_:
{
v_a_59_ = v_tail_63_;
v_a_60_ = v___x_70_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0(lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
if (lean_obj_tag(v_a_74_) == 0)
{
lean_object* v___x_76_; 
v___x_76_ = l_List_reverse___redArg(v_a_75_);
return v___x_76_;
}
else
{
lean_object* v_head_77_; lean_object* v_tail_78_; lean_object* v___x_80_; uint8_t v_isShared_81_; uint8_t v_isSharedCheck_88_; 
v_head_77_ = lean_ctor_get(v_a_74_, 0);
v_tail_78_ = lean_ctor_get(v_a_74_, 1);
v_isSharedCheck_88_ = !lean_is_exclusive(v_a_74_);
if (v_isSharedCheck_88_ == 0)
{
v___x_80_ = v_a_74_;
v_isShared_81_ = v_isSharedCheck_88_;
goto v_resetjp_79_;
}
else
{
lean_inc(v_tail_78_);
lean_inc(v_head_77_);
lean_dec(v_a_74_);
v___x_80_ = lean_box(0);
v_isShared_81_ = v_isSharedCheck_88_;
goto v_resetjp_79_;
}
v_resetjp_79_:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_85_; 
v___x_82_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_83_ = lean_int_add(v___x_82_, v_head_77_);
lean_dec(v_head_77_);
if (v_isShared_81_ == 0)
{
lean_ctor_set(v___x_80_, 1, v_a_75_);
lean_ctor_set(v___x_80_, 0, v___x_83_);
v___x_85_ = v___x_80_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_83_);
lean_ctor_set(v_reuseFailAlloc_87_, 1, v_a_75_);
v___x_85_ = v_reuseFailAlloc_87_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
lean_object* v___x_86_; 
v___x_86_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0_spec__1(v_tail_78_, v___x_85_);
return v___x_86_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1_spec__3(lean_object* v_a_89_, lean_object* v_a_90_){
_start:
{
if (lean_obj_tag(v_a_89_) == 0)
{
lean_object* v___x_91_; 
v___x_91_ = l_List_reverse___redArg(v_a_90_);
return v___x_91_;
}
else
{
lean_object* v_head_92_; lean_object* v_tail_93_; lean_object* v___x_95_; uint8_t v_isShared_96_; uint8_t v_isSharedCheck_103_; 
v_head_92_ = lean_ctor_get(v_a_89_, 0);
v_tail_93_ = lean_ctor_get(v_a_89_, 1);
v_isSharedCheck_103_ = !lean_is_exclusive(v_a_89_);
if (v_isSharedCheck_103_ == 0)
{
v___x_95_ = v_a_89_;
v_isShared_96_ = v_isSharedCheck_103_;
goto v_resetjp_94_;
}
else
{
lean_inc(v_tail_93_);
lean_inc(v_head_92_);
lean_dec(v_a_89_);
v___x_95_ = lean_box(0);
v_isShared_96_ = v_isSharedCheck_103_;
goto v_resetjp_94_;
}
v_resetjp_94_:
{
lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_100_; 
v___x_97_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_98_ = lean_int_add(v_head_92_, v___x_97_);
lean_dec(v_head_92_);
if (v_isShared_96_ == 0)
{
lean_ctor_set(v___x_95_, 1, v_a_90_);
lean_ctor_set(v___x_95_, 0, v___x_98_);
v___x_100_ = v___x_95_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_102_; 
v_reuseFailAlloc_102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_102_, 0, v___x_98_);
lean_ctor_set(v_reuseFailAlloc_102_, 1, v_a_90_);
v___x_100_ = v_reuseFailAlloc_102_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
v_a_89_ = v_tail_93_;
v_a_90_ = v___x_100_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1(lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
if (lean_obj_tag(v_a_104_) == 0)
{
lean_object* v___x_106_; 
v___x_106_ = l_List_reverse___redArg(v_a_105_);
return v___x_106_;
}
else
{
lean_object* v_head_107_; lean_object* v_tail_108_; lean_object* v___x_110_; uint8_t v_isShared_111_; uint8_t v_isSharedCheck_118_; 
v_head_107_ = lean_ctor_get(v_a_104_, 0);
v_tail_108_ = lean_ctor_get(v_a_104_, 1);
v_isSharedCheck_118_ = !lean_is_exclusive(v_a_104_);
if (v_isSharedCheck_118_ == 0)
{
v___x_110_ = v_a_104_;
v_isShared_111_ = v_isSharedCheck_118_;
goto v_resetjp_109_;
}
else
{
lean_inc(v_tail_108_);
lean_inc(v_head_107_);
lean_dec(v_a_104_);
v___x_110_ = lean_box(0);
v_isShared_111_ = v_isSharedCheck_118_;
goto v_resetjp_109_;
}
v_resetjp_109_:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_115_; 
v___x_112_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_113_ = lean_int_add(v_head_107_, v___x_112_);
lean_dec(v_head_107_);
if (v_isShared_111_ == 0)
{
lean_ctor_set(v___x_110_, 1, v_a_105_);
lean_ctor_set(v___x_110_, 0, v___x_113_);
v___x_115_ = v___x_110_;
goto v_reusejp_114_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v___x_113_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v_a_105_);
v___x_115_ = v_reuseFailAlloc_117_;
goto v_reusejp_114_;
}
v_reusejp_114_:
{
lean_object* v___x_116_; 
v___x_116_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1_spec__3(v_tail_108_, v___x_115_);
return v___x_116_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(lean_object* v_x_119_, lean_object* v_x_120_){
_start:
{
if (lean_obj_tag(v_x_119_) == 0)
{
lean_object* v___x_121_; 
v___x_121_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__0(v_x_120_, v_x_119_);
return v___x_121_;
}
else
{
if (lean_obj_tag(v_x_120_) == 0)
{
lean_object* v___x_122_; 
v___x_122_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0_spec__1(v_x_119_, v_x_120_);
return v___x_122_;
}
else
{
lean_object* v_head_123_; lean_object* v_tail_124_; lean_object* v_head_125_; lean_object* v_tail_126_; lean_object* v___x_128_; uint8_t v_isShared_129_; uint8_t v_isSharedCheck_135_; 
v_head_123_ = lean_ctor_get(v_x_119_, 0);
lean_inc(v_head_123_);
v_tail_124_ = lean_ctor_get(v_x_119_, 1);
lean_inc(v_tail_124_);
lean_dec_ref_known(v_x_119_, 2);
v_head_125_ = lean_ctor_get(v_x_120_, 0);
v_tail_126_ = lean_ctor_get(v_x_120_, 1);
v_isSharedCheck_135_ = !lean_is_exclusive(v_x_120_);
if (v_isSharedCheck_135_ == 0)
{
v___x_128_ = v_x_120_;
v_isShared_129_ = v_isSharedCheck_135_;
goto v_resetjp_127_;
}
else
{
lean_inc(v_tail_126_);
lean_inc(v_head_125_);
lean_dec(v_x_120_);
v___x_128_ = lean_box(0);
v_isShared_129_ = v_isSharedCheck_135_;
goto v_resetjp_127_;
}
v_resetjp_127_:
{
lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v___x_133_; 
v___x_130_ = lean_int_add(v_head_123_, v_head_125_);
lean_dec(v_head_125_);
lean_dec(v_head_123_);
v___x_131_ = l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(v_tail_124_, v_tail_126_);
if (v_isShared_129_ == 0)
{
lean_ctor_set(v___x_128_, 1, v___x_131_);
lean_ctor_set(v___x_128_, 0, v___x_130_);
v___x_133_ = v___x_128_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___x_131_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_add(lean_object* v_xs_136_, lean_object* v_ys_137_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l_List_zipWithAll___at___00Lean_Omega_IntList_add_spec__0(v_xs_136_, v_ys_137_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_mulImpl(lean_object* v_x_141_, lean_object* v_x_142_){
_start:
{
if (lean_obj_tag(v_x_141_) == 0)
{
lean_dec(v_x_142_);
return v_x_141_;
}
else
{
if (lean_obj_tag(v_x_142_) == 0)
{
return v_x_142_;
}
else
{
lean_object* v_head_143_; lean_object* v_tail_144_; lean_object* v_head_145_; lean_object* v_tail_146_; lean_object* v___x_148_; uint8_t v_isShared_149_; uint8_t v_isSharedCheck_155_; 
v_head_143_ = lean_ctor_get(v_x_141_, 0);
v_tail_144_ = lean_ctor_get(v_x_141_, 1);
v_head_145_ = lean_ctor_get(v_x_142_, 0);
v_tail_146_ = lean_ctor_get(v_x_142_, 1);
v_isSharedCheck_155_ = !lean_is_exclusive(v_x_142_);
if (v_isSharedCheck_155_ == 0)
{
v___x_148_ = v_x_142_;
v_isShared_149_ = v_isSharedCheck_155_;
goto v_resetjp_147_;
}
else
{
lean_inc(v_tail_146_);
lean_inc(v_head_145_);
lean_dec(v_x_142_);
v___x_148_ = lean_box(0);
v_isShared_149_ = v_isSharedCheck_155_;
goto v_resetjp_147_;
}
v_resetjp_147_:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_153_; 
v___x_150_ = lean_int_mul(v_head_143_, v_head_145_);
lean_dec(v_head_145_);
v___x_151_ = l_Lean_Omega_IntList_mulImpl(v_tail_144_, v_tail_146_);
if (v_isShared_149_ == 0)
{
lean_ctor_set(v___x_148_, 1, v___x_151_);
lean_ctor_set(v___x_148_, 0, v___x_150_);
v___x_153_ = v___x_148_;
goto v_reusejp_152_;
}
else
{
lean_object* v_reuseFailAlloc_154_; 
v_reuseFailAlloc_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_154_, 0, v___x_150_);
lean_ctor_set(v_reuseFailAlloc_154_, 1, v___x_151_);
v___x_153_ = v_reuseFailAlloc_154_;
goto v_reusejp_152_;
}
v_reusejp_152_:
{
return v___x_153_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_mulImpl___boxed(lean_object* v_x_156_, lean_object* v_x_157_){
_start:
{
lean_object* v_res_158_; 
v_res_158_ = l_Lean_Omega_IntList_mulImpl(v_x_156_, v_x_157_);
lean_dec(v_x_156_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_neg_spec__0(lean_object* v_a_161_, lean_object* v_a_162_){
_start:
{
if (lean_obj_tag(v_a_161_) == 0)
{
lean_object* v___x_163_; 
v___x_163_ = l_List_reverse___redArg(v_a_162_);
return v___x_163_;
}
else
{
lean_object* v_head_164_; lean_object* v_tail_165_; lean_object* v___x_167_; uint8_t v_isShared_168_; uint8_t v_isSharedCheck_174_; 
v_head_164_ = lean_ctor_get(v_a_161_, 0);
v_tail_165_ = lean_ctor_get(v_a_161_, 1);
v_isSharedCheck_174_ = !lean_is_exclusive(v_a_161_);
if (v_isSharedCheck_174_ == 0)
{
v___x_167_ = v_a_161_;
v_isShared_168_ = v_isSharedCheck_174_;
goto v_resetjp_166_;
}
else
{
lean_inc(v_tail_165_);
lean_inc(v_head_164_);
lean_dec(v_a_161_);
v___x_167_ = lean_box(0);
v_isShared_168_ = v_isSharedCheck_174_;
goto v_resetjp_166_;
}
v_resetjp_166_:
{
lean_object* v___x_169_; lean_object* v___x_171_; 
v___x_169_ = lean_int_neg(v_head_164_);
lean_dec(v_head_164_);
if (v_isShared_168_ == 0)
{
lean_ctor_set(v___x_167_, 1, v_a_162_);
lean_ctor_set(v___x_167_, 0, v___x_169_);
v___x_171_ = v___x_167_;
goto v_reusejp_170_;
}
else
{
lean_object* v_reuseFailAlloc_173_; 
v_reuseFailAlloc_173_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_173_, 0, v___x_169_);
lean_ctor_set(v_reuseFailAlloc_173_, 1, v_a_162_);
v___x_171_ = v_reuseFailAlloc_173_;
goto v_reusejp_170_;
}
v_reusejp_170_:
{
v_a_161_ = v_tail_165_;
v_a_162_ = v___x_171_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_neg(lean_object* v_xs_175_){
_start:
{
lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_176_ = lean_box(0);
v___x_177_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_neg_spec__0(v_xs_175_, v___x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1_spec__3(lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
if (lean_obj_tag(v_a_180_) == 0)
{
lean_object* v___x_182_; 
v___x_182_ = l_List_reverse___redArg(v_a_181_);
return v___x_182_;
}
else
{
lean_object* v_head_183_; lean_object* v_tail_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_194_; 
v_head_183_ = lean_ctor_get(v_a_180_, 0);
v_tail_184_ = lean_ctor_get(v_a_180_, 1);
v_isSharedCheck_194_ = !lean_is_exclusive(v_a_180_);
if (v_isSharedCheck_194_ == 0)
{
v___x_186_ = v_a_180_;
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_tail_184_);
lean_inc(v_head_183_);
lean_dec(v_a_180_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_194_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_191_; 
v___x_188_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_189_ = lean_int_sub(v_head_183_, v___x_188_);
lean_dec(v_head_183_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 1, v_a_181_);
lean_ctor_set(v___x_186_, 0, v___x_189_);
v___x_191_ = v___x_186_;
goto v_reusejp_190_;
}
else
{
lean_object* v_reuseFailAlloc_193_; 
v_reuseFailAlloc_193_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_193_, 0, v___x_189_);
lean_ctor_set(v_reuseFailAlloc_193_, 1, v_a_181_);
v___x_191_ = v_reuseFailAlloc_193_;
goto v_reusejp_190_;
}
v_reusejp_190_:
{
v_a_180_ = v_tail_184_;
v_a_181_ = v___x_191_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1(lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
if (lean_obj_tag(v_a_195_) == 0)
{
lean_object* v___x_197_; 
v___x_197_ = l_List_reverse___redArg(v_a_196_);
return v___x_197_;
}
else
{
lean_object* v_head_198_; lean_object* v_tail_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_209_; 
v_head_198_ = lean_ctor_get(v_a_195_, 0);
v_tail_199_ = lean_ctor_get(v_a_195_, 1);
v_isSharedCheck_209_ = !lean_is_exclusive(v_a_195_);
if (v_isSharedCheck_209_ == 0)
{
v___x_201_ = v_a_195_;
v_isShared_202_ = v_isSharedCheck_209_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_tail_199_);
lean_inc(v_head_198_);
lean_dec(v_a_195_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_209_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_206_; 
v___x_203_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_204_ = lean_int_sub(v_head_198_, v___x_203_);
lean_dec(v_head_198_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 1, v_a_196_);
lean_ctor_set(v___x_201_, 0, v___x_204_);
v___x_206_ = v___x_201_;
goto v_reusejp_205_;
}
else
{
lean_object* v_reuseFailAlloc_208_; 
v_reuseFailAlloc_208_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_208_, 0, v___x_204_);
lean_ctor_set(v_reuseFailAlloc_208_, 1, v_a_196_);
v___x_206_ = v_reuseFailAlloc_208_;
goto v_reusejp_205_;
}
v_reusejp_205_:
{
lean_object* v___x_207_; 
v___x_207_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1_spec__3(v_tail_199_, v___x_206_);
return v___x_207_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0_spec__1(lean_object* v_a_210_, lean_object* v_a_211_){
_start:
{
if (lean_obj_tag(v_a_210_) == 0)
{
lean_object* v___x_212_; 
v___x_212_ = l_List_reverse___redArg(v_a_211_);
return v___x_212_;
}
else
{
lean_object* v_head_213_; lean_object* v_tail_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_224_; 
v_head_213_ = lean_ctor_get(v_a_210_, 0);
v_tail_214_ = lean_ctor_get(v_a_210_, 1);
v_isSharedCheck_224_ = !lean_is_exclusive(v_a_210_);
if (v_isSharedCheck_224_ == 0)
{
v___x_216_ = v_a_210_;
v_isShared_217_ = v_isSharedCheck_224_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_tail_214_);
lean_inc(v_head_213_);
lean_dec(v_a_210_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_224_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_221_; 
v___x_218_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_219_ = lean_int_sub(v___x_218_, v_head_213_);
lean_dec(v_head_213_);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 1, v_a_211_);
lean_ctor_set(v___x_216_, 0, v___x_219_);
v___x_221_ = v___x_216_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v___x_219_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_a_211_);
v___x_221_ = v_reuseFailAlloc_223_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
v_a_210_ = v_tail_214_;
v_a_211_ = v___x_221_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0(lean_object* v_a_225_, lean_object* v_a_226_){
_start:
{
if (lean_obj_tag(v_a_225_) == 0)
{
lean_object* v___x_227_; 
v___x_227_ = l_List_reverse___redArg(v_a_226_);
return v___x_227_;
}
else
{
lean_object* v_head_228_; lean_object* v_tail_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_239_; 
v_head_228_ = lean_ctor_get(v_a_225_, 0);
v_tail_229_ = lean_ctor_get(v_a_225_, 1);
v_isSharedCheck_239_ = !lean_is_exclusive(v_a_225_);
if (v_isSharedCheck_239_ == 0)
{
v___x_231_ = v_a_225_;
v_isShared_232_ = v_isSharedCheck_239_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_tail_229_);
lean_inc(v_head_228_);
lean_dec(v_a_225_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_239_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_233_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_234_ = lean_int_sub(v___x_233_, v_head_228_);
lean_dec(v_head_228_);
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 1, v_a_226_);
lean_ctor_set(v___x_231_, 0, v___x_234_);
v___x_236_ = v___x_231_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_234_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_a_226_);
v___x_236_ = v_reuseFailAlloc_238_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
lean_object* v___x_237_; 
v___x_237_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0_spec__1(v_tail_229_, v___x_236_);
return v___x_237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(lean_object* v_x_240_, lean_object* v_x_241_){
_start:
{
if (lean_obj_tag(v_x_240_) == 0)
{
lean_object* v___x_242_; 
v___x_242_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__0(v_x_241_, v_x_240_);
return v___x_242_;
}
else
{
if (lean_obj_tag(v_x_241_) == 0)
{
lean_object* v___x_243_; 
v___x_243_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0_spec__1(v_x_240_, v_x_241_);
return v___x_243_;
}
else
{
lean_object* v_head_244_; lean_object* v_tail_245_; lean_object* v_head_246_; lean_object* v_tail_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_256_; 
v_head_244_ = lean_ctor_get(v_x_240_, 0);
lean_inc(v_head_244_);
v_tail_245_ = lean_ctor_get(v_x_240_, 1);
lean_inc(v_tail_245_);
lean_dec_ref_known(v_x_240_, 2);
v_head_246_ = lean_ctor_get(v_x_241_, 0);
v_tail_247_ = lean_ctor_get(v_x_241_, 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v_x_241_);
if (v_isSharedCheck_256_ == 0)
{
v___x_249_ = v_x_241_;
v_isShared_250_ = v_isSharedCheck_256_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_tail_247_);
lean_inc(v_head_246_);
lean_dec(v_x_241_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_256_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_251_ = lean_int_sub(v_head_244_, v_head_246_);
lean_dec(v_head_246_);
lean_dec(v_head_244_);
v___x_252_ = l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(v_tail_245_, v_tail_247_);
if (v_isShared_250_ == 0)
{
lean_ctor_set(v___x_249_, 1, v___x_252_);
lean_ctor_set(v___x_249_, 0, v___x_251_);
v___x_254_ = v___x_249_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v___x_252_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sub(lean_object* v_xs_257_, lean_object* v_ys_258_){
_start:
{
lean_object* v___x_259_; 
v___x_259_ = l_List_zipWithAll___at___00Lean_Omega_IntList_sub_spec__0(v_xs_257_, v_ys_258_);
return v___x_259_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(lean_object* v_i_262_, lean_object* v_a_263_, lean_object* v_a_264_){
_start:
{
if (lean_obj_tag(v_a_263_) == 0)
{
lean_object* v___x_265_; 
v___x_265_ = l_List_reverse___redArg(v_a_264_);
return v___x_265_;
}
else
{
lean_object* v_head_266_; lean_object* v_tail_267_; lean_object* v___x_269_; uint8_t v_isShared_270_; uint8_t v_isSharedCheck_276_; 
v_head_266_ = lean_ctor_get(v_a_263_, 0);
v_tail_267_ = lean_ctor_get(v_a_263_, 1);
v_isSharedCheck_276_ = !lean_is_exclusive(v_a_263_);
if (v_isSharedCheck_276_ == 0)
{
v___x_269_ = v_a_263_;
v_isShared_270_ = v_isSharedCheck_276_;
goto v_resetjp_268_;
}
else
{
lean_inc(v_tail_267_);
lean_inc(v_head_266_);
lean_dec(v_a_263_);
v___x_269_ = lean_box(0);
v_isShared_270_ = v_isSharedCheck_276_;
goto v_resetjp_268_;
}
v_resetjp_268_:
{
lean_object* v___x_271_; lean_object* v___x_273_; 
v___x_271_ = lean_int_mul(v_i_262_, v_head_266_);
lean_dec(v_head_266_);
if (v_isShared_270_ == 0)
{
lean_ctor_set(v___x_269_, 1, v_a_264_);
lean_ctor_set(v___x_269_, 0, v___x_271_);
v___x_273_ = v___x_269_;
goto v_reusejp_272_;
}
else
{
lean_object* v_reuseFailAlloc_275_; 
v_reuseFailAlloc_275_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_275_, 0, v___x_271_);
lean_ctor_set(v_reuseFailAlloc_275_, 1, v_a_264_);
v___x_273_ = v_reuseFailAlloc_275_;
goto v_reusejp_272_;
}
v_reusejp_272_:
{
v_a_263_ = v_tail_267_;
v_a_264_ = v___x_273_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0___boxed(lean_object* v_i_277_, lean_object* v_a_278_, lean_object* v_a_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(v_i_277_, v_a_278_, v_a_279_);
lean_dec(v_i_277_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_smul(lean_object* v_xs_281_, lean_object* v_i_282_){
_start:
{
lean_object* v___x_283_; lean_object* v___x_284_; 
v___x_283_ = lean_box(0);
v___x_284_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_smul_spec__0(v_i_282_, v_xs_281_, v___x_283_);
return v___x_284_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_smul___boxed(lean_object* v_xs_285_, lean_object* v_i_286_){
_start:
{
lean_object* v_res_287_; 
v_res_287_ = l_Lean_Omega_IntList_smul(v_xs_285_, v_i_286_);
lean_dec(v_i_286_);
return v_res_287_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_instHMulInt___lam__0(lean_object* v_i_288_, lean_object* v_xs_289_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Lean_Omega_IntList_smul(v_xs_289_, v_i_288_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_instHMulInt___lam__0___boxed(lean_object* v_i_291_, lean_object* v_xs_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_Omega_IntList_instHMulInt___lam__0(v_i_291_, v_xs_292_);
lean_dec(v_i_291_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(lean_object* v_a_296_, lean_object* v_b_297_, lean_object* v_a_298_, lean_object* v_a_299_){
_start:
{
if (lean_obj_tag(v_a_298_) == 0)
{
lean_object* v___x_300_; 
v___x_300_ = l_List_reverse___redArg(v_a_299_);
return v___x_300_;
}
else
{
lean_object* v_head_301_; lean_object* v_tail_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_314_; 
v_head_301_ = lean_ctor_get(v_a_298_, 0);
v_tail_302_ = lean_ctor_get(v_a_298_, 1);
v_isSharedCheck_314_ = !lean_is_exclusive(v_a_298_);
if (v_isSharedCheck_314_ == 0)
{
v___x_304_ = v_a_298_;
v_isShared_305_ = v_isSharedCheck_314_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_tail_302_);
lean_inc(v_head_301_);
lean_dec(v_a_298_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_314_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_311_; 
v___x_306_ = lean_int_mul(v_a_296_, v_head_301_);
lean_dec(v_head_301_);
v___x_307_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_308_ = lean_int_mul(v_b_297_, v___x_307_);
v___x_309_ = lean_int_add(v___x_306_, v___x_308_);
lean_dec(v___x_308_);
lean_dec(v___x_306_);
if (v_isShared_305_ == 0)
{
lean_ctor_set(v___x_304_, 1, v_a_299_);
lean_ctor_set(v___x_304_, 0, v___x_309_);
v___x_311_ = v___x_304_;
goto v_reusejp_310_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v___x_309_);
lean_ctor_set(v_reuseFailAlloc_313_, 1, v_a_299_);
v___x_311_ = v_reuseFailAlloc_313_;
goto v_reusejp_310_;
}
v_reusejp_310_:
{
v_a_298_ = v_tail_302_;
v_a_299_ = v___x_311_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3___boxed(lean_object* v_a_315_, lean_object* v_b_316_, lean_object* v_a_317_, lean_object* v_a_318_){
_start:
{
lean_object* v_res_319_; 
v_res_319_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(v_a_315_, v_b_316_, v_a_317_, v_a_318_);
lean_dec(v_b_316_);
lean_dec(v_a_315_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(lean_object* v_a_320_, lean_object* v_b_321_, lean_object* v_a_322_, lean_object* v_a_323_){
_start:
{
if (lean_obj_tag(v_a_322_) == 0)
{
lean_object* v___x_324_; 
v___x_324_ = l_List_reverse___redArg(v_a_323_);
return v___x_324_;
}
else
{
lean_object* v_head_325_; lean_object* v_tail_326_; lean_object* v___x_328_; uint8_t v_isShared_329_; uint8_t v_isSharedCheck_338_; 
v_head_325_ = lean_ctor_get(v_a_322_, 0);
v_tail_326_ = lean_ctor_get(v_a_322_, 1);
v_isSharedCheck_338_ = !lean_is_exclusive(v_a_322_);
if (v_isSharedCheck_338_ == 0)
{
v___x_328_ = v_a_322_;
v_isShared_329_ = v_isSharedCheck_338_;
goto v_resetjp_327_;
}
else
{
lean_inc(v_tail_326_);
lean_inc(v_head_325_);
lean_dec(v_a_322_);
v___x_328_ = lean_box(0);
v_isShared_329_ = v_isSharedCheck_338_;
goto v_resetjp_327_;
}
v_resetjp_327_:
{
lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_335_; 
v___x_330_ = lean_int_mul(v_a_320_, v_head_325_);
lean_dec(v_head_325_);
v___x_331_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_332_ = lean_int_mul(v_b_321_, v___x_331_);
v___x_333_ = lean_int_add(v___x_330_, v___x_332_);
lean_dec(v___x_332_);
lean_dec(v___x_330_);
if (v_isShared_329_ == 0)
{
lean_ctor_set(v___x_328_, 1, v_a_323_);
lean_ctor_set(v___x_328_, 0, v___x_333_);
v___x_335_ = v___x_328_;
goto v_reusejp_334_;
}
else
{
lean_object* v_reuseFailAlloc_337_; 
v_reuseFailAlloc_337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_337_, 0, v___x_333_);
lean_ctor_set(v_reuseFailAlloc_337_, 1, v_a_323_);
v___x_335_ = v_reuseFailAlloc_337_;
goto v_reusejp_334_;
}
v_reusejp_334_:
{
lean_object* v___x_336_; 
v___x_336_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1_spec__3(v_a_320_, v_b_321_, v_tail_326_, v___x_335_);
return v___x_336_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1___boxed(lean_object* v_a_339_, lean_object* v_b_340_, lean_object* v_a_341_, lean_object* v_a_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(v_a_339_, v_b_340_, v_a_341_, v_a_342_);
lean_dec(v_b_340_);
lean_dec(v_a_339_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(lean_object* v_a_344_, lean_object* v_b_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
if (lean_obj_tag(v_a_346_) == 0)
{
lean_object* v___x_348_; 
v___x_348_ = l_List_reverse___redArg(v_a_347_);
return v___x_348_;
}
else
{
lean_object* v_head_349_; lean_object* v_tail_350_; lean_object* v___x_352_; uint8_t v_isShared_353_; uint8_t v_isSharedCheck_362_; 
v_head_349_ = lean_ctor_get(v_a_346_, 0);
v_tail_350_ = lean_ctor_get(v_a_346_, 1);
v_isSharedCheck_362_ = !lean_is_exclusive(v_a_346_);
if (v_isSharedCheck_362_ == 0)
{
v___x_352_ = v_a_346_;
v_isShared_353_ = v_isSharedCheck_362_;
goto v_resetjp_351_;
}
else
{
lean_inc(v_tail_350_);
lean_inc(v_head_349_);
lean_dec(v_a_346_);
v___x_352_ = lean_box(0);
v_isShared_353_ = v_isSharedCheck_362_;
goto v_resetjp_351_;
}
v_resetjp_351_:
{
lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_359_; 
v___x_354_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_355_ = lean_int_mul(v_a_344_, v___x_354_);
v___x_356_ = lean_int_mul(v_b_345_, v_head_349_);
lean_dec(v_head_349_);
v___x_357_ = lean_int_add(v___x_355_, v___x_356_);
lean_dec(v___x_356_);
lean_dec(v___x_355_);
if (v_isShared_353_ == 0)
{
lean_ctor_set(v___x_352_, 1, v_a_347_);
lean_ctor_set(v___x_352_, 0, v___x_357_);
v___x_359_ = v___x_352_;
goto v_reusejp_358_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v___x_357_);
lean_ctor_set(v_reuseFailAlloc_361_, 1, v_a_347_);
v___x_359_ = v_reuseFailAlloc_361_;
goto v_reusejp_358_;
}
v_reusejp_358_:
{
v_a_346_ = v_tail_350_;
v_a_347_ = v___x_359_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1___boxed(lean_object* v_a_363_, lean_object* v_b_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(v_a_363_, v_b_364_, v_a_365_, v_a_366_);
lean_dec(v_b_364_);
lean_dec(v_a_363_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(lean_object* v_a_368_, lean_object* v_b_369_, lean_object* v_a_370_, lean_object* v_a_371_){
_start:
{
if (lean_obj_tag(v_a_370_) == 0)
{
lean_object* v___x_372_; 
v___x_372_ = l_List_reverse___redArg(v_a_371_);
return v___x_372_;
}
else
{
lean_object* v_head_373_; lean_object* v_tail_374_; lean_object* v___x_376_; uint8_t v_isShared_377_; uint8_t v_isSharedCheck_386_; 
v_head_373_ = lean_ctor_get(v_a_370_, 0);
v_tail_374_ = lean_ctor_get(v_a_370_, 1);
v_isSharedCheck_386_ = !lean_is_exclusive(v_a_370_);
if (v_isSharedCheck_386_ == 0)
{
v___x_376_ = v_a_370_;
v_isShared_377_ = v_isSharedCheck_386_;
goto v_resetjp_375_;
}
else
{
lean_inc(v_tail_374_);
lean_inc(v_head_373_);
lean_dec(v_a_370_);
v___x_376_ = lean_box(0);
v_isShared_377_ = v_isSharedCheck_386_;
goto v_resetjp_375_;
}
v_resetjp_375_:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_383_; 
v___x_378_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
v___x_379_ = lean_int_mul(v_a_368_, v___x_378_);
v___x_380_ = lean_int_mul(v_b_369_, v_head_373_);
lean_dec(v_head_373_);
v___x_381_ = lean_int_add(v___x_379_, v___x_380_);
lean_dec(v___x_380_);
lean_dec(v___x_379_);
if (v_isShared_377_ == 0)
{
lean_ctor_set(v___x_376_, 1, v_a_371_);
lean_ctor_set(v___x_376_, 0, v___x_381_);
v___x_383_ = v___x_376_;
goto v_reusejp_382_;
}
else
{
lean_object* v_reuseFailAlloc_385_; 
v_reuseFailAlloc_385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_385_, 0, v___x_381_);
lean_ctor_set(v_reuseFailAlloc_385_, 1, v_a_371_);
v___x_383_ = v_reuseFailAlloc_385_;
goto v_reusejp_382_;
}
v_reusejp_382_:
{
lean_object* v___x_384_; 
v___x_384_ = l_List_mapTR_loop___at___00List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0_spec__1(v_a_368_, v_b_369_, v_tail_374_, v___x_383_);
return v___x_384_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0___boxed(lean_object* v_a_387_, lean_object* v_b_388_, lean_object* v_a_389_, lean_object* v_a_390_){
_start:
{
lean_object* v_res_391_; 
v_res_391_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(v_a_387_, v_b_388_, v_a_389_, v_a_390_);
lean_dec(v_b_388_);
lean_dec(v_a_387_);
return v_res_391_;
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(lean_object* v_a_392_, lean_object* v_b_393_, lean_object* v_x_394_, lean_object* v_x_395_){
_start:
{
if (lean_obj_tag(v_x_394_) == 0)
{
lean_object* v___x_396_; 
v___x_396_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__0(v_a_392_, v_b_393_, v_x_395_, v_x_394_);
return v___x_396_;
}
else
{
if (lean_obj_tag(v_x_395_) == 0)
{
lean_object* v___x_397_; 
v___x_397_ = l_List_mapTR_loop___at___00List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0_spec__1(v_a_392_, v_b_393_, v_x_394_, v_x_395_);
return v___x_397_;
}
else
{
lean_object* v_head_398_; lean_object* v_tail_399_; lean_object* v_head_400_; lean_object* v_tail_401_; lean_object* v___x_403_; uint8_t v_isShared_404_; uint8_t v_isSharedCheck_412_; 
v_head_398_ = lean_ctor_get(v_x_394_, 0);
lean_inc(v_head_398_);
v_tail_399_ = lean_ctor_get(v_x_394_, 1);
lean_inc(v_tail_399_);
lean_dec_ref_known(v_x_394_, 2);
v_head_400_ = lean_ctor_get(v_x_395_, 0);
v_tail_401_ = lean_ctor_get(v_x_395_, 1);
v_isSharedCheck_412_ = !lean_is_exclusive(v_x_395_);
if (v_isSharedCheck_412_ == 0)
{
v___x_403_ = v_x_395_;
v_isShared_404_ = v_isSharedCheck_412_;
goto v_resetjp_402_;
}
else
{
lean_inc(v_tail_401_);
lean_inc(v_head_400_);
lean_dec(v_x_395_);
v___x_403_ = lean_box(0);
v_isShared_404_ = v_isSharedCheck_412_;
goto v_resetjp_402_;
}
v_resetjp_402_:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_410_; 
v___x_405_ = lean_int_mul(v_a_392_, v_head_398_);
lean_dec(v_head_398_);
v___x_406_ = lean_int_mul(v_b_393_, v_head_400_);
lean_dec(v_head_400_);
v___x_407_ = lean_int_add(v___x_405_, v___x_406_);
lean_dec(v___x_406_);
lean_dec(v___x_405_);
v___x_408_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_392_, v_b_393_, v_tail_399_, v_tail_401_);
if (v_isShared_404_ == 0)
{
lean_ctor_set(v___x_403_, 1, v___x_408_);
lean_ctor_set(v___x_403_, 0, v___x_407_);
v___x_410_ = v___x_403_;
goto v_reusejp_409_;
}
else
{
lean_object* v_reuseFailAlloc_411_; 
v_reuseFailAlloc_411_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_411_, 0, v___x_407_);
lean_ctor_set(v_reuseFailAlloc_411_, 1, v___x_408_);
v___x_410_ = v_reuseFailAlloc_411_;
goto v_reusejp_409_;
}
v_reusejp_409_:
{
return v___x_410_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0___boxed(lean_object* v_a_413_, lean_object* v_b_414_, lean_object* v_x_415_, lean_object* v_x_416_){
_start:
{
lean_object* v_res_417_; 
v_res_417_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_413_, v_b_414_, v_x_415_, v_x_416_);
lean_dec(v_b_414_);
lean_dec(v_a_413_);
return v_res_417_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_combo(lean_object* v_a_418_, lean_object* v_xs_419_, lean_object* v_b_420_, lean_object* v_ys_421_){
_start:
{
lean_object* v___x_422_; 
v___x_422_ = l_List_zipWithAll___at___00Lean_Omega_IntList_combo_spec__0(v_a_418_, v_b_420_, v_xs_419_, v_ys_421_);
return v___x_422_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_combo___boxed(lean_object* v_a_423_, lean_object* v_xs_424_, lean_object* v_b_425_, lean_object* v_ys_426_){
_start:
{
lean_object* v_res_427_; 
v_res_427_ = l_Lean_Omega_IntList_combo(v_a_423_, v_xs_424_, v_b_425_, v_ys_426_);
lean_dec(v_b_425_);
lean_dec(v_a_423_);
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sumImpl(lean_object* v_x_428_){
_start:
{
if (lean_obj_tag(v_x_428_) == 0)
{
lean_object* v___x_429_; 
v___x_429_ = lean_obj_once(&l_Lean_Omega_IntList_get___closed__0, &l_Lean_Omega_IntList_get___closed__0_once, _init_l_Lean_Omega_IntList_get___closed__0);
return v___x_429_;
}
else
{
lean_object* v_head_430_; lean_object* v_tail_431_; lean_object* v___x_432_; lean_object* v___x_433_; 
v_head_430_ = lean_ctor_get(v_x_428_, 0);
v_tail_431_ = lean_ctor_get(v_x_428_, 1);
v___x_432_ = l_Lean_Omega_IntList_sumImpl(v_tail_431_);
v___x_433_ = lean_int_add(v_head_430_, v___x_432_);
lean_dec(v___x_432_);
return v___x_433_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sumImpl___boxed(lean_object* v_x_434_){
_start:
{
lean_object* v_res_435_; 
v_res_435_ = l_Lean_Omega_IntList_sumImpl(v_x_434_);
lean_dec(v_x_434_);
return v_res_435_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_dot(lean_object* v_xs_436_, lean_object* v_ys_437_){
_start:
{
lean_object* v___x_438_; lean_object* v___x_439_; 
v___x_438_ = l_Lean_Omega_IntList_mulImpl(v_xs_436_, v_ys_437_);
v___x_439_ = l_Lean_Omega_IntList_sumImpl(v___x_438_);
lean_dec(v___x_438_);
return v___x_439_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_dot___boxed(lean_object* v_xs_440_, lean_object* v_ys_441_){
_start:
{
lean_object* v_res_442_; 
v_res_442_ = l_Lean_Omega_IntList_dot(v_xs_440_, v_ys_441_);
lean_dec(v_xs_440_);
return v_res_442_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(lean_object* v_g_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
if (lean_obj_tag(v_a_444_) == 0)
{
lean_object* v___x_446_; 
v___x_446_ = l_List_reverse___redArg(v_a_445_);
return v___x_446_;
}
else
{
lean_object* v_head_447_; lean_object* v_tail_448_; lean_object* v___x_450_; uint8_t v_isShared_451_; uint8_t v_isSharedCheck_457_; 
v_head_447_ = lean_ctor_get(v_a_444_, 0);
v_tail_448_ = lean_ctor_get(v_a_444_, 1);
v_isSharedCheck_457_ = !lean_is_exclusive(v_a_444_);
if (v_isSharedCheck_457_ == 0)
{
v___x_450_ = v_a_444_;
v_isShared_451_ = v_isSharedCheck_457_;
goto v_resetjp_449_;
}
else
{
lean_inc(v_tail_448_);
lean_inc(v_head_447_);
lean_dec(v_a_444_);
v___x_450_ = lean_box(0);
v_isShared_451_ = v_isSharedCheck_457_;
goto v_resetjp_449_;
}
v_resetjp_449_:
{
lean_object* v___x_452_; lean_object* v___x_454_; 
v___x_452_ = lean_int_ediv(v_head_447_, v_g_443_);
lean_dec(v_head_447_);
if (v_isShared_451_ == 0)
{
lean_ctor_set(v___x_450_, 1, v_a_445_);
lean_ctor_set(v___x_450_, 0, v___x_452_);
v___x_454_ = v___x_450_;
goto v_reusejp_453_;
}
else
{
lean_object* v_reuseFailAlloc_456_; 
v_reuseFailAlloc_456_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_456_, 0, v___x_452_);
lean_ctor_set(v_reuseFailAlloc_456_, 1, v_a_445_);
v___x_454_ = v_reuseFailAlloc_456_;
goto v_reusejp_453_;
}
v_reusejp_453_:
{
v_a_444_ = v_tail_448_;
v_a_445_ = v___x_454_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0___boxed(lean_object* v_g_458_, lean_object* v_a_459_, lean_object* v_a_460_){
_start:
{
lean_object* v_res_461_; 
v_res_461_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(v_g_458_, v_a_459_, v_a_460_);
lean_dec(v_g_458_);
return v_res_461_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sdiv(lean_object* v_xs_462_, lean_object* v_g_463_){
_start:
{
lean_object* v___x_464_; lean_object* v___x_465_; 
v___x_464_ = lean_box(0);
v___x_465_ = l_List_mapTR_loop___at___00Lean_Omega_IntList_sdiv_spec__0(v_g_463_, v_xs_462_, v___x_464_);
return v___x_465_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_sdiv___boxed(lean_object* v_xs_466_, lean_object* v_g_467_){
_start:
{
lean_object* v_res_468_; 
v_res_468_ = l_Lean_Omega_IntList_sdiv(v_xs_466_, v_g_467_);
lean_dec(v_g_467_);
return v_res_468_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_gcdImpl(lean_object* v_x_469_){
_start:
{
if (lean_obj_tag(v_x_469_) == 0)
{
lean_object* v___x_470_; 
v___x_470_ = lean_unsigned_to_nat(0u);
return v___x_470_;
}
else
{
lean_object* v_head_471_; lean_object* v_tail_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; 
v_head_471_ = lean_ctor_get(v_x_469_, 0);
v_tail_472_ = lean_ctor_get(v_x_469_, 1);
v___x_473_ = lean_nat_abs(v_head_471_);
v___x_474_ = l_Lean_Omega_IntList_gcdImpl(v_tail_472_);
v___x_475_ = lean_nat_gcd(v___x_473_, v___x_474_);
lean_dec(v___x_474_);
lean_dec(v___x_473_);
return v___x_475_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_gcdImpl___boxed(lean_object* v_x_476_){
_start:
{
lean_object* v_res_477_; 
v_res_477_ = l_Lean_Omega_IntList_gcdImpl(v_x_476_);
lean_dec(v_x_476_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod___lam__0(lean_object* v_m_478_, lean_object* v_x_479_){
_start:
{
lean_object* v___x_480_; 
v___x_480_ = l_Int_bmod(v_x_479_, v_m_478_);
return v___x_480_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod___lam__0___boxed(lean_object* v_m_481_, lean_object* v_x_482_){
_start:
{
lean_object* v_res_483_; 
v_res_483_ = l_Lean_Omega_IntList_bmod___lam__0(v_m_481_, v_x_482_);
lean_dec(v_x_482_);
return v_res_483_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod(lean_object* v_x_484_, lean_object* v_m_485_){
_start:
{
lean_object* v___f_486_; lean_object* v___x_487_; lean_object* v___x_488_; 
v___f_486_ = lean_alloc_closure((void*)(l_Lean_Omega_IntList_bmod___lam__0___boxed), 2, 1);
lean_closure_set(v___f_486_, 0, v_m_485_);
v___x_487_ = lean_box(0);
v___x_488_ = l_List_mapTR_loop___redArg(v___f_486_, v_x_484_, v___x_487_);
return v___x_488_;
}
}
LEAN_EXPORT lean_object* l_Lean_Omega_IntList_bmod__dot__sub__dot__bmod(lean_object* v_m_489_, lean_object* v_a_490_, lean_object* v_b_491_){
_start:
{
lean_object* v___f_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; 
lean_inc(v_m_489_);
v___f_492_ = lean_alloc_closure((void*)(l_Lean_Omega_IntList_bmod___lam__0___boxed), 2, 1);
lean_closure_set(v___f_492_, 0, v_m_489_);
lean_inc(v_b_491_);
v___x_493_ = l_Lean_Omega_IntList_dot(v_a_490_, v_b_491_);
v___x_494_ = l_Int_bmod(v___x_493_, v_m_489_);
lean_dec(v___x_493_);
v___x_495_ = lean_box(0);
v___x_496_ = l_List_mapTR_loop___redArg(v___f_492_, v_a_490_, v___x_495_);
v___x_497_ = l_Lean_Omega_IntList_dot(v___x_496_, v_b_491_);
lean_dec(v___x_496_);
v___x_498_ = lean_int_sub(v___x_494_, v___x_497_);
lean_dec(v___x_497_);
lean_dec(v___x_494_);
return v___x_498_;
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
