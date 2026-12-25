// Lean compiler output
// Module: Init.Data.Dyadic.Basic
// Imports: public import Init.Data.Int.Bitwise.Lemmas public import Init.Data.Order.Classes public import Init.Data.Ord.Basic public import Init.Data.Rat.Basic import Init.ByCases import Init.Data.Int.DivMod.Lemmas import Init.Data.Int.Pow import Init.Data.Nat.Bitwise.Lemmas import Init.Data.Option.Lemmas import Init.Data.Rat.Lemmas import Init.Omega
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
lean_object* l_Rat_ofInt(lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
lean_object* lean_int_trailing_zeros(lean_object*);
lean_object* l_Int_shiftRight(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
lean_object* l_Int_shiftLeft(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
lean_object* lean_int_neg(lean_object*);
lean_object* lean_int_ediv(lean_object*, lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_zero_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_zero_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ofOdd_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ofOdd_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqDyadic_decEq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableEqDyadic_decEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instDecidableEqDyadic(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instDecidableEqDyadic___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Dyadic_ofIntWithPrec_spec__0(lean_object*);
static lean_once_cell_t l_Dyadic_ofIntWithPrec___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Dyadic_ofIntWithPrec___closed__0;
LEAN_EXPORT lean_object* l_Dyadic_ofIntWithPrec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ofIntWithPrec___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ofInt(lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ofInt___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_instOfNat(lean_object*);
static const lean_closure_object l_Dyadic_instIntCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_ofInt___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instIntCast___closed__0 = (const lean_object*)&l_Dyadic_instIntCast___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instIntCast = (const lean_object*)&l_Dyadic_instIntCast___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_instNatCast___lam__0(lean_object*);
static const lean_closure_object l_Dyadic_instNatCast___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_instNatCast___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instNatCast___closed__0 = (const lean_object*)&l_Dyadic_instNatCast___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instNatCast = (const lean_object*)&l_Dyadic_instNatCast___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_add(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instAdd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_add, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instAdd___closed__0 = (const lean_object*)&l_Dyadic_instAdd___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instAdd = (const lean_object*)&l_Dyadic_instAdd___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_mul___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instMul___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_mul___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instMul___closed__0 = (const lean_object*)&l_Dyadic_instMul___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instMul = (const lean_object*)&l_Dyadic_instMul___closed__0_value;
static lean_once_cell_t l_Dyadic_pow___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Dyadic_pow___closed__0;
static lean_once_cell_t l_Dyadic_pow___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Dyadic_pow___closed__1;
static lean_once_cell_t l_Dyadic_pow___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Dyadic_pow___closed__2;
LEAN_EXPORT lean_object* l_Dyadic_pow(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instPowNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_pow, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instPowNat___closed__0 = (const lean_object*)&l_Dyadic_instPowNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instPowNat = (const lean_object*)&l_Dyadic_instPowNat___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_neg(lean_object*);
static const lean_closure_object l_Dyadic_instNeg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_neg, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instNeg___closed__0 = (const lean_object*)&l_Dyadic_instNeg___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instNeg = (const lean_object*)&l_Dyadic_instNeg___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_sub(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instSub___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_sub, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instSub___closed__0 = (const lean_object*)&l_Dyadic_instSub___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instSub = (const lean_object*)&l_Dyadic_instSub___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_shiftLeft(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_shiftLeft___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_shiftRight(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_shiftRight___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instHShiftLeftInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_shiftLeft___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instHShiftLeftInt___closed__0 = (const lean_object*)&l_Dyadic_instHShiftLeftInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instHShiftLeftInt = (const lean_object*)&l_Dyadic_instHShiftLeftInt___closed__0_value;
static const lean_closure_object l_Dyadic_instHShiftRightInt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_shiftRight___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instHShiftRightInt___closed__0 = (const lean_object*)&l_Dyadic_instHShiftRightInt___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instHShiftRightInt = (const lean_object*)&l_Dyadic_instHShiftRightInt___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_instHShiftLeftNat___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instHShiftLeftNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_instHShiftLeftNat___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instHShiftLeftNat___closed__0 = (const lean_object*)&l_Dyadic_instHShiftLeftNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instHShiftLeftNat = (const lean_object*)&l_Dyadic_instHShiftLeftNat___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_instHShiftRightNat___lam__0(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instHShiftRightNat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_instHShiftRightNat___lam__0, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instHShiftRightNat___closed__0 = (const lean_object*)&l_Dyadic_instHShiftRightNat___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instHShiftRightNat = (const lean_object*)&l_Dyadic_instHShiftRightNat___closed__0_value;
LEAN_EXPORT lean_object* l_Int_cast___at___00Dyadic_toRat_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Nat_cast___at___00Dyadic_toRat_spec__0(lean_object*);
static lean_once_cell_t l_Dyadic_toRat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Dyadic_toRat___closed__0;
LEAN_EXPORT lean_object* l_Dyadic_toRat(lean_object*);
static const lean_closure_object l_Dyadic_instCoeRat___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_toRat, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instCoeRat___closed__0 = (const lean_object*)&l_Dyadic_instCoeRat___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instCoeRat = (const lean_object*)&l_Dyadic_instCoeRat___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_precision(lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_precision___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Rat_toDyadic(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Rat_toDyadic___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_roundDown(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_roundDown___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Dyadic_blt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_blt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Dyadic_ble(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ble___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_instLT;
LEAN_EXPORT lean_object* l_Dyadic_instLE;
LEAN_EXPORT uint8_t l_Dyadic_instDecidableLT(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_instDecidableLT___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Dyadic_instDecidableLE(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_instDecidableLE___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Dyadic_instOrd___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_instOrd___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Dyadic_instOrd___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Dyadic_instOrd___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Dyadic_instOrd___closed__0 = (const lean_object*)&l_Dyadic_instOrd___closed__0_value;
LEAN_EXPORT const lean_object* l_Dyadic_instOrd = (const lean_object*)&l_Dyadic_instOrd___closed__0_value;
LEAN_EXPORT lean_object* l_Dyadic_roundUp(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_roundUp___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Dyadic_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Dyadic_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 0)
{
return v_k_6_;
}
else
{
lean_object* v_n_7_; lean_object* v_k_8_; lean_object* v___x_9_; 
v_n_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_n_7_);
v_k_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc(v_k_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_3(v_k_6_, v_n_7_, v_k_8_, lean_box(0));
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_ctorElim(lean_object* v_motive_10_, lean_object* v_ctorIdx_11_, lean_object* v_t_12_, lean_object* v_h_13_, lean_object* v_k_14_){
_start:
{
lean_object* v___x_15_; 
v___x_15_ = l_Dyadic_ctorElim___redArg(v_t_12_, v_k_14_);
return v___x_15_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ctorElim___boxed(lean_object* v_motive_16_, lean_object* v_ctorIdx_17_, lean_object* v_t_18_, lean_object* v_h_19_, lean_object* v_k_20_){
_start:
{
lean_object* v_res_21_; 
v_res_21_ = l_Dyadic_ctorElim(v_motive_16_, v_ctorIdx_17_, v_t_18_, v_h_19_, v_k_20_);
lean_dec(v_ctorIdx_17_);
return v_res_21_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_zero_elim___redArg(lean_object* v_t_22_, lean_object* v_zero_23_){
_start:
{
lean_object* v___x_24_; 
v___x_24_ = l_Dyadic_ctorElim___redArg(v_t_22_, v_zero_23_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_zero_elim(lean_object* v_motive_25_, lean_object* v_t_26_, lean_object* v_h_27_, lean_object* v_zero_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l_Dyadic_ctorElim___redArg(v_t_26_, v_zero_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ofOdd_elim___redArg(lean_object* v_t_30_, lean_object* v_ofOdd_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Dyadic_ctorElim___redArg(v_t_30_, v_ofOdd_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ofOdd_elim(lean_object* v_motive_33_, lean_object* v_t_34_, lean_object* v_h_35_, lean_object* v_ofOdd_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l_Dyadic_ctorElim___redArg(v_t_34_, v_ofOdd_36_);
return v___x_37_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqDyadic_decEq(lean_object* v_x_38_, lean_object* v_x_39_){
_start:
{
if (lean_obj_tag(v_x_38_) == 0)
{
if (lean_obj_tag(v_x_39_) == 0)
{
uint8_t v___x_40_; 
v___x_40_ = 1;
return v___x_40_;
}
else
{
uint8_t v___x_41_; 
v___x_41_ = 0;
return v___x_41_;
}
}
else
{
if (lean_obj_tag(v_x_39_) == 0)
{
uint8_t v___x_42_; 
v___x_42_ = 0;
return v___x_42_;
}
else
{
lean_object* v_n_43_; lean_object* v_k_44_; lean_object* v_n_45_; lean_object* v_k_46_; uint8_t v___x_47_; 
v_n_43_ = lean_ctor_get(v_x_38_, 0);
v_k_44_ = lean_ctor_get(v_x_38_, 1);
v_n_45_ = lean_ctor_get(v_x_39_, 0);
v_k_46_ = lean_ctor_get(v_x_39_, 1);
v___x_47_ = lean_int_dec_eq(v_n_43_, v_n_45_);
if (v___x_47_ == 0)
{
return v___x_47_;
}
else
{
uint8_t v___x_48_; 
v___x_48_ = lean_int_dec_eq(v_k_44_, v_k_46_);
return v___x_48_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instDecidableEqDyadic_decEq___boxed(lean_object* v_x_49_, lean_object* v_x_50_){
_start:
{
uint8_t v_res_51_; lean_object* v_r_52_; 
v_res_51_ = l_instDecidableEqDyadic_decEq(v_x_49_, v_x_50_);
lean_dec(v_x_50_);
lean_dec(v_x_49_);
v_r_52_ = lean_box(v_res_51_);
return v_r_52_;
}
}
LEAN_EXPORT uint8_t l_instDecidableEqDyadic(lean_object* v_x_53_, lean_object* v_x_54_){
_start:
{
uint8_t v___x_55_; 
v___x_55_ = l_instDecidableEqDyadic_decEq(v_x_53_, v_x_54_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_instDecidableEqDyadic___boxed(lean_object* v_x_56_, lean_object* v_x_57_){
_start:
{
uint8_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = l_instDecidableEqDyadic(v_x_56_, v_x_57_);
lean_dec(v_x_57_);
lean_dec(v_x_56_);
v_r_59_ = lean_box(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Dyadic_ofIntWithPrec_spec__0(lean_object* v_a_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lean_nat_to_int(v_a_60_);
return v___x_61_;
}
}
static lean_object* _init_l_Dyadic_ofIntWithPrec___closed__0(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; 
v___x_62_ = lean_unsigned_to_nat(0u);
v___x_63_ = lean_nat_to_int(v___x_62_);
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ofIntWithPrec(lean_object* v_i_64_, lean_object* v_prec_65_){
_start:
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_67_ = lean_int_dec_eq(v_i_64_, v___x_66_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_68_ = lean_int_trailing_zeros(v_i_64_);
v___x_69_ = l_Int_shiftRight(v_i_64_, v___x_68_);
v___x_70_ = lean_nat_to_int(v___x_68_);
v___x_71_ = lean_int_sub(v_prec_65_, v___x_70_);
lean_dec(v___x_70_);
v___x_72_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_72_, 0, v___x_69_);
lean_ctor_set(v___x_72_, 1, v___x_71_);
return v___x_72_;
}
else
{
lean_object* v___x_73_; 
v___x_73_ = lean_box(0);
return v___x_73_;
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_ofIntWithPrec___boxed(lean_object* v_i_74_, lean_object* v_prec_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Dyadic_ofIntWithPrec(v_i_74_, v_prec_75_);
lean_dec(v_prec_75_);
lean_dec(v_i_74_);
return v_res_76_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ofInt(lean_object* v_i_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; 
v___x_78_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_79_ = l_Dyadic_ofIntWithPrec(v_i_77_, v___x_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_ofInt___boxed(lean_object* v_i_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l_Dyadic_ofInt(v_i_80_);
lean_dec(v_i_80_);
return v_res_81_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_instOfNat(lean_object* v_n_82_){
_start:
{
lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_83_ = lean_nat_to_int(v_n_82_);
v___x_84_ = l_Dyadic_ofInt(v___x_83_);
lean_dec(v___x_83_);
return v___x_84_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_instNatCast___lam__0(lean_object* v_x_87_){
_start:
{
lean_object* v___x_88_; lean_object* v___x_89_; 
v___x_88_ = lean_nat_to_int(v_x_87_);
v___x_89_ = l_Dyadic_ofInt(v___x_88_);
lean_dec(v___x_88_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_add(lean_object* v_x_92_, lean_object* v_y_93_){
_start:
{
if (lean_obj_tag(v_x_92_) == 0)
{
return v_y_93_;
}
else
{
if (lean_obj_tag(v_y_93_) == 0)
{
lean_object* v_n_94_; lean_object* v_k_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_102_; 
v_n_94_ = lean_ctor_get(v_x_92_, 0);
v_k_95_ = lean_ctor_get(v_x_92_, 1);
v_isSharedCheck_102_ = !lean_is_exclusive(v_x_92_);
if (v_isSharedCheck_102_ == 0)
{
v___x_97_ = v_x_92_;
v_isShared_98_ = v_isSharedCheck_102_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_k_95_);
lean_inc(v_n_94_);
lean_dec(v_x_92_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_102_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___x_100_; 
if (v_isShared_98_ == 0)
{
v___x_100_ = v___x_97_;
goto v_reusejp_99_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_n_94_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_k_95_);
v___x_100_ = v_reuseFailAlloc_101_;
goto v_reusejp_99_;
}
v_reusejp_99_:
{
return v___x_100_;
}
}
}
else
{
lean_object* v_n_103_; lean_object* v_k_104_; lean_object* v_n_105_; lean_object* v_k_106_; lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_132_; 
v_n_103_ = lean_ctor_get(v_x_92_, 0);
lean_inc(v_n_103_);
v_k_104_ = lean_ctor_get(v_x_92_, 1);
lean_inc(v_k_104_);
lean_dec_ref_known(v_x_92_, 2);
v_n_105_ = lean_ctor_get(v_y_93_, 0);
v_k_106_ = lean_ctor_get(v_y_93_, 1);
v_isSharedCheck_132_ = !lean_is_exclusive(v_y_93_);
if (v_isSharedCheck_132_ == 0)
{
v___x_108_ = v_y_93_;
v_isShared_109_ = v_isSharedCheck_132_;
goto v_resetjp_107_;
}
else
{
lean_inc(v_k_106_);
lean_inc(v_n_105_);
lean_dec(v_y_93_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_132_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v___x_110_; lean_object* v_natZero_111_; lean_object* v_intZero_112_; uint8_t v_isNeg_113_; 
v___x_110_ = lean_int_sub(v_k_104_, v_k_106_);
v_natZero_111_ = lean_unsigned_to_nat(0u);
v_intZero_112_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_113_ = lean_int_dec_lt(v___x_110_, v_intZero_112_);
if (v_isNeg_113_ == 0)
{
lean_object* v_a_114_; uint8_t v_isZero_115_; 
lean_dec(v_k_106_);
v_a_114_ = lean_nat_abs(v___x_110_);
lean_dec(v___x_110_);
v_isZero_115_ = lean_nat_dec_eq(v_a_114_, v_natZero_111_);
if (v_isZero_115_ == 1)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
lean_dec(v_a_114_);
lean_del_object(v___x_108_);
v___x_116_ = lean_int_add(v_n_103_, v_n_105_);
lean_dec(v_n_105_);
lean_dec(v_n_103_);
v___x_117_ = l_Dyadic_ofIntWithPrec(v___x_116_, v_k_104_);
lean_dec(v_k_104_);
lean_dec(v___x_116_);
return v___x_117_;
}
else
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_121_; 
v___x_118_ = l_Int_shiftLeft(v_n_105_, v_a_114_);
lean_dec(v_a_114_);
lean_dec(v_n_105_);
v___x_119_ = lean_int_add(v_n_103_, v___x_118_);
lean_dec(v___x_118_);
lean_dec(v_n_103_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 1, v_k_104_);
lean_ctor_set(v___x_108_, 0, v___x_119_);
v___x_121_ = v___x_108_;
goto v_reusejp_120_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v___x_119_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_k_104_);
v___x_121_ = v_reuseFailAlloc_122_;
goto v_reusejp_120_;
}
v_reusejp_120_:
{
return v___x_121_;
}
}
}
else
{
lean_object* v_abs_123_; lean_object* v_one_124_; lean_object* v_a_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_130_; 
lean_dec(v_k_104_);
v_abs_123_ = lean_nat_abs(v___x_110_);
lean_dec(v___x_110_);
v_one_124_ = lean_unsigned_to_nat(1u);
v_a_125_ = lean_nat_sub(v_abs_123_, v_one_124_);
lean_dec(v_abs_123_);
v___x_126_ = lean_nat_add(v_a_125_, v_one_124_);
lean_dec(v_a_125_);
v___x_127_ = l_Int_shiftLeft(v_n_103_, v___x_126_);
lean_dec(v___x_126_);
lean_dec(v_n_103_);
v___x_128_ = lean_int_add(v___x_127_, v_n_105_);
lean_dec(v_n_105_);
lean_dec(v___x_127_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 0, v___x_128_);
v___x_130_ = v___x_108_;
goto v_reusejp_129_;
}
else
{
lean_object* v_reuseFailAlloc_131_; 
v_reuseFailAlloc_131_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_131_, 0, v___x_128_);
lean_ctor_set(v_reuseFailAlloc_131_, 1, v_k_106_);
v___x_130_ = v_reuseFailAlloc_131_;
goto v_reusejp_129_;
}
v_reusejp_129_:
{
return v___x_130_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_mul(lean_object* v_x_135_, lean_object* v_y_136_){
_start:
{
if (lean_obj_tag(v_x_135_) == 0)
{
lean_dec(v_y_136_);
return v_x_135_;
}
else
{
if (lean_obj_tag(v_y_136_) == 0)
{
return v_y_136_;
}
else
{
lean_object* v_n_137_; lean_object* v_k_138_; lean_object* v_n_139_; lean_object* v_k_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_149_; 
v_n_137_ = lean_ctor_get(v_x_135_, 0);
v_k_138_ = lean_ctor_get(v_x_135_, 1);
v_n_139_ = lean_ctor_get(v_y_136_, 0);
v_k_140_ = lean_ctor_get(v_y_136_, 1);
v_isSharedCheck_149_ = !lean_is_exclusive(v_y_136_);
if (v_isSharedCheck_149_ == 0)
{
v___x_142_ = v_y_136_;
v_isShared_143_ = v_isSharedCheck_149_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_k_140_);
lean_inc(v_n_139_);
lean_dec(v_y_136_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_149_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_147_; 
v___x_144_ = lean_int_mul(v_n_137_, v_n_139_);
lean_dec(v_n_139_);
v___x_145_ = lean_int_add(v_k_138_, v_k_140_);
lean_dec(v_k_140_);
if (v_isShared_143_ == 0)
{
lean_ctor_set(v___x_142_, 1, v___x_145_);
lean_ctor_set(v___x_142_, 0, v___x_144_);
v___x_147_ = v___x_142_;
goto v_reusejp_146_;
}
else
{
lean_object* v_reuseFailAlloc_148_; 
v_reuseFailAlloc_148_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_148_, 0, v___x_144_);
lean_ctor_set(v_reuseFailAlloc_148_, 1, v___x_145_);
v___x_147_ = v_reuseFailAlloc_148_;
goto v_reusejp_146_;
}
v_reusejp_146_:
{
return v___x_147_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_mul___boxed(lean_object* v_x_150_, lean_object* v_y_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l_Dyadic_mul(v_x_150_, v_y_151_);
lean_dec(v_x_150_);
return v_res_152_;
}
}
static lean_object* _init_l_Dyadic_pow___closed__0(void){
_start:
{
lean_object* v___x_155_; lean_object* v___x_156_; 
v___x_155_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_156_ = l_Dyadic_ofInt(v___x_155_);
return v___x_156_;
}
}
static lean_object* _init_l_Dyadic_pow___closed__1(void){
_start:
{
lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_157_ = lean_unsigned_to_nat(1u);
v___x_158_ = lean_nat_to_int(v___x_157_);
return v___x_158_;
}
}
static lean_object* _init_l_Dyadic_pow___closed__2(void){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = lean_obj_once(&l_Dyadic_pow___closed__1, &l_Dyadic_pow___closed__1_once, _init_l_Dyadic_pow___closed__1);
v___x_160_ = l_Dyadic_ofInt(v___x_159_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_pow(lean_object* v_x_161_, lean_object* v_i_162_){
_start:
{
if (lean_obj_tag(v_x_161_) == 0)
{
lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_163_ = lean_unsigned_to_nat(0u);
v___x_164_ = lean_nat_dec_eq(v_i_162_, v___x_163_);
lean_dec(v_i_162_);
if (v___x_164_ == 0)
{
lean_object* v___x_165_; 
v___x_165_ = lean_obj_once(&l_Dyadic_pow___closed__0, &l_Dyadic_pow___closed__0_once, _init_l_Dyadic_pow___closed__0);
return v___x_165_;
}
else
{
lean_object* v___x_166_; 
v___x_166_ = lean_obj_once(&l_Dyadic_pow___closed__2, &l_Dyadic_pow___closed__2_once, _init_l_Dyadic_pow___closed__2);
return v___x_166_;
}
}
else
{
lean_object* v_n_167_; lean_object* v_k_168_; lean_object* v___x_170_; uint8_t v_isShared_171_; uint8_t v_isSharedCheck_178_; 
v_n_167_ = lean_ctor_get(v_x_161_, 0);
v_k_168_ = lean_ctor_get(v_x_161_, 1);
v_isSharedCheck_178_ = !lean_is_exclusive(v_x_161_);
if (v_isSharedCheck_178_ == 0)
{
v___x_170_ = v_x_161_;
v_isShared_171_ = v_isSharedCheck_178_;
goto v_resetjp_169_;
}
else
{
lean_inc(v_k_168_);
lean_inc(v_n_167_);
lean_dec(v_x_161_);
v___x_170_ = lean_box(0);
v_isShared_171_ = v_isSharedCheck_178_;
goto v_resetjp_169_;
}
v_resetjp_169_:
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_172_ = l_Int_pow(v_n_167_, v_i_162_);
lean_dec(v_n_167_);
v___x_173_ = lean_nat_to_int(v_i_162_);
v___x_174_ = lean_int_mul(v_k_168_, v___x_173_);
lean_dec(v___x_173_);
lean_dec(v_k_168_);
if (v_isShared_171_ == 0)
{
lean_ctor_set(v___x_170_, 1, v___x_174_);
lean_ctor_set(v___x_170_, 0, v___x_172_);
v___x_176_ = v___x_170_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_177_, 1, v___x_174_);
v___x_176_ = v_reuseFailAlloc_177_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
return v___x_176_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_neg(lean_object* v_x_181_){
_start:
{
if (lean_obj_tag(v_x_181_) == 0)
{
return v_x_181_;
}
else
{
lean_object* v_n_182_; lean_object* v_k_183_; lean_object* v___x_185_; uint8_t v_isShared_186_; uint8_t v_isSharedCheck_191_; 
v_n_182_ = lean_ctor_get(v_x_181_, 0);
v_k_183_ = lean_ctor_get(v_x_181_, 1);
v_isSharedCheck_191_ = !lean_is_exclusive(v_x_181_);
if (v_isSharedCheck_191_ == 0)
{
v___x_185_ = v_x_181_;
v_isShared_186_ = v_isSharedCheck_191_;
goto v_resetjp_184_;
}
else
{
lean_inc(v_k_183_);
lean_inc(v_n_182_);
lean_dec(v_x_181_);
v___x_185_ = lean_box(0);
v_isShared_186_ = v_isSharedCheck_191_;
goto v_resetjp_184_;
}
v_resetjp_184_:
{
lean_object* v___x_187_; lean_object* v___x_189_; 
v___x_187_ = lean_int_neg(v_n_182_);
lean_dec(v_n_182_);
if (v_isShared_186_ == 0)
{
lean_ctor_set(v___x_185_, 0, v___x_187_);
v___x_189_ = v___x_185_;
goto v_reusejp_188_;
}
else
{
lean_object* v_reuseFailAlloc_190_; 
v_reuseFailAlloc_190_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_190_, 0, v___x_187_);
lean_ctor_set(v_reuseFailAlloc_190_, 1, v_k_183_);
v___x_189_ = v_reuseFailAlloc_190_;
goto v_reusejp_188_;
}
v_reusejp_188_:
{
return v___x_189_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_sub(lean_object* v_x_194_, lean_object* v_y_195_){
_start:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = l_Dyadic_neg(v_y_195_);
v___x_197_ = l_Dyadic_add(v_x_194_, v___x_196_);
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_shiftLeft(lean_object* v_x_200_, lean_object* v_i_201_){
_start:
{
if (lean_obj_tag(v_x_200_) == 0)
{
return v_x_200_;
}
else
{
lean_object* v_n_202_; lean_object* v_k_203_; lean_object* v___x_205_; uint8_t v_isShared_206_; uint8_t v_isSharedCheck_211_; 
v_n_202_ = lean_ctor_get(v_x_200_, 0);
v_k_203_ = lean_ctor_get(v_x_200_, 1);
v_isSharedCheck_211_ = !lean_is_exclusive(v_x_200_);
if (v_isSharedCheck_211_ == 0)
{
v___x_205_ = v_x_200_;
v_isShared_206_ = v_isSharedCheck_211_;
goto v_resetjp_204_;
}
else
{
lean_inc(v_k_203_);
lean_inc(v_n_202_);
lean_dec(v_x_200_);
v___x_205_ = lean_box(0);
v_isShared_206_ = v_isSharedCheck_211_;
goto v_resetjp_204_;
}
v_resetjp_204_:
{
lean_object* v___x_207_; lean_object* v___x_209_; 
v___x_207_ = lean_int_sub(v_k_203_, v_i_201_);
lean_dec(v_k_203_);
if (v_isShared_206_ == 0)
{
lean_ctor_set(v___x_205_, 1, v___x_207_);
v___x_209_ = v___x_205_;
goto v_reusejp_208_;
}
else
{
lean_object* v_reuseFailAlloc_210_; 
v_reuseFailAlloc_210_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_210_, 0, v_n_202_);
lean_ctor_set(v_reuseFailAlloc_210_, 1, v___x_207_);
v___x_209_ = v_reuseFailAlloc_210_;
goto v_reusejp_208_;
}
v_reusejp_208_:
{
return v___x_209_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_shiftLeft___boxed(lean_object* v_x_212_, lean_object* v_i_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Dyadic_shiftLeft(v_x_212_, v_i_213_);
lean_dec(v_i_213_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_shiftRight(lean_object* v_x_215_, lean_object* v_i_216_){
_start:
{
if (lean_obj_tag(v_x_215_) == 0)
{
return v_x_215_;
}
else
{
lean_object* v_n_217_; lean_object* v_k_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_226_; 
v_n_217_ = lean_ctor_get(v_x_215_, 0);
v_k_218_ = lean_ctor_get(v_x_215_, 1);
v_isSharedCheck_226_ = !lean_is_exclusive(v_x_215_);
if (v_isSharedCheck_226_ == 0)
{
v___x_220_ = v_x_215_;
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_k_218_);
lean_inc(v_n_217_);
lean_dec(v_x_215_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_226_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; lean_object* v___x_224_; 
v___x_222_ = lean_int_add(v_k_218_, v_i_216_);
lean_dec(v_k_218_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 1, v___x_222_);
v___x_224_ = v___x_220_;
goto v_reusejp_223_;
}
else
{
lean_object* v_reuseFailAlloc_225_; 
v_reuseFailAlloc_225_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_225_, 0, v_n_217_);
lean_ctor_set(v_reuseFailAlloc_225_, 1, v___x_222_);
v___x_224_ = v_reuseFailAlloc_225_;
goto v_reusejp_223_;
}
v_reusejp_223_:
{
return v___x_224_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_shiftRight___boxed(lean_object* v_x_227_, lean_object* v_i_228_){
_start:
{
lean_object* v_res_229_; 
v_res_229_ = l_Dyadic_shiftRight(v_x_227_, v_i_228_);
lean_dec(v_i_228_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_instHShiftLeftNat___lam__0(lean_object* v_x_234_, lean_object* v_y_235_){
_start:
{
lean_object* v___x_236_; lean_object* v___x_237_; 
v___x_236_ = lean_nat_to_int(v_y_235_);
v___x_237_ = l_Dyadic_shiftLeft(v_x_234_, v___x_236_);
lean_dec(v___x_236_);
return v___x_237_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_instHShiftRightNat___lam__0(lean_object* v_x_240_, lean_object* v_y_241_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = lean_nat_to_int(v_y_241_);
v___x_243_ = l_Dyadic_shiftRight(v_x_240_, v___x_242_);
lean_dec(v___x_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l_Int_cast___at___00Dyadic_toRat_spec__1(lean_object* v_a_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l_Rat_ofInt(v_a_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l_Nat_cast___at___00Dyadic_toRat_spec__0(lean_object* v_a_248_){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_249_ = lean_nat_to_int(v_a_248_);
v___x_250_ = l_Rat_ofInt(v___x_249_);
return v___x_250_;
}
}
static lean_object* _init_l_Dyadic_toRat___closed__0(void){
_start:
{
lean_object* v___x_251_; lean_object* v___x_252_; 
v___x_251_ = lean_unsigned_to_nat(0u);
v___x_252_ = l_Nat_cast___at___00Dyadic_toRat_spec__0(v___x_251_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_toRat(lean_object* v_x_253_){
_start:
{
if (lean_obj_tag(v_x_253_) == 0)
{
lean_object* v___x_254_; 
v___x_254_ = lean_obj_once(&l_Dyadic_toRat___closed__0, &l_Dyadic_toRat___closed__0_once, _init_l_Dyadic_toRat___closed__0);
return v___x_254_;
}
else
{
lean_object* v_n_255_; lean_object* v_k_256_; lean_object* v___x_258_; uint8_t v_isShared_259_; uint8_t v_isSharedCheck_277_; 
v_n_255_ = lean_ctor_get(v_x_253_, 0);
v_k_256_ = lean_ctor_get(v_x_253_, 1);
v_isSharedCheck_277_ = !lean_is_exclusive(v_x_253_);
if (v_isSharedCheck_277_ == 0)
{
v___x_258_ = v_x_253_;
v_isShared_259_ = v_isSharedCheck_277_;
goto v_resetjp_257_;
}
else
{
lean_inc(v_k_256_);
lean_inc(v_n_255_);
lean_dec(v_x_253_);
v___x_258_ = lean_box(0);
v_isShared_259_ = v_isSharedCheck_277_;
goto v_resetjp_257_;
}
v_resetjp_257_:
{
lean_object* v_intZero_260_; uint8_t v_isNeg_261_; 
v_intZero_260_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_261_ = lean_int_dec_lt(v_k_256_, v_intZero_260_);
if (v_isNeg_261_ == 0)
{
lean_object* v_a_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_266_; 
v_a_262_ = lean_nat_abs(v_k_256_);
lean_dec(v_k_256_);
v___x_263_ = lean_unsigned_to_nat(2u);
v___x_264_ = lean_nat_pow(v___x_263_, v_a_262_);
lean_dec(v_a_262_);
if (v_isShared_259_ == 0)
{
lean_ctor_set_tag(v___x_258_, 0);
lean_ctor_set(v___x_258_, 1, v___x_264_);
v___x_266_ = v___x_258_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_n_255_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v___x_264_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
else
{
lean_object* v_abs_268_; lean_object* v_one_269_; lean_object* v_a_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; 
lean_del_object(v___x_258_);
v_abs_268_ = lean_nat_abs(v_k_256_);
lean_dec(v_k_256_);
v_one_269_ = lean_unsigned_to_nat(1u);
v_a_270_ = lean_nat_sub(v_abs_268_, v_one_269_);
lean_dec(v_abs_268_);
v___x_271_ = lean_unsigned_to_nat(2u);
v___x_272_ = lean_nat_add(v_a_270_, v_one_269_);
lean_dec(v_a_270_);
v___x_273_ = lean_nat_pow(v___x_271_, v___x_272_);
lean_dec(v___x_272_);
v___x_274_ = lean_nat_to_int(v___x_273_);
v___x_275_ = lean_int_mul(v_n_255_, v___x_274_);
lean_dec(v___x_274_);
lean_dec(v_n_255_);
v___x_276_ = l_Rat_ofInt(v___x_275_);
return v___x_276_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_precision(lean_object* v_x_280_){
_start:
{
if (lean_obj_tag(v_x_280_) == 0)
{
lean_object* v___x_281_; 
v___x_281_ = lean_box(0);
return v___x_281_;
}
else
{
lean_object* v_k_282_; lean_object* v___x_283_; 
v_k_282_ = lean_ctor_get(v_x_280_, 1);
lean_inc(v_k_282_);
v___x_283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_283_, 0, v_k_282_);
return v___x_283_;
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_precision___boxed(lean_object* v_x_284_){
_start:
{
lean_object* v_res_285_; 
v_res_285_ = l_Dyadic_precision(v_x_284_);
lean_dec(v_x_284_);
return v_res_285_;
}
}
LEAN_EXPORT lean_object* l_Rat_toDyadic(lean_object* v_x_286_, lean_object* v_prec_287_){
_start:
{
lean_object* v_intZero_288_; uint8_t v_isNeg_289_; 
v_intZero_288_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_289_ = lean_int_dec_lt(v_prec_287_, v_intZero_288_);
if (v_isNeg_289_ == 0)
{
lean_object* v_num_290_; lean_object* v_den_291_; lean_object* v_a_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v_num_290_ = lean_ctor_get(v_x_286_, 0);
lean_inc(v_num_290_);
v_den_291_ = lean_ctor_get(v_x_286_, 1);
lean_inc(v_den_291_);
lean_dec_ref(v_x_286_);
v_a_292_ = lean_nat_abs(v_prec_287_);
v___x_293_ = l_Int_shiftLeft(v_num_290_, v_a_292_);
lean_dec(v_a_292_);
lean_dec(v_num_290_);
v___x_294_ = lean_nat_to_int(v_den_291_);
v___x_295_ = lean_int_ediv(v___x_293_, v___x_294_);
lean_dec(v___x_294_);
lean_dec(v___x_293_);
v___x_296_ = l_Dyadic_ofIntWithPrec(v___x_295_, v_prec_287_);
lean_dec(v___x_295_);
return v___x_296_;
}
else
{
lean_object* v_num_297_; lean_object* v_den_298_; lean_object* v_abs_299_; lean_object* v_one_300_; lean_object* v_a_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; 
v_num_297_ = lean_ctor_get(v_x_286_, 0);
lean_inc(v_num_297_);
v_den_298_ = lean_ctor_get(v_x_286_, 1);
lean_inc(v_den_298_);
lean_dec_ref(v_x_286_);
v_abs_299_ = lean_nat_abs(v_prec_287_);
v_one_300_ = lean_unsigned_to_nat(1u);
v_a_301_ = lean_nat_sub(v_abs_299_, v_one_300_);
lean_dec(v_abs_299_);
v___x_302_ = lean_nat_add(v_a_301_, v_one_300_);
lean_dec(v_a_301_);
v___x_303_ = lean_nat_shiftl(v_den_298_, v___x_302_);
lean_dec(v___x_302_);
lean_dec(v_den_298_);
v___x_304_ = lean_nat_to_int(v___x_303_);
v___x_305_ = lean_int_ediv(v_num_297_, v___x_304_);
lean_dec(v___x_304_);
lean_dec(v_num_297_);
v___x_306_ = l_Dyadic_ofIntWithPrec(v___x_305_, v_prec_287_);
lean_dec(v___x_305_);
return v___x_306_;
}
}
}
LEAN_EXPORT lean_object* l_Rat_toDyadic___boxed(lean_object* v_x_307_, lean_object* v_prec_308_){
_start:
{
lean_object* v_res_309_; 
v_res_309_ = l_Rat_toDyadic(v_x_307_, v_prec_308_);
lean_dec(v_prec_308_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_roundDown(lean_object* v_x_310_, lean_object* v_prec_311_){
_start:
{
if (lean_obj_tag(v_x_310_) == 0)
{
return v_x_310_;
}
else
{
lean_object* v_n_312_; lean_object* v_k_313_; lean_object* v___x_314_; lean_object* v_intZero_315_; uint8_t v_isNeg_316_; 
v_n_312_ = lean_ctor_get(v_x_310_, 0);
v_k_313_ = lean_ctor_get(v_x_310_, 1);
v___x_314_ = lean_int_sub(v_k_313_, v_prec_311_);
v_intZero_315_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_316_ = lean_int_dec_lt(v___x_314_, v_intZero_315_);
if (v_isNeg_316_ == 0)
{
lean_object* v_a_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v_a_317_ = lean_nat_abs(v___x_314_);
lean_dec(v___x_314_);
v___x_318_ = l_Int_shiftRight(v_n_312_, v_a_317_);
lean_dec(v_a_317_);
v___x_319_ = l_Dyadic_ofIntWithPrec(v___x_318_, v_prec_311_);
lean_dec(v___x_318_);
return v___x_319_;
}
else
{
lean_dec(v___x_314_);
lean_inc_ref(v_x_310_);
return v_x_310_;
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_roundDown___boxed(lean_object* v_x_320_, lean_object* v_prec_321_){
_start:
{
lean_object* v_res_322_; 
v_res_322_ = l_Dyadic_roundDown(v_x_320_, v_prec_321_);
lean_dec(v_prec_321_);
lean_dec(v_x_320_);
return v_res_322_;
}
}
LEAN_EXPORT uint8_t l_Dyadic_blt(lean_object* v_x_323_, lean_object* v_y_324_){
_start:
{
if (lean_obj_tag(v_x_323_) == 0)
{
if (lean_obj_tag(v_y_324_) == 0)
{
uint8_t v___x_325_; 
v___x_325_ = 0;
return v___x_325_;
}
else
{
lean_object* v_n_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v_n_326_ = lean_ctor_get(v_y_324_, 0);
v___x_327_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_328_ = lean_int_dec_lt(v___x_327_, v_n_326_);
return v___x_328_;
}
}
else
{
if (lean_obj_tag(v_y_324_) == 0)
{
lean_object* v_n_329_; lean_object* v___x_330_; uint8_t v___x_331_; 
v_n_329_ = lean_ctor_get(v_x_323_, 0);
v___x_330_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_331_ = lean_int_dec_lt(v_n_329_, v___x_330_);
return v___x_331_;
}
else
{
lean_object* v_n_332_; lean_object* v_k_333_; lean_object* v_n_334_; lean_object* v_k_335_; lean_object* v___x_336_; lean_object* v_intZero_337_; uint8_t v_isNeg_338_; 
v_n_332_ = lean_ctor_get(v_x_323_, 0);
v_k_333_ = lean_ctor_get(v_x_323_, 1);
v_n_334_ = lean_ctor_get(v_y_324_, 0);
v_k_335_ = lean_ctor_get(v_y_324_, 1);
v___x_336_ = lean_int_sub(v_k_335_, v_k_333_);
v_intZero_337_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_338_ = lean_int_dec_lt(v___x_336_, v_intZero_337_);
if (v_isNeg_338_ == 0)
{
lean_object* v_a_339_; lean_object* v___x_340_; uint8_t v___x_341_; 
v_a_339_ = lean_nat_abs(v___x_336_);
lean_dec(v___x_336_);
v___x_340_ = l_Int_shiftLeft(v_n_332_, v_a_339_);
lean_dec(v_a_339_);
v___x_341_ = lean_int_dec_lt(v___x_340_, v_n_334_);
lean_dec(v___x_340_);
return v___x_341_;
}
else
{
lean_object* v_abs_342_; lean_object* v_one_343_; lean_object* v_a_344_; lean_object* v___x_345_; lean_object* v___x_346_; uint8_t v___x_347_; 
v_abs_342_ = lean_nat_abs(v___x_336_);
lean_dec(v___x_336_);
v_one_343_ = lean_unsigned_to_nat(1u);
v_a_344_ = lean_nat_sub(v_abs_342_, v_one_343_);
lean_dec(v_abs_342_);
v___x_345_ = lean_nat_add(v_a_344_, v_one_343_);
lean_dec(v_a_344_);
v___x_346_ = l_Int_shiftLeft(v_n_334_, v___x_345_);
lean_dec(v___x_345_);
v___x_347_ = lean_int_dec_lt(v_n_332_, v___x_346_);
lean_dec(v___x_346_);
return v___x_347_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_blt___boxed(lean_object* v_x_348_, lean_object* v_y_349_){
_start:
{
uint8_t v_res_350_; lean_object* v_r_351_; 
v_res_350_ = l_Dyadic_blt(v_x_348_, v_y_349_);
lean_dec(v_y_349_);
lean_dec(v_x_348_);
v_r_351_ = lean_box(v_res_350_);
return v_r_351_;
}
}
LEAN_EXPORT uint8_t l_Dyadic_ble(lean_object* v_x_352_, lean_object* v_y_353_){
_start:
{
if (lean_obj_tag(v_x_352_) == 0)
{
if (lean_obj_tag(v_y_353_) == 0)
{
uint8_t v___x_354_; 
v___x_354_ = 1;
return v___x_354_;
}
else
{
lean_object* v_n_355_; lean_object* v___x_356_; uint8_t v___x_357_; 
v_n_355_ = lean_ctor_get(v_y_353_, 0);
v___x_356_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_357_ = lean_int_dec_le(v___x_356_, v_n_355_);
return v___x_357_;
}
}
else
{
if (lean_obj_tag(v_y_353_) == 0)
{
lean_object* v_n_358_; lean_object* v___x_359_; uint8_t v___x_360_; 
v_n_358_ = lean_ctor_get(v_x_352_, 0);
v___x_359_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v___x_360_ = lean_int_dec_le(v_n_358_, v___x_359_);
return v___x_360_;
}
else
{
lean_object* v_n_361_; lean_object* v_k_362_; lean_object* v_n_363_; lean_object* v_k_364_; lean_object* v___x_365_; lean_object* v_intZero_366_; uint8_t v_isNeg_367_; 
v_n_361_ = lean_ctor_get(v_x_352_, 0);
v_k_362_ = lean_ctor_get(v_x_352_, 1);
v_n_363_ = lean_ctor_get(v_y_353_, 0);
v_k_364_ = lean_ctor_get(v_y_353_, 1);
v___x_365_ = lean_int_sub(v_k_364_, v_k_362_);
v_intZero_366_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_367_ = lean_int_dec_lt(v___x_365_, v_intZero_366_);
if (v_isNeg_367_ == 0)
{
lean_object* v_a_368_; lean_object* v___x_369_; uint8_t v___x_370_; 
v_a_368_ = lean_nat_abs(v___x_365_);
lean_dec(v___x_365_);
v___x_369_ = l_Int_shiftLeft(v_n_361_, v_a_368_);
lean_dec(v_a_368_);
v___x_370_ = lean_int_dec_le(v___x_369_, v_n_363_);
lean_dec(v___x_369_);
return v___x_370_;
}
else
{
lean_object* v_abs_371_; lean_object* v_one_372_; lean_object* v_a_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; 
v_abs_371_ = lean_nat_abs(v___x_365_);
lean_dec(v___x_365_);
v_one_372_ = lean_unsigned_to_nat(1u);
v_a_373_ = lean_nat_sub(v_abs_371_, v_one_372_);
lean_dec(v_abs_371_);
v___x_374_ = lean_nat_add(v_a_373_, v_one_372_);
lean_dec(v_a_373_);
v___x_375_ = l_Int_shiftLeft(v_n_363_, v___x_374_);
lean_dec(v___x_374_);
v___x_376_ = lean_int_dec_le(v_n_361_, v___x_375_);
lean_dec(v___x_375_);
return v___x_376_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_ble___boxed(lean_object* v_x_377_, lean_object* v_y_378_){
_start:
{
uint8_t v_res_379_; lean_object* v_r_380_; 
v_res_379_ = l_Dyadic_ble(v_x_377_, v_y_378_);
lean_dec(v_y_378_);
lean_dec(v_x_377_);
v_r_380_ = lean_box(v_res_379_);
return v_r_380_;
}
}
static lean_object* _init_l_Dyadic_instLT(void){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = lean_box(0);
return v___x_381_;
}
}
static lean_object* _init_l_Dyadic_instLE(void){
_start:
{
lean_object* v___x_382_; 
v___x_382_ = lean_box(0);
return v___x_382_;
}
}
LEAN_EXPORT uint8_t l_Dyadic_instDecidableLT(lean_object* v_x_383_, lean_object* v_x_384_){
_start:
{
uint8_t v___x_385_; 
v___x_385_ = l_Dyadic_blt(v_x_383_, v_x_384_);
return v___x_385_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_instDecidableLT___boxed(lean_object* v_x_386_, lean_object* v_x_387_){
_start:
{
uint8_t v_res_388_; lean_object* v_r_389_; 
v_res_388_ = l_Dyadic_instDecidableLT(v_x_386_, v_x_387_);
lean_dec(v_x_387_);
lean_dec(v_x_386_);
v_r_389_ = lean_box(v_res_388_);
return v_r_389_;
}
}
LEAN_EXPORT uint8_t l_Dyadic_instDecidableLE(lean_object* v_x_390_, lean_object* v_x_391_){
_start:
{
uint8_t v___x_392_; 
v___x_392_ = l_Dyadic_ble(v_x_390_, v_x_391_);
return v___x_392_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_instDecidableLE___boxed(lean_object* v_x_393_, lean_object* v_x_394_){
_start:
{
uint8_t v_res_395_; lean_object* v_r_396_; 
v_res_395_ = l_Dyadic_instDecidableLE(v_x_393_, v_x_394_);
lean_dec(v_x_394_);
lean_dec(v_x_393_);
v_r_396_ = lean_box(v_res_395_);
return v_r_396_;
}
}
LEAN_EXPORT uint8_t l_Dyadic_instOrd___lam__0(lean_object* v_x_397_, lean_object* v_y_398_){
_start:
{
uint8_t v___x_399_; 
v___x_399_ = l_Dyadic_blt(v_x_397_, v_y_398_);
if (v___x_399_ == 0)
{
uint8_t v___x_400_; 
v___x_400_ = l_instDecidableEqDyadic_decEq(v_x_397_, v_y_398_);
if (v___x_400_ == 0)
{
uint8_t v___x_401_; 
v___x_401_ = 2;
return v___x_401_;
}
else
{
uint8_t v___x_402_; 
v___x_402_ = 1;
return v___x_402_;
}
}
else
{
uint8_t v___x_403_; 
v___x_403_ = 0;
return v___x_403_;
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_instOrd___lam__0___boxed(lean_object* v_x_404_, lean_object* v_y_405_){
_start:
{
uint8_t v_res_406_; lean_object* v_r_407_; 
v_res_406_ = l_Dyadic_instOrd___lam__0(v_x_404_, v_y_405_);
lean_dec(v_y_405_);
lean_dec(v_x_404_);
v_r_407_ = lean_box(v_res_406_);
return v_r_407_;
}
}
LEAN_EXPORT lean_object* l_Dyadic_roundUp(lean_object* v_x_410_, lean_object* v_prec_411_){
_start:
{
if (lean_obj_tag(v_x_410_) == 0)
{
return v_x_410_;
}
else
{
lean_object* v_n_412_; lean_object* v_k_413_; lean_object* v___x_414_; lean_object* v_intZero_415_; uint8_t v_isNeg_416_; 
v_n_412_ = lean_ctor_get(v_x_410_, 0);
v_k_413_ = lean_ctor_get(v_x_410_, 1);
v___x_414_ = lean_int_sub(v_k_413_, v_prec_411_);
v_intZero_415_ = lean_obj_once(&l_Dyadic_ofIntWithPrec___closed__0, &l_Dyadic_ofIntWithPrec___closed__0_once, _init_l_Dyadic_ofIntWithPrec___closed__0);
v_isNeg_416_ = lean_int_dec_lt(v___x_414_, v_intZero_415_);
if (v_isNeg_416_ == 0)
{
lean_object* v_a_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v_a_417_ = lean_nat_abs(v___x_414_);
lean_dec(v___x_414_);
v___x_418_ = lean_int_neg(v_n_412_);
v___x_419_ = l_Int_shiftRight(v___x_418_, v_a_417_);
lean_dec(v_a_417_);
lean_dec(v___x_418_);
v___x_420_ = lean_int_neg(v___x_419_);
lean_dec(v___x_419_);
v___x_421_ = l_Dyadic_ofIntWithPrec(v___x_420_, v_prec_411_);
lean_dec(v___x_420_);
return v___x_421_;
}
else
{
lean_dec(v___x_414_);
lean_inc_ref(v_x_410_);
return v_x_410_;
}
}
}
}
LEAN_EXPORT lean_object* l_Dyadic_roundUp___boxed(lean_object* v_x_422_, lean_object* v_prec_423_){
_start:
{
lean_object* v_res_424_; 
v_res_424_ = l_Dyadic_roundUp(v_x_422_, v_prec_423_);
lean_dec(v_prec_423_);
lean_dec(v_x_422_);
return v_res_424_;
}
}
lean_object* runtime_initialize_Init_Data_Int_Bitwise_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Classes(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Rat_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Pow(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Rat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Dyadic_Basic(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Int_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Classes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Rat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Rat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Dyadic_instLT = _init_l_Dyadic_instLT();
lean_mark_persistent(l_Dyadic_instLT);
l_Dyadic_instLE = _init_l_Dyadic_instLE();
lean_mark_persistent(l_Dyadic_instLE);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Dyadic_Basic(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Int_Bitwise_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Classes(uint8_t builtin);
lean_object* initialize_Init_Data_Ord_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Rat_Basic(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Pow(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Bitwise_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Option_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Rat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Dyadic_Basic(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Int_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Classes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Ord_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Rat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Bitwise_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Rat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Dyadic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Dyadic_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Dyadic_Basic(builtin);
}
#ifdef __cplusplus
}
#endif
