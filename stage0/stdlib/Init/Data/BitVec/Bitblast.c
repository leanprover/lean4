// Lean compiler output
// Module: Init.Data.BitVec.Bitblast
// Imports: import all Init.Data.Nat.Bitwise.Basic import all Init.Data.Int.DivMod import all Init.Data.BitVec.Basic public import Init.Data.BitVec.Folds public import Init.BinderPredicates public import Init.Data.BitVec.Lemmas public import Init.Data.Nat.Lemmas import Init.ByCases import Init.Data.BitVec.Bootstrap import Init.Data.BitVec.Decidable import Init.Data.Int.Pow import Init.Data.Nat.Div.Lemmas import Init.Data.Nat.Mod import Init.Data.Nat.Simproc import Init.TacticsExtra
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
lean_object* l_BitVec_twoPow(lean_object*, lean_object*);
lean_object* lean_nat_land(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t l_Nat_testBit(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* l_BitVec_extractLsb_x27___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_add(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_setWidth(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_shiftLeft(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_append___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_BitVec_sshiftRight(lean_object*, lean_object*, lean_object*);
lean_object* l_BitVec_shiftConcat(lean_object*, lean_object*, uint8_t);
lean_object* l_BitVec_sub(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Bool_toNat(uint8_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_BitVec_iunfoldr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Bool_atLeastTwo(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Bool_atLeastTwo___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_carry___redArg(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_carry___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_carry(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_carry___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adcb(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adcb___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc___lam__0(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_mulRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_mulRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_DivModState_init(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_BitVec_Bitblast_extractAndExtend___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_BitVec_Bitblast_extractAndExtend___closed__0;
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_adcb(uint8_t, uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_adcb___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_adc(lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_BitVec_adc___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_mulRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_mulRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_DivModState_init(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_divRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_divRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_uppcRec___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_uppcRec___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_uppcRec(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_uppcRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_aandRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_aandRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_aandRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_aandRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_resRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_resRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_resRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_resRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopLayer(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopTree(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopTree___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopRec(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_cpopRec___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Bool_atLeastTwo(uint8_t v_a_1_, uint8_t v_b_2_, uint8_t v_c_3_){
_start:
{
if (v_a_1_ == 0)
{
goto v___jp_4_;
}
else
{
if (v_b_2_ == 0)
{
goto v___jp_4_;
}
else
{
return v_b_2_;
}
}
v___jp_4_:
{
if (v_a_1_ == 0)
{
if (v_b_2_ == 0)
{
return v_b_2_;
}
else
{
return v_c_3_;
}
}
else
{
if (v_c_3_ == 0)
{
if (v_b_2_ == 0)
{
return v_b_2_;
}
else
{
return v_c_3_;
}
}
else
{
return v_c_3_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Bool_atLeastTwo___boxed(lean_object* v_a_5_, lean_object* v_b_6_, lean_object* v_c_7_){
_start:
{
uint8_t v_a_boxed_8_; uint8_t v_b_boxed_9_; uint8_t v_c_boxed_10_; uint8_t v_res_11_; lean_object* v_r_12_; 
v_a_boxed_8_ = lean_unbox(v_a_5_);
v_b_boxed_9_ = lean_unbox(v_b_6_);
v_c_boxed_10_ = lean_unbox(v_c_7_);
v_res_11_ = l_Bool_atLeastTwo(v_a_boxed_8_, v_b_boxed_9_, v_c_boxed_10_);
v_r_12_ = lean_box(v_res_11_);
return v_r_12_;
}
}
LEAN_EXPORT uint8_t l_BitVec_carry___redArg(lean_object* v_i_13_, lean_object* v_x_14_, lean_object* v_y_15_, uint8_t v_c_16_){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; uint8_t v___x_24_; 
v___x_17_ = lean_unsigned_to_nat(2u);
v___x_18_ = lean_nat_pow(v___x_17_, v_i_13_);
v___x_19_ = lean_nat_mod(v_x_14_, v___x_18_);
v___x_20_ = lean_nat_mod(v_y_15_, v___x_18_);
v___x_21_ = lean_nat_add(v___x_19_, v___x_20_);
lean_dec(v___x_20_);
lean_dec(v___x_19_);
v___x_22_ = l_Bool_toNat(v_c_16_);
v___x_23_ = lean_nat_add(v___x_21_, v___x_22_);
lean_dec(v___x_22_);
lean_dec(v___x_21_);
v___x_24_ = lean_nat_dec_le(v___x_18_, v___x_23_);
lean_dec(v___x_23_);
lean_dec(v___x_18_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l_BitVec_carry___redArg___boxed(lean_object* v_i_25_, lean_object* v_x_26_, lean_object* v_y_27_, lean_object* v_c_28_){
_start:
{
uint8_t v_c_boxed_29_; uint8_t v_res_30_; lean_object* v_r_31_; 
v_c_boxed_29_ = lean_unbox(v_c_28_);
v_res_30_ = l_BitVec_carry___redArg(v_i_25_, v_x_26_, v_y_27_, v_c_boxed_29_);
lean_dec(v_y_27_);
lean_dec(v_x_26_);
lean_dec(v_i_25_);
v_r_31_ = lean_box(v_res_30_);
return v_r_31_;
}
}
LEAN_EXPORT uint8_t l_BitVec_carry(lean_object* v_w_32_, lean_object* v_i_33_, lean_object* v_x_34_, lean_object* v_y_35_, uint8_t v_c_36_){
_start:
{
uint8_t v___x_37_; 
v___x_37_ = l_BitVec_carry___redArg(v_i_33_, v_x_34_, v_y_35_, v_c_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l_BitVec_carry___boxed(lean_object* v_w_38_, lean_object* v_i_39_, lean_object* v_x_40_, lean_object* v_y_41_, lean_object* v_c_42_){
_start:
{
uint8_t v_c_boxed_43_; uint8_t v_res_44_; lean_object* v_r_45_; 
v_c_boxed_43_ = lean_unbox(v_c_42_);
v_res_44_ = l_BitVec_carry(v_w_38_, v_i_39_, v_x_40_, v_y_41_, v_c_boxed_43_);
lean_dec(v_y_41_);
lean_dec(v_x_40_);
lean_dec(v_i_39_);
lean_dec(v_w_38_);
v_r_45_ = lean_box(v_res_44_);
return v_r_45_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adcb(uint8_t v_x_46_, uint8_t v_y_47_, uint8_t v_c_48_){
_start:
{
uint8_t v___y_50_; uint8_t v___y_56_; uint8_t v___y_62_; uint8_t v___y_64_; uint8_t v___y_66_; 
if (v_x_46_ == 0)
{
goto v___jp_67_;
}
else
{
if (v_y_47_ == 0)
{
goto v___jp_67_;
}
else
{
v___y_66_ = v_y_47_;
goto v___jp_65_;
}
}
v___jp_49_:
{
uint8_t v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_51_ = 1;
v___x_52_ = lean_box(v___y_50_);
v___x_53_ = lean_box(v___x_51_);
v___x_54_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_54_, 0, v___x_52_);
lean_ctor_set(v___x_54_, 1, v___x_53_);
return v___x_54_;
}
v___jp_55_:
{
uint8_t v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_57_ = 0;
v___x_58_ = lean_box(v___y_56_);
v___x_59_ = lean_box(v___x_57_);
v___x_60_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_60_, 0, v___x_58_);
lean_ctor_set(v___x_60_, 1, v___x_59_);
return v___x_60_;
}
v___jp_61_:
{
if (v_x_46_ == 0)
{
v___y_50_ = v___y_62_;
goto v___jp_49_;
}
else
{
v___y_56_ = v___y_62_;
goto v___jp_55_;
}
}
v___jp_63_:
{
if (v_x_46_ == 0)
{
v___y_56_ = v___y_64_;
goto v___jp_55_;
}
else
{
v___y_50_ = v___y_64_;
goto v___jp_49_;
}
}
v___jp_65_:
{
if (v_c_48_ == 0)
{
if (v_y_47_ == 0)
{
v___y_64_ = v___y_66_;
goto v___jp_63_;
}
else
{
v___y_62_ = v___y_66_;
goto v___jp_61_;
}
}
else
{
if (v_y_47_ == 0)
{
v___y_62_ = v___y_66_;
goto v___jp_61_;
}
else
{
v___y_64_ = v___y_66_;
goto v___jp_63_;
}
}
}
v___jp_67_:
{
if (v_x_46_ == 0)
{
if (v_y_47_ == 0)
{
v___y_66_ = v_y_47_;
goto v___jp_65_;
}
else
{
v___y_66_ = v_c_48_;
goto v___jp_65_;
}
}
else
{
if (v_c_48_ == 0)
{
if (v_y_47_ == 0)
{
v___y_66_ = v_y_47_;
goto v___jp_65_;
}
else
{
v___y_66_ = v_c_48_;
goto v___jp_65_;
}
}
else
{
v___y_66_ = v_c_48_;
goto v___jp_65_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adcb___boxed(lean_object* v_x_68_, lean_object* v_y_69_, lean_object* v_c_70_){
_start:
{
uint8_t v_x_boxed_71_; uint8_t v_y_boxed_72_; uint8_t v_c_boxed_73_; lean_object* v_res_74_; 
v_x_boxed_71_ = lean_unbox(v_x_68_);
v_y_boxed_72_ = lean_unbox(v_y_69_);
v_c_boxed_73_ = lean_unbox(v_c_70_);
v_res_74_ = l_BitVec_Bitblast_adcb(v_x_boxed_71_, v_y_boxed_72_, v_c_boxed_73_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc___lam__0(lean_object* v_x_75_, lean_object* v_y_76_, lean_object* v_i_77_, uint8_t v_c_78_){
_start:
{
uint8_t v___x_79_; uint8_t v___x_80_; lean_object* v___x_81_; 
v___x_79_ = l_Nat_testBit(v_x_75_, v_i_77_);
v___x_80_ = l_Nat_testBit(v_y_76_, v_i_77_);
v___x_81_ = l_BitVec_Bitblast_adcb(v___x_79_, v___x_80_, v_c_78_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc___lam__0___boxed(lean_object* v_x_82_, lean_object* v_y_83_, lean_object* v_i_84_, lean_object* v_c_85_){
_start:
{
uint8_t v_c_boxed_86_; lean_object* v_res_87_; 
v_c_boxed_86_ = lean_unbox(v_c_85_);
v_res_87_ = l_BitVec_Bitblast_adc___lam__0(v_x_82_, v_y_83_, v_i_84_, v_c_boxed_86_);
lean_dec(v_i_84_);
lean_dec(v_y_83_);
lean_dec(v_x_82_);
return v_res_87_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc(lean_object* v_w_88_, lean_object* v_x_89_, lean_object* v_y_90_, uint8_t v_s_91_){
_start:
{
lean_object* v___f_92_; lean_object* v___x_93_; lean_object* v___x_94_; 
v___f_92_ = lean_alloc_closure((void*)(l_BitVec_Bitblast_adc___lam__0___boxed), 4, 2);
lean_closure_set(v___f_92_, 0, v_x_89_);
lean_closure_set(v___f_92_, 1, v_y_90_);
v___x_93_ = lean_box(v_s_91_);
v___x_94_ = l_BitVec_iunfoldr___redArg(v_w_88_, v___f_92_, v___x_93_);
return v___x_94_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_adc___boxed(lean_object* v_w_95_, lean_object* v_x_96_, lean_object* v_y_97_, lean_object* v_s_98_){
_start:
{
uint8_t v_s_boxed_99_; lean_object* v_res_100_; 
v_s_boxed_99_ = lean_unbox(v_s_98_);
v_res_100_ = l_BitVec_Bitblast_adc(v_w_95_, v_x_96_, v_y_97_, v_s_boxed_99_);
lean_dec(v_w_95_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_mulRec(lean_object* v_w_101_, lean_object* v_x_102_, lean_object* v_y_103_, lean_object* v_s_104_){
_start:
{
lean_object* v___y_106_; uint8_t v___x_113_; 
v___x_113_ = l_Nat_testBit(v_y_103_, v_s_104_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = lean_unsigned_to_nat(0u);
v___x_115_ = l_BitVec_ofNat(v_w_101_, v___x_114_);
v___y_106_ = v___x_115_;
goto v___jp_105_;
}
else
{
lean_object* v___x_116_; 
v___x_116_ = l_BitVec_shiftLeft(v_w_101_, v_x_102_, v_s_104_);
v___y_106_ = v___x_116_;
goto v___jp_105_;
}
v___jp_105_:
{
lean_object* v_zero_107_; uint8_t v_isZero_108_; 
v_zero_107_ = lean_unsigned_to_nat(0u);
v_isZero_108_ = lean_nat_dec_eq(v_s_104_, v_zero_107_);
if (v_isZero_108_ == 1)
{
return v___y_106_;
}
else
{
lean_object* v_one_109_; lean_object* v_n_110_; lean_object* v___x_111_; lean_object* v___x_112_; 
v_one_109_ = lean_unsigned_to_nat(1u);
v_n_110_ = lean_nat_sub(v_s_104_, v_one_109_);
v___x_111_ = l_BitVec_Bitblast_mulRec(v_w_101_, v_x_102_, v_y_103_, v_n_110_);
lean_dec(v_n_110_);
v___x_112_ = l_BitVec_add(v_w_101_, v___x_111_, v___y_106_);
lean_dec(v___y_106_);
lean_dec(v___x_111_);
return v___x_112_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_mulRec___boxed(lean_object* v_w_117_, lean_object* v_x_118_, lean_object* v_y_119_, lean_object* v_s_120_){
_start:
{
lean_object* v_res_121_; 
v_res_121_ = l_BitVec_Bitblast_mulRec(v_w_117_, v_x_118_, v_y_119_, v_s_120_);
lean_dec(v_s_120_);
lean_dec(v_y_119_);
lean_dec(v_x_118_);
lean_dec(v_w_117_);
return v_res_121_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec(lean_object* v_w_u2081_122_, lean_object* v_w_u2082_123_, lean_object* v_x_124_, lean_object* v_y_125_, lean_object* v_n_126_){
_start:
{
lean_object* v___x_127_; lean_object* v_shiftAmt_128_; lean_object* v_zero_129_; uint8_t v_isZero_130_; 
v___x_127_ = l_BitVec_twoPow(v_w_u2082_123_, v_n_126_);
v_shiftAmt_128_ = lean_nat_land(v_y_125_, v___x_127_);
lean_dec(v___x_127_);
v_zero_129_ = lean_unsigned_to_nat(0u);
v_isZero_130_ = lean_nat_dec_eq(v_n_126_, v_zero_129_);
if (v_isZero_130_ == 1)
{
lean_object* v___x_131_; 
v___x_131_ = l_BitVec_shiftLeft(v_w_u2081_122_, v_x_124_, v_shiftAmt_128_);
lean_dec(v_shiftAmt_128_);
return v___x_131_;
}
else
{
lean_object* v_one_132_; lean_object* v_n_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v_one_132_ = lean_unsigned_to_nat(1u);
v_n_133_ = lean_nat_sub(v_n_126_, v_one_132_);
v___x_134_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_122_, v_w_u2082_123_, v_x_124_, v_y_125_, v_n_133_);
lean_dec(v_n_133_);
v___x_135_ = l_BitVec_shiftLeft(v_w_u2081_122_, v___x_134_, v_shiftAmt_128_);
lean_dec(v_shiftAmt_128_);
lean_dec(v___x_134_);
return v___x_135_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec___boxed(lean_object* v_w_u2081_136_, lean_object* v_w_u2082_137_, lean_object* v_x_138_, lean_object* v_y_139_, lean_object* v_n_140_){
_start:
{
lean_object* v_res_141_; 
v_res_141_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_136_, v_w_u2082_137_, v_x_138_, v_y_139_, v_n_140_);
lean_dec(v_n_140_);
lean_dec(v_y_139_);
lean_dec(v_x_138_);
lean_dec(v_w_u2082_137_);
lean_dec(v_w_u2081_136_);
return v_res_141_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_DivModState_init(lean_object* v_w_142_){
_start:
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_143_ = lean_unsigned_to_nat(0u);
v___x_144_ = l_BitVec_ofNat(v_w_142_, v___x_143_);
lean_inc(v___x_144_);
v___x_145_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_145_, 0, v_w_142_);
lean_ctor_set(v___x_145_, 1, v___x_143_);
lean_ctor_set(v___x_145_, 2, v___x_144_);
lean_ctor_set(v___x_145_, 3, v___x_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift(lean_object* v_w_146_, lean_object* v_args_147_, lean_object* v_qr_148_){
_start:
{
lean_object* v_n_149_; lean_object* v_d_150_; lean_object* v_wn_151_; lean_object* v_wr_152_; lean_object* v_q_153_; lean_object* v_r_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_175_; 
v_n_149_ = lean_ctor_get(v_args_147_, 0);
v_d_150_ = lean_ctor_get(v_args_147_, 1);
v_wn_151_ = lean_ctor_get(v_qr_148_, 0);
v_wr_152_ = lean_ctor_get(v_qr_148_, 1);
v_q_153_ = lean_ctor_get(v_qr_148_, 2);
v_r_154_ = lean_ctor_get(v_qr_148_, 3);
v_isSharedCheck_175_ = !lean_is_exclusive(v_qr_148_);
if (v_isSharedCheck_175_ == 0)
{
v___x_156_ = v_qr_148_;
v_isShared_157_ = v_isSharedCheck_175_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_r_154_);
lean_inc(v_q_153_);
lean_inc(v_wr_152_);
lean_inc(v_wn_151_);
lean_dec(v_qr_148_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_175_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_158_; lean_object* v_wn_159_; lean_object* v_wr_160_; uint8_t v___x_161_; lean_object* v_r_x27_162_; uint8_t v___x_163_; 
v___x_158_ = lean_unsigned_to_nat(1u);
v_wn_159_ = lean_nat_sub(v_wn_151_, v___x_158_);
lean_dec(v_wn_151_);
v_wr_160_ = lean_nat_add(v_wr_152_, v___x_158_);
lean_dec(v_wr_152_);
v___x_161_ = l_Nat_testBit(v_n_149_, v_wn_159_);
v_r_x27_162_ = l_BitVec_shiftConcat(v_w_146_, v_r_154_, v___x_161_);
lean_dec(v_r_154_);
v___x_163_ = lean_nat_dec_lt(v_r_x27_162_, v_d_150_);
if (v___x_163_ == 0)
{
uint8_t v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_168_; 
v___x_164_ = 1;
v___x_165_ = l_BitVec_shiftConcat(v_w_146_, v_q_153_, v___x_164_);
lean_dec(v_q_153_);
v___x_166_ = l_BitVec_sub(v_w_146_, v_r_x27_162_, v_d_150_);
lean_dec(v_r_x27_162_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 3, v___x_166_);
lean_ctor_set(v___x_156_, 2, v___x_165_);
lean_ctor_set(v___x_156_, 1, v_wr_160_);
lean_ctor_set(v___x_156_, 0, v_wn_159_);
v___x_168_ = v___x_156_;
goto v_reusejp_167_;
}
else
{
lean_object* v_reuseFailAlloc_169_; 
v_reuseFailAlloc_169_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_169_, 0, v_wn_159_);
lean_ctor_set(v_reuseFailAlloc_169_, 1, v_wr_160_);
lean_ctor_set(v_reuseFailAlloc_169_, 2, v___x_165_);
lean_ctor_set(v_reuseFailAlloc_169_, 3, v___x_166_);
v___x_168_ = v_reuseFailAlloc_169_;
goto v_reusejp_167_;
}
v_reusejp_167_:
{
return v___x_168_;
}
}
else
{
uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_173_; 
v___x_170_ = 0;
v___x_171_ = l_BitVec_shiftConcat(v_w_146_, v_q_153_, v___x_170_);
lean_dec(v_q_153_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 3, v_r_x27_162_);
lean_ctor_set(v___x_156_, 2, v___x_171_);
lean_ctor_set(v___x_156_, 1, v_wr_160_);
lean_ctor_set(v___x_156_, 0, v_wn_159_);
v___x_173_ = v___x_156_;
goto v_reusejp_172_;
}
else
{
lean_object* v_reuseFailAlloc_174_; 
v_reuseFailAlloc_174_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_174_, 0, v_wn_159_);
lean_ctor_set(v_reuseFailAlloc_174_, 1, v_wr_160_);
lean_ctor_set(v_reuseFailAlloc_174_, 2, v___x_171_);
lean_ctor_set(v_reuseFailAlloc_174_, 3, v_r_x27_162_);
v___x_173_ = v_reuseFailAlloc_174_;
goto v_reusejp_172_;
}
v_reusejp_172_:
{
return v___x_173_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift___boxed(lean_object* v_w_176_, lean_object* v_args_177_, lean_object* v_qr_178_){
_start:
{
lean_object* v_res_179_; 
v_res_179_ = l_BitVec_Bitblast_divSubtractShift(v_w_176_, v_args_177_, v_qr_178_);
lean_dec_ref(v_args_177_);
lean_dec(v_w_176_);
return v_res_179_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec(lean_object* v_w_180_, lean_object* v_m_181_, lean_object* v_args_182_, lean_object* v_qr_183_){
_start:
{
lean_object* v_zero_184_; uint8_t v_isZero_185_; 
v_zero_184_ = lean_unsigned_to_nat(0u);
v_isZero_185_ = lean_nat_dec_eq(v_m_181_, v_zero_184_);
if (v_isZero_185_ == 1)
{
lean_dec(v_m_181_);
return v_qr_183_;
}
else
{
lean_object* v_one_186_; lean_object* v_n_187_; lean_object* v___x_188_; 
v_one_186_ = lean_unsigned_to_nat(1u);
v_n_187_ = lean_nat_sub(v_m_181_, v_one_186_);
lean_dec(v_m_181_);
v___x_188_ = l_BitVec_Bitblast_divSubtractShift(v_w_180_, v_args_182_, v_qr_183_);
v_m_181_ = v_n_187_;
v_qr_183_ = v___x_188_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec___boxed(lean_object* v_w_190_, lean_object* v_m_191_, lean_object* v_args_192_, lean_object* v_qr_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_BitVec_Bitblast_divRec(v_w_190_, v_m_191_, v_args_192_, v_qr_193_);
lean_dec_ref(v_args_192_);
lean_dec(v_w_190_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec(lean_object* v_w_u2081_195_, lean_object* v_w_u2082_196_, lean_object* v_x_197_, lean_object* v_y_198_, lean_object* v_n_199_){
_start:
{
lean_object* v___x_200_; lean_object* v_shiftAmt_201_; lean_object* v_zero_202_; uint8_t v_isZero_203_; 
v___x_200_ = l_BitVec_twoPow(v_w_u2082_196_, v_n_199_);
v_shiftAmt_201_ = lean_nat_land(v_y_198_, v___x_200_);
lean_dec(v___x_200_);
v_zero_202_ = lean_unsigned_to_nat(0u);
v_isZero_203_ = lean_nat_dec_eq(v_n_199_, v_zero_202_);
if (v_isZero_203_ == 1)
{
lean_object* v___x_204_; 
v___x_204_ = l_BitVec_sshiftRight(v_w_u2081_195_, v_x_197_, v_shiftAmt_201_);
lean_dec(v_shiftAmt_201_);
return v___x_204_;
}
else
{
lean_object* v_one_205_; lean_object* v_n_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v_one_205_ = lean_unsigned_to_nat(1u);
v_n_206_ = lean_nat_sub(v_n_199_, v_one_205_);
v___x_207_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_195_, v_w_u2082_196_, v_x_197_, v_y_198_, v_n_206_);
lean_dec(v_n_206_);
v___x_208_ = l_BitVec_sshiftRight(v_w_u2081_195_, v___x_207_, v_shiftAmt_201_);
lean_dec(v_shiftAmt_201_);
return v___x_208_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec___boxed(lean_object* v_w_u2081_209_, lean_object* v_w_u2082_210_, lean_object* v_x_211_, lean_object* v_y_212_, lean_object* v_n_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_209_, v_w_u2082_210_, v_x_211_, v_y_212_, v_n_213_);
lean_dec(v_n_213_);
lean_dec(v_y_212_);
lean_dec(v_w_u2082_210_);
lean_dec(v_w_u2081_209_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg(lean_object* v_w_u2082_215_, lean_object* v_x_216_, lean_object* v_y_217_, lean_object* v_n_218_){
_start:
{
lean_object* v___x_219_; lean_object* v_shiftAmt_220_; lean_object* v_zero_221_; uint8_t v_isZero_222_; 
v___x_219_ = l_BitVec_twoPow(v_w_u2082_215_, v_n_218_);
v_shiftAmt_220_ = lean_nat_land(v_y_217_, v___x_219_);
lean_dec(v___x_219_);
v_zero_221_ = lean_unsigned_to_nat(0u);
v_isZero_222_ = lean_nat_dec_eq(v_n_218_, v_zero_221_);
if (v_isZero_222_ == 1)
{
lean_object* v___x_223_; 
v___x_223_ = lean_nat_shiftr(v_x_216_, v_shiftAmt_220_);
lean_dec(v_shiftAmt_220_);
return v___x_223_;
}
else
{
lean_object* v_one_224_; lean_object* v_n_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
v_one_224_ = lean_unsigned_to_nat(1u);
v_n_225_ = lean_nat_sub(v_n_218_, v_one_224_);
v___x_226_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_215_, v_x_216_, v_y_217_, v_n_225_);
lean_dec(v_n_225_);
v___x_227_ = lean_nat_shiftr(v___x_226_, v_shiftAmt_220_);
lean_dec(v_shiftAmt_220_);
lean_dec(v___x_226_);
return v___x_227_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg___boxed(lean_object* v_w_u2082_228_, lean_object* v_x_229_, lean_object* v_y_230_, lean_object* v_n_231_){
_start:
{
lean_object* v_res_232_; 
v_res_232_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_228_, v_x_229_, v_y_230_, v_n_231_);
lean_dec(v_n_231_);
lean_dec(v_y_230_);
lean_dec(v_x_229_);
lean_dec(v_w_u2082_228_);
return v_res_232_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec(lean_object* v_w_u2081_233_, lean_object* v_w_u2082_234_, lean_object* v_x_235_, lean_object* v_y_236_, lean_object* v_n_237_){
_start:
{
lean_object* v___x_238_; 
v___x_238_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_234_, v_x_235_, v_y_236_, v_n_237_);
return v___x_238_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___boxed(lean_object* v_w_u2081_239_, lean_object* v_w_u2082_240_, lean_object* v_x_241_, lean_object* v_y_242_, lean_object* v_n_243_){
_start:
{
lean_object* v_res_244_; 
v_res_244_ = l_BitVec_Bitblast_ushiftRightRec(v_w_u2081_239_, v_w_u2082_240_, v_x_241_, v_y_242_, v_n_243_);
lean_dec(v_n_243_);
lean_dec(v_y_242_);
lean_dec(v_x_241_);
lean_dec(v_w_u2082_240_);
lean_dec(v_w_u2081_239_);
return v_res_244_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec___redArg(lean_object* v_w_245_, lean_object* v_x_246_, lean_object* v_s_247_){
_start:
{
lean_object* v_zero_248_; uint8_t v_isZero_249_; 
v_zero_248_ = lean_unsigned_to_nat(0u);
v_isZero_249_ = lean_nat_dec_eq(v_s_247_, v_zero_248_);
if (v_isZero_249_ == 1)
{
uint8_t v___x_250_; 
lean_dec(v_s_247_);
v___x_250_ = lean_nat_dec_lt(v_zero_248_, v_w_245_);
if (v___x_250_ == 0)
{
return v___x_250_;
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; uint8_t v___x_253_; 
v___x_251_ = lean_unsigned_to_nat(1u);
v___x_252_ = lean_nat_sub(v_w_245_, v___x_251_);
v___x_253_ = l_Nat_testBit(v_x_246_, v___x_252_);
lean_dec(v___x_252_);
return v___x_253_;
}
}
else
{
lean_object* v_one_254_; lean_object* v_n_255_; lean_object* v___x_256_; lean_object* v___x_257_; uint8_t v___x_258_; 
v_one_254_ = lean_unsigned_to_nat(1u);
v_n_255_ = lean_nat_sub(v_s_247_, v_one_254_);
lean_dec(v_s_247_);
v___x_256_ = lean_nat_sub(v_w_245_, v_one_254_);
v___x_257_ = lean_nat_sub(v___x_256_, v_n_255_);
lean_dec(v___x_256_);
v___x_258_ = l_Nat_testBit(v_x_246_, v___x_257_);
lean_dec(v___x_257_);
if (v___x_258_ == 0)
{
v_s_247_ = v_n_255_;
goto _start;
}
else
{
lean_dec(v_n_255_);
return v___x_258_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___redArg___boxed(lean_object* v_w_260_, lean_object* v_x_261_, lean_object* v_s_262_){
_start:
{
uint8_t v_res_263_; lean_object* v_r_264_; 
v_res_263_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_260_, v_x_261_, v_s_262_);
lean_dec(v_x_261_);
lean_dec(v_w_260_);
v_r_264_ = lean_box(v_res_263_);
return v_r_264_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec(lean_object* v_w_265_, lean_object* v_x_266_, lean_object* v_s_267_, lean_object* v_hs_268_){
_start:
{
uint8_t v___x_269_; 
v___x_269_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_265_, v_x_266_, v_s_267_);
return v___x_269_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___boxed(lean_object* v_w_270_, lean_object* v_x_271_, lean_object* v_s_272_, lean_object* v_hs_273_){
_start:
{
uint8_t v_res_274_; lean_object* v_r_275_; 
v_res_274_ = l_BitVec_Bitblast_uppcRec(v_w_270_, v_x_271_, v_s_272_, v_hs_273_);
lean_dec(v_x_271_);
lean_dec(v_w_270_);
v_r_275_ = lean_box(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec___redArg(lean_object* v_w_276_, lean_object* v_x_277_, lean_object* v_y_278_, lean_object* v_s_279_){
_start:
{
uint8_t v___x_280_; 
v___x_280_ = l_Nat_testBit(v_y_278_, v_s_279_);
if (v___x_280_ == 0)
{
lean_dec(v_s_279_);
return v___x_280_;
}
else
{
uint8_t v___x_281_; 
v___x_281_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_276_, v_x_277_, v_s_279_);
return v___x_281_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___redArg___boxed(lean_object* v_w_282_, lean_object* v_x_283_, lean_object* v_y_284_, lean_object* v_s_285_){
_start:
{
uint8_t v_res_286_; lean_object* v_r_287_; 
v_res_286_ = l_BitVec_Bitblast_aandRec___redArg(v_w_282_, v_x_283_, v_y_284_, v_s_285_);
lean_dec(v_y_284_);
lean_dec(v_x_283_);
lean_dec(v_w_282_);
v_r_287_ = lean_box(v_res_286_);
return v_r_287_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec(lean_object* v_w_288_, lean_object* v_x_289_, lean_object* v_y_290_, lean_object* v_s_291_, lean_object* v_hs_292_){
_start:
{
uint8_t v___x_293_; 
v___x_293_ = l_BitVec_Bitblast_aandRec___redArg(v_w_288_, v_x_289_, v_y_290_, v_s_291_);
return v___x_293_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___boxed(lean_object* v_w_294_, lean_object* v_x_295_, lean_object* v_y_296_, lean_object* v_s_297_, lean_object* v_hs_298_){
_start:
{
uint8_t v_res_299_; lean_object* v_r_300_; 
v_res_299_ = l_BitVec_Bitblast_aandRec(v_w_294_, v_x_295_, v_y_296_, v_s_297_, v_hs_298_);
lean_dec(v_y_296_);
lean_dec(v_x_295_);
lean_dec(v_w_294_);
v_r_300_ = lean_box(v_res_299_);
return v_r_300_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec___redArg(lean_object* v_w_301_, lean_object* v_x_302_, lean_object* v_y_303_, lean_object* v_s_304_){
_start:
{
lean_object* v_zero_305_; uint8_t v_isZero_306_; lean_object* v_one_307_; lean_object* v_n_308_; uint8_t v_isZero_309_; 
v_zero_305_ = lean_unsigned_to_nat(0u);
v_isZero_306_ = lean_nat_dec_eq(v_s_304_, v_zero_305_);
v_one_307_ = lean_unsigned_to_nat(1u);
v_n_308_ = lean_nat_sub(v_s_304_, v_one_307_);
v_isZero_309_ = lean_nat_dec_eq(v_n_308_, v_zero_305_);
if (v_isZero_309_ == 1)
{
uint8_t v___x_310_; 
lean_dec(v_n_308_);
lean_dec(v_s_304_);
v___x_310_ = l_BitVec_Bitblast_aandRec___redArg(v_w_301_, v_x_302_, v_y_303_, v_one_307_);
return v___x_310_;
}
else
{
uint8_t v___x_311_; 
v___x_311_ = l_BitVec_Bitblast_resRec___redArg(v_w_301_, v_x_302_, v_y_303_, v_n_308_);
if (v___x_311_ == 0)
{
uint8_t v___x_312_; 
v___x_312_ = l_BitVec_Bitblast_aandRec___redArg(v_w_301_, v_x_302_, v_y_303_, v_s_304_);
return v___x_312_;
}
else
{
lean_dec(v_s_304_);
return v___x_311_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___redArg___boxed(lean_object* v_w_313_, lean_object* v_x_314_, lean_object* v_y_315_, lean_object* v_s_316_){
_start:
{
uint8_t v_res_317_; lean_object* v_r_318_; 
v_res_317_ = l_BitVec_Bitblast_resRec___redArg(v_w_313_, v_x_314_, v_y_315_, v_s_316_);
lean_dec(v_y_315_);
lean_dec(v_x_314_);
lean_dec(v_w_313_);
v_r_318_ = lean_box(v_res_317_);
return v_r_318_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec(lean_object* v_w_319_, lean_object* v_x_320_, lean_object* v_y_321_, lean_object* v_s_322_, lean_object* v_hs_323_, lean_object* v_hslt_324_){
_start:
{
uint8_t v___x_325_; 
v___x_325_ = l_BitVec_Bitblast_resRec___redArg(v_w_319_, v_x_320_, v_y_321_, v_s_322_);
return v___x_325_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___boxed(lean_object* v_w_326_, lean_object* v_x_327_, lean_object* v_y_328_, lean_object* v_s_329_, lean_object* v_hs_330_, lean_object* v_hslt_331_){
_start:
{
uint8_t v_res_332_; lean_object* v_r_333_; 
v_res_332_ = l_BitVec_Bitblast_resRec(v_w_326_, v_x_327_, v_y_328_, v_s_329_, v_hs_330_, v_hslt_331_);
lean_dec(v_y_328_);
lean_dec(v_x_327_);
lean_dec(v_w_326_);
v_r_333_ = lean_box(v_res_332_);
return v_r_333_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg(lean_object* v_idx_334_, lean_object* v_len_335_, lean_object* v_x_336_){
_start:
{
lean_object* v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
v___x_337_ = lean_unsigned_to_nat(1u);
v___x_338_ = l_BitVec_extractLsb_x27___redArg(v_idx_334_, v___x_337_, v_x_336_);
v___x_339_ = l_BitVec_setWidth(v___x_337_, v_len_335_, v___x_338_);
lean_dec(v___x_338_);
return v___x_339_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg___boxed(lean_object* v_idx_340_, lean_object* v_len_341_, lean_object* v_x_342_){
_start:
{
lean_object* v_res_343_; 
v_res_343_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_340_, v_len_341_, v_x_342_);
lean_dec(v_x_342_);
lean_dec(v_len_341_);
lean_dec(v_idx_340_);
return v_res_343_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit(lean_object* v_w_344_, lean_object* v_idx_345_, lean_object* v_len_346_, lean_object* v_x_347_){
_start:
{
lean_object* v___x_348_; 
v___x_348_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_345_, v_len_346_, v_x_347_);
return v___x_348_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___boxed(lean_object* v_w_349_, lean_object* v_idx_350_, lean_object* v_len_351_, lean_object* v_x_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l_BitVec_Bitblast_extractAndExtendBit(v_w_349_, v_idx_350_, v_len_351_, v_x_352_);
lean_dec(v_x_352_);
lean_dec(v_len_351_);
lean_dec(v_idx_350_);
lean_dec(v_w_349_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg(lean_object* v_w_354_, lean_object* v_k_355_, lean_object* v_len_356_, lean_object* v_x_357_, lean_object* v_acc_358_){
_start:
{
lean_object* v___x_359_; lean_object* v_zero_360_; uint8_t v_isZero_361_; 
v___x_359_ = lean_nat_sub(v_w_354_, v_k_355_);
v_zero_360_ = lean_unsigned_to_nat(0u);
v_isZero_361_ = lean_nat_dec_eq(v___x_359_, v_zero_360_);
lean_dec(v___x_359_);
if (v_isZero_361_ == 1)
{
lean_dec(v_k_355_);
return v_acc_358_;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v_acc_x27_364_; lean_object* v___x_365_; lean_object* v___x_366_; 
v___x_362_ = lean_nat_mul(v_k_355_, v_len_356_);
v___x_363_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_k_355_, v_len_356_, v_x_357_);
v_acc_x27_364_ = l_BitVec_append___redArg(v___x_362_, v___x_363_, v_acc_358_);
lean_dec(v_acc_358_);
lean_dec(v___x_363_);
lean_dec(v___x_362_);
v___x_365_ = lean_unsigned_to_nat(1u);
v___x_366_ = lean_nat_add(v_k_355_, v___x_365_);
lean_dec(v_k_355_);
v_k_355_ = v___x_366_;
v_acc_358_ = v_acc_x27_364_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg___boxed(lean_object* v_w_368_, lean_object* v_k_369_, lean_object* v_len_370_, lean_object* v_x_371_, lean_object* v_acc_372_){
_start:
{
lean_object* v_res_373_; 
v_res_373_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_368_, v_k_369_, v_len_370_, v_x_371_, v_acc_372_);
lean_dec(v_x_371_);
lean_dec(v_len_370_);
lean_dec(v_w_368_);
return v_res_373_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux(lean_object* v_w_374_, lean_object* v_k_375_, lean_object* v_len_376_, lean_object* v_x_377_, lean_object* v_acc_378_, lean_object* v_hle_379_){
_start:
{
lean_object* v___x_380_; 
v___x_380_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_374_, v_k_375_, v_len_376_, v_x_377_, v_acc_378_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___boxed(lean_object* v_w_381_, lean_object* v_k_382_, lean_object* v_len_383_, lean_object* v_x_384_, lean_object* v_acc_385_, lean_object* v_hle_386_){
_start:
{
lean_object* v_res_387_; 
v_res_387_ = l_BitVec_Bitblast_extractAndExtendAux(v_w_381_, v_k_382_, v_len_383_, v_x_384_, v_acc_385_, v_hle_386_);
lean_dec(v_x_384_);
lean_dec(v_len_383_);
lean_dec(v_w_381_);
return v_res_387_;
}
}
static lean_object* _init_l_BitVec_Bitblast_extractAndExtend___closed__0(void){
_start:
{
lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_388_ = lean_unsigned_to_nat(0u);
v___x_389_ = l_BitVec_ofNat(v___x_388_, v___x_388_);
return v___x_389_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend(lean_object* v_w_390_, lean_object* v_len_391_, lean_object* v_x_392_){
_start:
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; 
v___x_393_ = lean_unsigned_to_nat(0u);
v___x_394_ = lean_obj_once(&l_BitVec_Bitblast_extractAndExtend___closed__0, &l_BitVec_Bitblast_extractAndExtend___closed__0_once, _init_l_BitVec_Bitblast_extractAndExtend___closed__0);
v___x_395_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_390_, v___x_393_, v_len_391_, v_x_392_, v___x_394_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend___boxed(lean_object* v_w_396_, lean_object* v_len_397_, lean_object* v_x_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l_BitVec_Bitblast_extractAndExtend(v_w_396_, v_len_397_, v_x_398_);
lean_dec(v_x_398_);
lean_dec(v_len_397_);
lean_dec(v_w_396_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg(lean_object* v_len_400_, lean_object* v_w_401_, lean_object* v_iterNum_402_, lean_object* v_oldLayer_403_, lean_object* v_newLayer_404_){
_start:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; 
v___x_405_ = lean_unsigned_to_nat(2u);
v___x_406_ = lean_nat_mul(v_iterNum_402_, v___x_405_);
v___x_407_ = lean_nat_sub(v_len_400_, v___x_406_);
lean_dec(v___x_406_);
v___x_408_ = lean_unsigned_to_nat(0u);
v___x_409_ = lean_nat_dec_eq(v___x_407_, v___x_408_);
lean_dec(v___x_407_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v_op1_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v_op2_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v_newLayer_x27_419_; lean_object* v___x_420_; 
v___x_410_ = lean_nat_mul(v___x_405_, v_iterNum_402_);
v___x_411_ = lean_nat_mul(v___x_410_, v_w_401_);
v_op1_412_ = l_BitVec_extractLsb_x27___redArg(v___x_411_, v_w_401_, v_oldLayer_403_);
lean_dec(v___x_411_);
v___x_413_ = lean_unsigned_to_nat(1u);
v___x_414_ = lean_nat_add(v___x_410_, v___x_413_);
lean_dec(v___x_410_);
v___x_415_ = lean_nat_mul(v___x_414_, v_w_401_);
lean_dec(v___x_414_);
v_op2_416_ = l_BitVec_extractLsb_x27___redArg(v___x_415_, v_w_401_, v_oldLayer_403_);
lean_dec(v___x_415_);
v___x_417_ = lean_nat_mul(v_iterNum_402_, v_w_401_);
v___x_418_ = l_BitVec_add(v_w_401_, v_op1_412_, v_op2_416_);
lean_dec(v_op2_416_);
lean_dec(v_op1_412_);
v_newLayer_x27_419_ = l_BitVec_append___redArg(v___x_417_, v___x_418_, v_newLayer_404_);
lean_dec(v_newLayer_404_);
lean_dec(v___x_418_);
lean_dec(v___x_417_);
v___x_420_ = lean_nat_add(v_iterNum_402_, v___x_413_);
lean_dec(v_iterNum_402_);
v_iterNum_402_ = v___x_420_;
v_newLayer_404_ = v_newLayer_x27_419_;
goto _start;
}
else
{
lean_dec(v_iterNum_402_);
return v_newLayer_404_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg___boxed(lean_object* v_len_422_, lean_object* v_w_423_, lean_object* v_iterNum_424_, lean_object* v_oldLayer_425_, lean_object* v_newLayer_426_){
_start:
{
lean_object* v_res_427_; 
v_res_427_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_422_, v_w_423_, v_iterNum_424_, v_oldLayer_425_, v_newLayer_426_);
lean_dec(v_oldLayer_425_);
lean_dec(v_w_423_);
lean_dec(v_len_422_);
return v_res_427_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer(lean_object* v_len_428_, lean_object* v_w_429_, lean_object* v_iterNum_430_, lean_object* v_oldLayer_431_, lean_object* v_newLayer_432_, lean_object* v_hold_433_){
_start:
{
lean_object* v___x_434_; 
v___x_434_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_428_, v_w_429_, v_iterNum_430_, v_oldLayer_431_, v_newLayer_432_);
return v___x_434_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___boxed(lean_object* v_len_435_, lean_object* v_w_436_, lean_object* v_iterNum_437_, lean_object* v_oldLayer_438_, lean_object* v_newLayer_439_, lean_object* v_hold_440_){
_start:
{
lean_object* v_res_441_; 
v_res_441_ = l_BitVec_Bitblast_cpopLayer(v_len_435_, v_w_436_, v_iterNum_437_, v_oldLayer_438_, v_newLayer_439_, v_hold_440_);
lean_dec(v_oldLayer_438_);
lean_dec(v_w_436_);
lean_dec(v_len_435_);
return v_res_441_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree(lean_object* v_len_442_, lean_object* v_w_443_, lean_object* v_l_444_){
_start:
{
lean_object* v___x_445_; uint8_t v___x_446_; 
v___x_445_ = lean_unsigned_to_nat(0u);
v___x_446_ = lean_nat_dec_eq(v_len_442_, v___x_445_);
if (v___x_446_ == 0)
{
lean_object* v___x_447_; uint8_t v___x_448_; 
v___x_447_ = lean_unsigned_to_nat(1u);
v___x_448_ = lean_nat_dec_eq(v_len_442_, v___x_447_);
if (v___x_448_ == 0)
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = lean_nat_add(v_len_442_, v___x_447_);
v___x_450_ = lean_nat_shiftr(v___x_449_, v___x_447_);
lean_dec(v___x_449_);
v___x_451_ = lean_obj_once(&l_BitVec_Bitblast_extractAndExtend___closed__0, &l_BitVec_Bitblast_extractAndExtend___closed__0_once, _init_l_BitVec_Bitblast_extractAndExtend___closed__0);
v___x_452_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_442_, v_w_443_, v___x_445_, v_l_444_, v___x_451_);
lean_dec(v_l_444_);
lean_dec(v_len_442_);
v_len_442_ = v___x_450_;
v_l_444_ = v___x_452_;
goto _start;
}
else
{
lean_dec(v_len_442_);
return v_l_444_;
}
}
else
{
lean_object* v___x_454_; 
lean_dec(v_l_444_);
lean_dec(v_len_442_);
v___x_454_ = l_BitVec_ofNat(v_w_443_, v___x_445_);
return v___x_454_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree___boxed(lean_object* v_len_455_, lean_object* v_w_456_, lean_object* v_l_457_){
_start:
{
lean_object* v_res_458_; 
v_res_458_ = l_BitVec_Bitblast_cpopTree(v_len_455_, v_w_456_, v_l_457_);
lean_dec(v_w_456_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec(lean_object* v_w_459_, lean_object* v_x_460_){
_start:
{
lean_object* v___x_461_; uint8_t v___x_462_; 
v___x_461_ = lean_unsigned_to_nat(1u);
v___x_462_ = lean_nat_dec_lt(v___x_461_, v_w_459_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_463_ = lean_unsigned_to_nat(0u);
v___x_464_ = lean_nat_dec_lt(v___x_463_, v_w_459_);
if (v___x_464_ == 0)
{
lean_object* v___x_465_; 
v___x_465_ = l_BitVec_ofNat(v_w_459_, v___x_463_);
lean_dec(v_w_459_);
return v___x_465_;
}
else
{
lean_dec(v_w_459_);
lean_inc(v_x_460_);
return v_x_460_;
}
}
else
{
lean_object* v_extendedBits_466_; lean_object* v___x_467_; 
v_extendedBits_466_ = l_BitVec_Bitblast_extractAndExtend(v_w_459_, v_w_459_, v_x_460_);
lean_inc(v_w_459_);
v___x_467_ = l_BitVec_Bitblast_cpopTree(v_w_459_, v_w_459_, v_extendedBits_466_);
lean_dec(v_w_459_);
return v___x_467_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec___boxed(lean_object* v_w_468_, lean_object* v_x_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_BitVec_Bitblast_cpopRec(v_w_468_, v_x_469_);
lean_dec(v_x_469_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(lean_object* v_w_471_, lean_object* v_x_472_, lean_object* v_rem_473_, lean_object* v_acc_474_){
_start:
{
lean_object* v_zero_475_; uint8_t v_isZero_476_; 
v_zero_475_ = lean_unsigned_to_nat(0u);
v_isZero_476_ = lean_nat_dec_eq(v_rem_473_, v_zero_475_);
if (v_isZero_476_ == 1)
{
lean_dec(v_rem_473_);
return v_acc_474_;
}
else
{
lean_object* v_one_477_; lean_object* v_n_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v_one_477_ = lean_unsigned_to_nat(1u);
v_n_478_ = lean_nat_sub(v_rem_473_, v_one_477_);
lean_dec(v_rem_473_);
v___x_479_ = lean_nat_mul(v_n_478_, v_w_471_);
v___x_480_ = l_BitVec_extractLsb_x27___redArg(v___x_479_, v_w_471_, v_x_472_);
lean_dec(v___x_479_);
v___x_481_ = l_BitVec_add(v_w_471_, v_acc_474_, v___x_480_);
lean_dec(v___x_480_);
lean_dec(v_acc_474_);
v_rem_473_ = v_n_478_;
v_acc_474_ = v___x_481_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg___boxed(lean_object* v_w_483_, lean_object* v_x_484_, lean_object* v_rem_485_, lean_object* v_acc_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_483_, v_x_484_, v_rem_485_, v_acc_486_);
lean_dec(v_x_484_);
lean_dec(v_w_483_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(lean_object* v_l_488_, lean_object* v_w_489_, lean_object* v_x_490_, lean_object* v_rem_491_, lean_object* v_acc_492_){
_start:
{
lean_object* v___x_493_; 
v___x_493_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_489_, v_x_490_, v_rem_491_, v_acc_492_);
return v___x_493_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___boxed(lean_object* v_l_494_, lean_object* v_w_495_, lean_object* v_x_496_, lean_object* v_rem_497_, lean_object* v_acc_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(v_l_494_, v_w_495_, v_x_496_, v_rem_497_, v_acc_498_);
lean_dec(v_x_496_);
lean_dec(v_w_495_);
lean_dec(v_l_494_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(lean_object* v_l_500_, lean_object* v_w_501_, lean_object* v_x_502_){
_start:
{
lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_503_ = lean_unsigned_to_nat(0u);
v___x_504_ = l_BitVec_ofNat(v_w_501_, v___x_503_);
v___x_505_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_501_, v_x_502_, v_l_500_, v___x_504_);
return v___x_505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec___boxed(lean_object* v_l_506_, lean_object* v_w_507_, lean_object* v_x_508_){
_start:
{
lean_object* v_res_509_; 
v_res_509_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(v_l_506_, v_w_507_, v_x_508_);
lean_dec(v_x_508_);
lean_dec(v_w_507_);
return v_res_509_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adcb(uint8_t v_x_510_, uint8_t v_y_511_, uint8_t v_c_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_BitVec_Bitblast_adcb(v_x_510_, v_y_511_, v_c_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adcb___boxed(lean_object* v_x_514_, lean_object* v_y_515_, lean_object* v_c_516_){
_start:
{
uint8_t v_x_boxed_517_; uint8_t v_y_boxed_518_; uint8_t v_c_boxed_519_; lean_object* v_res_520_; 
v_x_boxed_517_ = lean_unbox(v_x_514_);
v_y_boxed_518_ = lean_unbox(v_y_515_);
v_c_boxed_519_ = lean_unbox(v_c_516_);
v_res_520_ = l_BitVec_adcb(v_x_boxed_517_, v_y_boxed_518_, v_c_boxed_519_);
return v_res_520_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adc(lean_object* v_w_521_, lean_object* v_x_522_, lean_object* v_y_523_, uint8_t v_a_524_){
_start:
{
lean_object* v___x_525_; 
v___x_525_ = l_BitVec_Bitblast_adc(v_w_521_, v_x_522_, v_y_523_, v_a_524_);
return v___x_525_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adc___boxed(lean_object* v_w_526_, lean_object* v_x_527_, lean_object* v_y_528_, lean_object* v_a_529_){
_start:
{
uint8_t v_a_4__boxed_530_; lean_object* v_res_531_; 
v_a_4__boxed_530_ = lean_unbox(v_a_529_);
v_res_531_ = l_BitVec_adc(v_w_526_, v_x_527_, v_y_528_, v_a_4__boxed_530_);
lean_dec(v_w_526_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mulRec(lean_object* v_w_532_, lean_object* v_x_533_, lean_object* v_y_534_, lean_object* v_s_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l_BitVec_Bitblast_mulRec(v_w_532_, v_x_533_, v_y_534_, v_s_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mulRec___boxed(lean_object* v_w_537_, lean_object* v_x_538_, lean_object* v_y_539_, lean_object* v_s_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_BitVec_mulRec(v_w_537_, v_x_538_, v_y_539_, v_s_540_);
lean_dec(v_s_540_);
lean_dec(v_y_539_);
lean_dec(v_x_538_);
lean_dec(v_w_537_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec(lean_object* v_w_u2081_542_, lean_object* v_w_u2082_543_, lean_object* v_x_544_, lean_object* v_y_545_, lean_object* v_n_546_){
_start:
{
lean_object* v___x_547_; 
v___x_547_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_542_, v_w_u2082_543_, v_x_544_, v_y_545_, v_n_546_);
return v___x_547_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec___boxed(lean_object* v_w_u2081_548_, lean_object* v_w_u2082_549_, lean_object* v_x_550_, lean_object* v_y_551_, lean_object* v_n_552_){
_start:
{
lean_object* v_res_553_; 
v_res_553_ = l_BitVec_shiftLeftRec(v_w_u2081_548_, v_w_u2082_549_, v_x_550_, v_y_551_, v_n_552_);
lean_dec(v_n_552_);
lean_dec(v_y_551_);
lean_dec(v_x_550_);
lean_dec(v_w_u2082_549_);
lean_dec(v_w_u2081_548_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l_BitVec_DivModState_init(lean_object* v_w_554_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_BitVec_Bitblast_DivModState_init(v_w_554_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift(lean_object* v_w_556_, lean_object* v_args_557_, lean_object* v_qr_558_){
_start:
{
lean_object* v___x_559_; 
v___x_559_ = l_BitVec_Bitblast_divSubtractShift(v_w_556_, v_args_557_, v_qr_558_);
return v___x_559_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift___boxed(lean_object* v_w_560_, lean_object* v_args_561_, lean_object* v_qr_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_BitVec_divSubtractShift(v_w_560_, v_args_561_, v_qr_562_);
lean_dec_ref(v_args_561_);
lean_dec(v_w_560_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divRec(lean_object* v_w_564_, lean_object* v_m_565_, lean_object* v_args_566_, lean_object* v_qr_567_){
_start:
{
lean_object* v___x_568_; 
v___x_568_ = l_BitVec_Bitblast_divRec(v_w_564_, v_m_565_, v_args_566_, v_qr_567_);
return v___x_568_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divRec___boxed(lean_object* v_w_569_, lean_object* v_m_570_, lean_object* v_args_571_, lean_object* v_qr_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_BitVec_divRec(v_w_569_, v_m_570_, v_args_571_, v_qr_572_);
lean_dec_ref(v_args_571_);
lean_dec(v_w_569_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec(lean_object* v_w_u2081_574_, lean_object* v_w_u2082_575_, lean_object* v_x_576_, lean_object* v_y_577_, lean_object* v_n_578_){
_start:
{
lean_object* v___x_579_; 
v___x_579_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_574_, v_w_u2082_575_, v_x_576_, v_y_577_, v_n_578_);
return v___x_579_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec___boxed(lean_object* v_w_u2081_580_, lean_object* v_w_u2082_581_, lean_object* v_x_582_, lean_object* v_y_583_, lean_object* v_n_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_BitVec_sshiftRightRec(v_w_u2081_580_, v_w_u2082_581_, v_x_582_, v_y_583_, v_n_584_);
lean_dec(v_n_584_);
lean_dec(v_y_583_);
lean_dec(v_w_u2082_581_);
lean_dec(v_w_u2081_580_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg(lean_object* v_w_u2082_586_, lean_object* v_x_587_, lean_object* v_y_588_, lean_object* v_n_589_){
_start:
{
lean_object* v___x_590_; 
v___x_590_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_586_, v_x_587_, v_y_588_, v_n_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg___boxed(lean_object* v_w_u2082_591_, lean_object* v_x_592_, lean_object* v_y_593_, lean_object* v_n_594_){
_start:
{
lean_object* v_res_595_; 
v_res_595_ = l_BitVec_ushiftRightRec___redArg(v_w_u2082_591_, v_x_592_, v_y_593_, v_n_594_);
lean_dec(v_n_594_);
lean_dec(v_y_593_);
lean_dec(v_x_592_);
lean_dec(v_w_u2082_591_);
return v_res_595_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec(lean_object* v_w_u2081_596_, lean_object* v_w_u2082_597_, lean_object* v_x_598_, lean_object* v_y_599_, lean_object* v_n_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_597_, v_x_598_, v_y_599_, v_n_600_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___boxed(lean_object* v_w_u2081_602_, lean_object* v_w_u2082_603_, lean_object* v_x_604_, lean_object* v_y_605_, lean_object* v_n_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_BitVec_ushiftRightRec(v_w_u2081_602_, v_w_u2082_603_, v_x_604_, v_y_605_, v_n_606_);
lean_dec(v_n_606_);
lean_dec(v_y_605_);
lean_dec(v_x_604_);
lean_dec(v_w_u2082_603_);
lean_dec(v_w_u2081_602_);
return v_res_607_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uppcRec___redArg(lean_object* v_w_608_, lean_object* v_x_609_, lean_object* v_s_610_){
_start:
{
uint8_t v___x_611_; 
v___x_611_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_608_, v_x_609_, v_s_610_);
return v___x_611_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uppcRec___redArg___boxed(lean_object* v_w_612_, lean_object* v_x_613_, lean_object* v_s_614_){
_start:
{
uint8_t v_res_615_; lean_object* v_r_616_; 
v_res_615_ = l_BitVec_uppcRec___redArg(v_w_612_, v_x_613_, v_s_614_);
lean_dec(v_x_613_);
lean_dec(v_w_612_);
v_r_616_ = lean_box(v_res_615_);
return v_r_616_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uppcRec(lean_object* v_w_617_, lean_object* v_x_618_, lean_object* v_s_619_, lean_object* v_hs_620_){
_start:
{
uint8_t v___x_621_; 
v___x_621_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_617_, v_x_618_, v_s_619_);
return v___x_621_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uppcRec___boxed(lean_object* v_w_622_, lean_object* v_x_623_, lean_object* v_s_624_, lean_object* v_hs_625_){
_start:
{
uint8_t v_res_626_; lean_object* v_r_627_; 
v_res_626_ = l_BitVec_uppcRec(v_w_622_, v_x_623_, v_s_624_, v_hs_625_);
lean_dec(v_x_623_);
lean_dec(v_w_622_);
v_r_627_ = lean_box(v_res_626_);
return v_r_627_;
}
}
LEAN_EXPORT uint8_t l_BitVec_aandRec___redArg(lean_object* v_w_628_, lean_object* v_x_629_, lean_object* v_y_630_, lean_object* v_s_631_){
_start:
{
uint8_t v___x_632_; 
v___x_632_ = l_BitVec_Bitblast_aandRec___redArg(v_w_628_, v_x_629_, v_y_630_, v_s_631_);
return v___x_632_;
}
}
LEAN_EXPORT lean_object* l_BitVec_aandRec___redArg___boxed(lean_object* v_w_633_, lean_object* v_x_634_, lean_object* v_y_635_, lean_object* v_s_636_){
_start:
{
uint8_t v_res_637_; lean_object* v_r_638_; 
v_res_637_ = l_BitVec_aandRec___redArg(v_w_633_, v_x_634_, v_y_635_, v_s_636_);
lean_dec(v_y_635_);
lean_dec(v_x_634_);
lean_dec(v_w_633_);
v_r_638_ = lean_box(v_res_637_);
return v_r_638_;
}
}
LEAN_EXPORT uint8_t l_BitVec_aandRec(lean_object* v_w_639_, lean_object* v_x_640_, lean_object* v_y_641_, lean_object* v_s_642_, lean_object* v_hs_643_){
_start:
{
uint8_t v___x_644_; 
v___x_644_ = l_BitVec_Bitblast_aandRec___redArg(v_w_639_, v_x_640_, v_y_641_, v_s_642_);
return v___x_644_;
}
}
LEAN_EXPORT lean_object* l_BitVec_aandRec___boxed(lean_object* v_w_645_, lean_object* v_x_646_, lean_object* v_y_647_, lean_object* v_s_648_, lean_object* v_hs_649_){
_start:
{
uint8_t v_res_650_; lean_object* v_r_651_; 
v_res_650_ = l_BitVec_aandRec(v_w_645_, v_x_646_, v_y_647_, v_s_648_, v_hs_649_);
lean_dec(v_y_647_);
lean_dec(v_x_646_);
lean_dec(v_w_645_);
v_r_651_ = lean_box(v_res_650_);
return v_r_651_;
}
}
LEAN_EXPORT uint8_t l_BitVec_resRec___redArg(lean_object* v_w_652_, lean_object* v_x_653_, lean_object* v_y_654_, lean_object* v_s_655_){
_start:
{
uint8_t v___x_656_; 
v___x_656_ = l_BitVec_Bitblast_resRec___redArg(v_w_652_, v_x_653_, v_y_654_, v_s_655_);
return v___x_656_;
}
}
LEAN_EXPORT lean_object* l_BitVec_resRec___redArg___boxed(lean_object* v_w_657_, lean_object* v_x_658_, lean_object* v_y_659_, lean_object* v_s_660_){
_start:
{
uint8_t v_res_661_; lean_object* v_r_662_; 
v_res_661_ = l_BitVec_resRec___redArg(v_w_657_, v_x_658_, v_y_659_, v_s_660_);
lean_dec(v_y_659_);
lean_dec(v_x_658_);
lean_dec(v_w_657_);
v_r_662_ = lean_box(v_res_661_);
return v_r_662_;
}
}
LEAN_EXPORT uint8_t l_BitVec_resRec(lean_object* v_w_663_, lean_object* v_x_664_, lean_object* v_y_665_, lean_object* v_s_666_, lean_object* v_hs_667_, lean_object* v_hslt_668_){
_start:
{
uint8_t v___x_669_; 
v___x_669_ = l_BitVec_Bitblast_resRec___redArg(v_w_663_, v_x_664_, v_y_665_, v_s_666_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_BitVec_resRec___boxed(lean_object* v_w_670_, lean_object* v_x_671_, lean_object* v_y_672_, lean_object* v_s_673_, lean_object* v_hs_674_, lean_object* v_hslt_675_){
_start:
{
uint8_t v_res_676_; lean_object* v_r_677_; 
v_res_676_ = l_BitVec_resRec(v_w_670_, v_x_671_, v_y_672_, v_s_673_, v_hs_674_, v_hslt_675_);
lean_dec(v_y_672_);
lean_dec(v_x_671_);
lean_dec(v_w_670_);
v_r_677_ = lean_box(v_res_676_);
return v_r_677_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg(lean_object* v_idx_678_, lean_object* v_len_679_, lean_object* v_x_680_){
_start:
{
lean_object* v___x_681_; 
v___x_681_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_678_, v_len_679_, v_x_680_);
return v___x_681_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg___boxed(lean_object* v_idx_682_, lean_object* v_len_683_, lean_object* v_x_684_){
_start:
{
lean_object* v_res_685_; 
v_res_685_ = l_BitVec_extractAndExtendBit___redArg(v_idx_682_, v_len_683_, v_x_684_);
lean_dec(v_x_684_);
lean_dec(v_len_683_);
lean_dec(v_idx_682_);
return v_res_685_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit(lean_object* v_w_686_, lean_object* v_idx_687_, lean_object* v_len_688_, lean_object* v_x_689_){
_start:
{
lean_object* v___x_690_; 
v___x_690_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_687_, v_len_688_, v_x_689_);
return v___x_690_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___boxed(lean_object* v_w_691_, lean_object* v_idx_692_, lean_object* v_len_693_, lean_object* v_x_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_BitVec_extractAndExtendBit(v_w_691_, v_idx_692_, v_len_693_, v_x_694_);
lean_dec(v_x_694_);
lean_dec(v_len_693_);
lean_dec(v_idx_692_);
lean_dec(v_w_691_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg(lean_object* v_w_696_, lean_object* v_k_697_, lean_object* v_len_698_, lean_object* v_x_699_, lean_object* v_acc_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_696_, v_k_697_, v_len_698_, v_x_699_, v_acc_700_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg___boxed(lean_object* v_w_702_, lean_object* v_k_703_, lean_object* v_len_704_, lean_object* v_x_705_, lean_object* v_acc_706_){
_start:
{
lean_object* v_res_707_; 
v_res_707_ = l_BitVec_extractAndExtendAux___redArg(v_w_702_, v_k_703_, v_len_704_, v_x_705_, v_acc_706_);
lean_dec(v_x_705_);
lean_dec(v_len_704_);
lean_dec(v_w_702_);
return v_res_707_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux(lean_object* v_w_708_, lean_object* v_k_709_, lean_object* v_len_710_, lean_object* v_x_711_, lean_object* v_acc_712_, lean_object* v_hle_713_){
_start:
{
lean_object* v___x_714_; 
v___x_714_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_708_, v_k_709_, v_len_710_, v_x_711_, v_acc_712_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___boxed(lean_object* v_w_715_, lean_object* v_k_716_, lean_object* v_len_717_, lean_object* v_x_718_, lean_object* v_acc_719_, lean_object* v_hle_720_){
_start:
{
lean_object* v_res_721_; 
v_res_721_ = l_BitVec_extractAndExtendAux(v_w_715_, v_k_716_, v_len_717_, v_x_718_, v_acc_719_, v_hle_720_);
lean_dec(v_x_718_);
lean_dec(v_len_717_);
lean_dec(v_w_715_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend(lean_object* v_w_722_, lean_object* v_len_723_, lean_object* v_x_724_){
_start:
{
lean_object* v___x_725_; 
v___x_725_ = l_BitVec_Bitblast_extractAndExtend(v_w_722_, v_len_723_, v_x_724_);
return v___x_725_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend___boxed(lean_object* v_w_726_, lean_object* v_len_727_, lean_object* v_x_728_){
_start:
{
lean_object* v_res_729_; 
v_res_729_ = l_BitVec_extractAndExtend(v_w_726_, v_len_727_, v_x_728_);
lean_dec(v_x_728_);
lean_dec(v_len_727_);
lean_dec(v_w_726_);
return v_res_729_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg(lean_object* v_len_730_, lean_object* v_w_731_, lean_object* v_iterNum_732_, lean_object* v_oldLayer_733_, lean_object* v_newLayer_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_730_, v_w_731_, v_iterNum_732_, v_oldLayer_733_, v_newLayer_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg___boxed(lean_object* v_len_736_, lean_object* v_w_737_, lean_object* v_iterNum_738_, lean_object* v_oldLayer_739_, lean_object* v_newLayer_740_){
_start:
{
lean_object* v_res_741_; 
v_res_741_ = l_BitVec_cpopLayer___redArg(v_len_736_, v_w_737_, v_iterNum_738_, v_oldLayer_739_, v_newLayer_740_);
lean_dec(v_oldLayer_739_);
lean_dec(v_w_737_);
lean_dec(v_len_736_);
return v_res_741_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer(lean_object* v_len_742_, lean_object* v_w_743_, lean_object* v_iterNum_744_, lean_object* v_oldLayer_745_, lean_object* v_newLayer_746_, lean_object* v_hold_747_){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_742_, v_w_743_, v_iterNum_744_, v_oldLayer_745_, v_newLayer_746_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___boxed(lean_object* v_len_749_, lean_object* v_w_750_, lean_object* v_iterNum_751_, lean_object* v_oldLayer_752_, lean_object* v_newLayer_753_, lean_object* v_hold_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_BitVec_cpopLayer(v_len_749_, v_w_750_, v_iterNum_751_, v_oldLayer_752_, v_newLayer_753_, v_hold_754_);
lean_dec(v_oldLayer_752_);
lean_dec(v_w_750_);
lean_dec(v_len_749_);
return v_res_755_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopTree(lean_object* v_len_756_, lean_object* v_w_757_, lean_object* v_l_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l_BitVec_Bitblast_cpopTree(v_len_756_, v_w_757_, v_l_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopTree___boxed(lean_object* v_len_760_, lean_object* v_w_761_, lean_object* v_l_762_){
_start:
{
lean_object* v_res_763_; 
v_res_763_ = l_BitVec_cpopTree(v_len_760_, v_w_761_, v_l_762_);
lean_dec(v_w_761_);
return v_res_763_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopRec(lean_object* v_w_764_, lean_object* v_x_765_){
_start:
{
lean_object* v___x_766_; 
v___x_766_ = l_BitVec_Bitblast_cpopRec(v_w_764_, v_x_765_);
return v___x_766_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopRec___boxed(lean_object* v_w_767_, lean_object* v_x_768_){
_start:
{
lean_object* v_res_769_; 
v_res_769_ = l_BitVec_cpopRec(v_w_767_, v_x_768_);
lean_dec(v_x_768_);
return v_res_769_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Bitwise_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_DivMod(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Folds(uint8_t builtin);
lean_object* runtime_initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_ByCases(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Bootstrap(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_BitVec_Decidable(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Pow(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Div_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Mod(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Simproc(uint8_t builtin);
lean_object* runtime_initialize_Init_TacticsExtra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_BitVec_Bitblast(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_DivMod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Folds(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Decidable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Div_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Mod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_BitVec_Bitblast(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Bitwise_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Int_DivMod(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Folds(uint8_t builtin);
lean_object* initialize_Init_BinderPredicates(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Lemmas(uint8_t builtin);
lean_object* initialize_Init_ByCases(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Bootstrap(uint8_t builtin);
lean_object* initialize_Init_Data_BitVec_Decidable(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Pow(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Div_Lemmas(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Mod(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Simproc(uint8_t builtin);
lean_object* initialize_Init_TacticsExtra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_BitVec_Bitblast(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Bitwise_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_DivMod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Folds(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_BinderPredicates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_ByCases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Bootstrap(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_BitVec_Decidable(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Pow(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Div_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Mod(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Simproc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_TacticsExtra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_BitVec_Bitblast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_BitVec_Bitblast(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_BitVec_Bitblast(builtin);
}
#ifdef __cplusplus
}
#endif
