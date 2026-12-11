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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* v_n_149_; lean_object* v_d_150_; lean_object* v_wn_151_; lean_object* v_wr_152_; lean_object* v_q_153_; lean_object* v_r_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_176_; 
v_n_149_ = lean_ctor_get(v_args_147_, 0);
v_d_150_ = lean_ctor_get(v_args_147_, 1);
v_wn_151_ = lean_ctor_get(v_qr_148_, 0);
v_wr_152_ = lean_ctor_get(v_qr_148_, 1);
v_q_153_ = lean_ctor_get(v_qr_148_, 2);
v_r_154_ = lean_ctor_get(v_qr_148_, 3);
v_isSharedCheck_176_ = !lean_is_exclusive(v_qr_148_);
if (v_isSharedCheck_176_ == 0)
{
v___x_156_ = v_qr_148_;
v_isShared_157_ = v_isSharedCheck_176_;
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
v_isShared_157_ = v_isSharedCheck_176_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v___x_158_; lean_object* v_wn_159_; lean_object* v_wr_160_; uint8_t v___x_161_; lean_object* v_r_x27_162_; lean_object* v___x_163_; uint8_t v___x_164_; 
v___x_158_ = lean_unsigned_to_nat(1u);
v_wn_159_ = lean_nat_sub(v_wn_151_, v___x_158_);
lean_dec(v_wn_151_);
v_wr_160_ = lean_nat_add(v_wr_152_, v___x_158_);
lean_dec(v_wr_152_);
v___x_161_ = l_Nat_testBit(v_n_149_, v_wn_159_);
v_r_x27_162_ = l_BitVec_shiftConcat(v_w_146_, v_r_154_, v___x_161_);
lean_dec(v_r_154_);
v___x_163_ = lean_nat_add(v_r_x27_162_, v___x_158_);
v___x_164_ = lean_nat_dec_le(v___x_163_, v_d_150_);
lean_dec(v___x_163_);
if (v___x_164_ == 0)
{
uint8_t v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_169_; 
v___x_165_ = 1;
v___x_166_ = l_BitVec_shiftConcat(v_w_146_, v_q_153_, v___x_165_);
lean_dec(v_q_153_);
v___x_167_ = l_BitVec_sub(v_w_146_, v_r_x27_162_, v_d_150_);
lean_dec(v_r_x27_162_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 3, v___x_167_);
lean_ctor_set(v___x_156_, 2, v___x_166_);
lean_ctor_set(v___x_156_, 1, v_wr_160_);
lean_ctor_set(v___x_156_, 0, v_wn_159_);
v___x_169_ = v___x_156_;
goto v_reusejp_168_;
}
else
{
lean_object* v_reuseFailAlloc_170_; 
v_reuseFailAlloc_170_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_170_, 0, v_wn_159_);
lean_ctor_set(v_reuseFailAlloc_170_, 1, v_wr_160_);
lean_ctor_set(v_reuseFailAlloc_170_, 2, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_170_, 3, v___x_167_);
v___x_169_ = v_reuseFailAlloc_170_;
goto v_reusejp_168_;
}
v_reusejp_168_:
{
return v___x_169_;
}
}
else
{
uint8_t v___x_171_; lean_object* v___x_172_; lean_object* v___x_174_; 
v___x_171_ = 0;
v___x_172_ = l_BitVec_shiftConcat(v_w_146_, v_q_153_, v___x_171_);
lean_dec(v_q_153_);
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 3, v_r_x27_162_);
lean_ctor_set(v___x_156_, 2, v___x_172_);
lean_ctor_set(v___x_156_, 1, v_wr_160_);
lean_ctor_set(v___x_156_, 0, v_wn_159_);
v___x_174_ = v___x_156_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v_wn_159_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_wr_160_);
lean_ctor_set(v_reuseFailAlloc_175_, 2, v___x_172_);
lean_ctor_set(v_reuseFailAlloc_175_, 3, v_r_x27_162_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift___boxed(lean_object* v_w_177_, lean_object* v_args_178_, lean_object* v_qr_179_){
_start:
{
lean_object* v_res_180_; 
v_res_180_ = l_BitVec_Bitblast_divSubtractShift(v_w_177_, v_args_178_, v_qr_179_);
lean_dec_ref(v_args_178_);
lean_dec(v_w_177_);
return v_res_180_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec(lean_object* v_w_181_, lean_object* v_m_182_, lean_object* v_args_183_, lean_object* v_qr_184_){
_start:
{
lean_object* v_zero_185_; uint8_t v_isZero_186_; 
v_zero_185_ = lean_unsigned_to_nat(0u);
v_isZero_186_ = lean_nat_dec_eq(v_m_182_, v_zero_185_);
if (v_isZero_186_ == 1)
{
lean_dec(v_m_182_);
return v_qr_184_;
}
else
{
lean_object* v_one_187_; lean_object* v_n_188_; lean_object* v___x_189_; 
v_one_187_ = lean_unsigned_to_nat(1u);
v_n_188_ = lean_nat_sub(v_m_182_, v_one_187_);
lean_dec(v_m_182_);
v___x_189_ = l_BitVec_Bitblast_divSubtractShift(v_w_181_, v_args_183_, v_qr_184_);
v_m_182_ = v_n_188_;
v_qr_184_ = v___x_189_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec___boxed(lean_object* v_w_191_, lean_object* v_m_192_, lean_object* v_args_193_, lean_object* v_qr_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_BitVec_Bitblast_divRec(v_w_191_, v_m_192_, v_args_193_, v_qr_194_);
lean_dec_ref(v_args_193_);
lean_dec(v_w_191_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec(lean_object* v_w_u2081_196_, lean_object* v_w_u2082_197_, lean_object* v_x_198_, lean_object* v_y_199_, lean_object* v_n_200_){
_start:
{
lean_object* v___x_201_; lean_object* v_shiftAmt_202_; lean_object* v_zero_203_; uint8_t v_isZero_204_; 
v___x_201_ = l_BitVec_twoPow(v_w_u2082_197_, v_n_200_);
v_shiftAmt_202_ = lean_nat_land(v_y_199_, v___x_201_);
lean_dec(v___x_201_);
v_zero_203_ = lean_unsigned_to_nat(0u);
v_isZero_204_ = lean_nat_dec_eq(v_n_200_, v_zero_203_);
if (v_isZero_204_ == 1)
{
lean_object* v___x_205_; 
v___x_205_ = l_BitVec_sshiftRight(v_w_u2081_196_, v_x_198_, v_shiftAmt_202_);
lean_dec(v_shiftAmt_202_);
return v___x_205_;
}
else
{
lean_object* v_one_206_; lean_object* v_n_207_; lean_object* v___x_208_; lean_object* v___x_209_; 
v_one_206_ = lean_unsigned_to_nat(1u);
v_n_207_ = lean_nat_sub(v_n_200_, v_one_206_);
v___x_208_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_196_, v_w_u2082_197_, v_x_198_, v_y_199_, v_n_207_);
lean_dec(v_n_207_);
v___x_209_ = l_BitVec_sshiftRight(v_w_u2081_196_, v___x_208_, v_shiftAmt_202_);
lean_dec(v_shiftAmt_202_);
return v___x_209_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec___boxed(lean_object* v_w_u2081_210_, lean_object* v_w_u2082_211_, lean_object* v_x_212_, lean_object* v_y_213_, lean_object* v_n_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_210_, v_w_u2082_211_, v_x_212_, v_y_213_, v_n_214_);
lean_dec(v_n_214_);
lean_dec(v_y_213_);
lean_dec(v_w_u2082_211_);
lean_dec(v_w_u2081_210_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg(lean_object* v_w_u2082_216_, lean_object* v_x_217_, lean_object* v_y_218_, lean_object* v_n_219_){
_start:
{
lean_object* v___x_220_; lean_object* v_shiftAmt_221_; lean_object* v_zero_222_; uint8_t v_isZero_223_; 
v___x_220_ = l_BitVec_twoPow(v_w_u2082_216_, v_n_219_);
v_shiftAmt_221_ = lean_nat_land(v_y_218_, v___x_220_);
lean_dec(v___x_220_);
v_zero_222_ = lean_unsigned_to_nat(0u);
v_isZero_223_ = lean_nat_dec_eq(v_n_219_, v_zero_222_);
if (v_isZero_223_ == 1)
{
lean_object* v___x_224_; 
v___x_224_ = lean_nat_shiftr(v_x_217_, v_shiftAmt_221_);
lean_dec(v_shiftAmt_221_);
return v___x_224_;
}
else
{
lean_object* v_one_225_; lean_object* v_n_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v_one_225_ = lean_unsigned_to_nat(1u);
v_n_226_ = lean_nat_sub(v_n_219_, v_one_225_);
v___x_227_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_216_, v_x_217_, v_y_218_, v_n_226_);
lean_dec(v_n_226_);
v___x_228_ = lean_nat_shiftr(v___x_227_, v_shiftAmt_221_);
lean_dec(v_shiftAmt_221_);
lean_dec(v___x_227_);
return v___x_228_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg___boxed(lean_object* v_w_u2082_229_, lean_object* v_x_230_, lean_object* v_y_231_, lean_object* v_n_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_229_, v_x_230_, v_y_231_, v_n_232_);
lean_dec(v_n_232_);
lean_dec(v_y_231_);
lean_dec(v_x_230_);
lean_dec(v_w_u2082_229_);
return v_res_233_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec(lean_object* v_w_u2081_234_, lean_object* v_w_u2082_235_, lean_object* v_x_236_, lean_object* v_y_237_, lean_object* v_n_238_){
_start:
{
lean_object* v___x_239_; 
v___x_239_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_235_, v_x_236_, v_y_237_, v_n_238_);
return v___x_239_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___boxed(lean_object* v_w_u2081_240_, lean_object* v_w_u2082_241_, lean_object* v_x_242_, lean_object* v_y_243_, lean_object* v_n_244_){
_start:
{
lean_object* v_res_245_; 
v_res_245_ = l_BitVec_Bitblast_ushiftRightRec(v_w_u2081_240_, v_w_u2082_241_, v_x_242_, v_y_243_, v_n_244_);
lean_dec(v_n_244_);
lean_dec(v_y_243_);
lean_dec(v_x_242_);
lean_dec(v_w_u2082_241_);
lean_dec(v_w_u2081_240_);
return v_res_245_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec___redArg(lean_object* v_w_246_, lean_object* v_x_247_, lean_object* v_s_248_){
_start:
{
lean_object* v_zero_249_; uint8_t v_isZero_250_; 
v_zero_249_ = lean_unsigned_to_nat(0u);
v_isZero_250_ = lean_nat_dec_eq(v_s_248_, v_zero_249_);
if (v_isZero_250_ == 1)
{
uint8_t v___x_251_; 
lean_dec(v_s_248_);
v___x_251_ = lean_nat_dec_lt(v_zero_249_, v_w_246_);
if (v___x_251_ == 0)
{
return v___x_251_;
}
else
{
lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_252_ = lean_unsigned_to_nat(1u);
v___x_253_ = lean_nat_sub(v_w_246_, v___x_252_);
v___x_254_ = l_Nat_testBit(v_x_247_, v___x_253_);
lean_dec(v___x_253_);
return v___x_254_;
}
}
else
{
lean_object* v_one_255_; lean_object* v_n_256_; lean_object* v___x_257_; lean_object* v___x_258_; uint8_t v___x_259_; 
v_one_255_ = lean_unsigned_to_nat(1u);
v_n_256_ = lean_nat_sub(v_s_248_, v_one_255_);
lean_dec(v_s_248_);
v___x_257_ = lean_nat_sub(v_w_246_, v_one_255_);
v___x_258_ = lean_nat_sub(v___x_257_, v_n_256_);
lean_dec(v___x_257_);
v___x_259_ = l_Nat_testBit(v_x_247_, v___x_258_);
lean_dec(v___x_258_);
if (v___x_259_ == 0)
{
v_s_248_ = v_n_256_;
goto _start;
}
else
{
lean_dec(v_n_256_);
return v___x_259_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___redArg___boxed(lean_object* v_w_261_, lean_object* v_x_262_, lean_object* v_s_263_){
_start:
{
uint8_t v_res_264_; lean_object* v_r_265_; 
v_res_264_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_261_, v_x_262_, v_s_263_);
lean_dec(v_x_262_);
lean_dec(v_w_261_);
v_r_265_ = lean_box(v_res_264_);
return v_r_265_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec(lean_object* v_w_266_, lean_object* v_x_267_, lean_object* v_s_268_, lean_object* v_hs_269_){
_start:
{
uint8_t v___x_270_; 
v___x_270_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_266_, v_x_267_, v_s_268_);
return v___x_270_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___boxed(lean_object* v_w_271_, lean_object* v_x_272_, lean_object* v_s_273_, lean_object* v_hs_274_){
_start:
{
uint8_t v_res_275_; lean_object* v_r_276_; 
v_res_275_ = l_BitVec_Bitblast_uppcRec(v_w_271_, v_x_272_, v_s_273_, v_hs_274_);
lean_dec(v_x_272_);
lean_dec(v_w_271_);
v_r_276_ = lean_box(v_res_275_);
return v_r_276_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec___redArg(lean_object* v_w_277_, lean_object* v_x_278_, lean_object* v_y_279_, lean_object* v_s_280_){
_start:
{
uint8_t v___x_281_; 
v___x_281_ = l_Nat_testBit(v_y_279_, v_s_280_);
if (v___x_281_ == 0)
{
lean_dec(v_s_280_);
return v___x_281_;
}
else
{
uint8_t v___x_282_; 
v___x_282_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_277_, v_x_278_, v_s_280_);
return v___x_282_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___redArg___boxed(lean_object* v_w_283_, lean_object* v_x_284_, lean_object* v_y_285_, lean_object* v_s_286_){
_start:
{
uint8_t v_res_287_; lean_object* v_r_288_; 
v_res_287_ = l_BitVec_Bitblast_aandRec___redArg(v_w_283_, v_x_284_, v_y_285_, v_s_286_);
lean_dec(v_y_285_);
lean_dec(v_x_284_);
lean_dec(v_w_283_);
v_r_288_ = lean_box(v_res_287_);
return v_r_288_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec(lean_object* v_w_289_, lean_object* v_x_290_, lean_object* v_y_291_, lean_object* v_s_292_, lean_object* v_hs_293_){
_start:
{
uint8_t v___x_294_; 
v___x_294_ = l_BitVec_Bitblast_aandRec___redArg(v_w_289_, v_x_290_, v_y_291_, v_s_292_);
return v___x_294_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___boxed(lean_object* v_w_295_, lean_object* v_x_296_, lean_object* v_y_297_, lean_object* v_s_298_, lean_object* v_hs_299_){
_start:
{
uint8_t v_res_300_; lean_object* v_r_301_; 
v_res_300_ = l_BitVec_Bitblast_aandRec(v_w_295_, v_x_296_, v_y_297_, v_s_298_, v_hs_299_);
lean_dec(v_y_297_);
lean_dec(v_x_296_);
lean_dec(v_w_295_);
v_r_301_ = lean_box(v_res_300_);
return v_r_301_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec___redArg(lean_object* v_w_302_, lean_object* v_x_303_, lean_object* v_y_304_, lean_object* v_s_305_){
_start:
{
lean_object* v_zero_306_; uint8_t v_isZero_307_; lean_object* v_one_308_; lean_object* v_n_309_; uint8_t v_isZero_310_; 
v_zero_306_ = lean_unsigned_to_nat(0u);
v_isZero_307_ = lean_nat_dec_eq(v_s_305_, v_zero_306_);
v_one_308_ = lean_unsigned_to_nat(1u);
v_n_309_ = lean_nat_sub(v_s_305_, v_one_308_);
v_isZero_310_ = lean_nat_dec_eq(v_n_309_, v_zero_306_);
if (v_isZero_310_ == 1)
{
uint8_t v___x_311_; 
lean_dec(v_n_309_);
lean_dec(v_s_305_);
v___x_311_ = l_BitVec_Bitblast_aandRec___redArg(v_w_302_, v_x_303_, v_y_304_, v_one_308_);
return v___x_311_;
}
else
{
uint8_t v___x_312_; 
v___x_312_ = l_BitVec_Bitblast_resRec___redArg(v_w_302_, v_x_303_, v_y_304_, v_n_309_);
if (v___x_312_ == 0)
{
uint8_t v___x_313_; 
v___x_313_ = l_BitVec_Bitblast_aandRec___redArg(v_w_302_, v_x_303_, v_y_304_, v_s_305_);
return v___x_313_;
}
else
{
lean_dec(v_s_305_);
return v___x_312_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___redArg___boxed(lean_object* v_w_314_, lean_object* v_x_315_, lean_object* v_y_316_, lean_object* v_s_317_){
_start:
{
uint8_t v_res_318_; lean_object* v_r_319_; 
v_res_318_ = l_BitVec_Bitblast_resRec___redArg(v_w_314_, v_x_315_, v_y_316_, v_s_317_);
lean_dec(v_y_316_);
lean_dec(v_x_315_);
lean_dec(v_w_314_);
v_r_319_ = lean_box(v_res_318_);
return v_r_319_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec(lean_object* v_w_320_, lean_object* v_x_321_, lean_object* v_y_322_, lean_object* v_s_323_, lean_object* v_hs_324_, lean_object* v_hslt_325_){
_start:
{
uint8_t v___x_326_; 
v___x_326_ = l_BitVec_Bitblast_resRec___redArg(v_w_320_, v_x_321_, v_y_322_, v_s_323_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___boxed(lean_object* v_w_327_, lean_object* v_x_328_, lean_object* v_y_329_, lean_object* v_s_330_, lean_object* v_hs_331_, lean_object* v_hslt_332_){
_start:
{
uint8_t v_res_333_; lean_object* v_r_334_; 
v_res_333_ = l_BitVec_Bitblast_resRec(v_w_327_, v_x_328_, v_y_329_, v_s_330_, v_hs_331_, v_hslt_332_);
lean_dec(v_y_329_);
lean_dec(v_x_328_);
lean_dec(v_w_327_);
v_r_334_ = lean_box(v_res_333_);
return v_r_334_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg(lean_object* v_idx_335_, lean_object* v_len_336_, lean_object* v_x_337_){
_start:
{
lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v___x_338_ = lean_unsigned_to_nat(1u);
v___x_339_ = l_BitVec_extractLsb_x27___redArg(v_idx_335_, v___x_338_, v_x_337_);
v___x_340_ = l_BitVec_setWidth(v___x_338_, v_len_336_, v___x_339_);
lean_dec(v___x_339_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg___boxed(lean_object* v_idx_341_, lean_object* v_len_342_, lean_object* v_x_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_341_, v_len_342_, v_x_343_);
lean_dec(v_x_343_);
lean_dec(v_len_342_);
lean_dec(v_idx_341_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit(lean_object* v_w_345_, lean_object* v_idx_346_, lean_object* v_len_347_, lean_object* v_x_348_){
_start:
{
lean_object* v___x_349_; 
v___x_349_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_346_, v_len_347_, v_x_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___boxed(lean_object* v_w_350_, lean_object* v_idx_351_, lean_object* v_len_352_, lean_object* v_x_353_){
_start:
{
lean_object* v_res_354_; 
v_res_354_ = l_BitVec_Bitblast_extractAndExtendBit(v_w_350_, v_idx_351_, v_len_352_, v_x_353_);
lean_dec(v_x_353_);
lean_dec(v_len_352_);
lean_dec(v_idx_351_);
lean_dec(v_w_350_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg(lean_object* v_w_355_, lean_object* v_k_356_, lean_object* v_len_357_, lean_object* v_x_358_, lean_object* v_acc_359_){
_start:
{
lean_object* v___x_360_; lean_object* v_zero_361_; uint8_t v_isZero_362_; 
v___x_360_ = lean_nat_sub(v_w_355_, v_k_356_);
v_zero_361_ = lean_unsigned_to_nat(0u);
v_isZero_362_ = lean_nat_dec_eq(v___x_360_, v_zero_361_);
lean_dec(v___x_360_);
if (v_isZero_362_ == 1)
{
lean_dec(v_k_356_);
return v_acc_359_;
}
else
{
lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v_acc_x27_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_363_ = lean_nat_mul(v_k_356_, v_len_357_);
v___x_364_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_k_356_, v_len_357_, v_x_358_);
v_acc_x27_365_ = l_BitVec_append___redArg(v___x_363_, v___x_364_, v_acc_359_);
lean_dec(v_acc_359_);
lean_dec(v___x_364_);
lean_dec(v___x_363_);
v___x_366_ = lean_unsigned_to_nat(1u);
v___x_367_ = lean_nat_add(v_k_356_, v___x_366_);
lean_dec(v_k_356_);
v_k_356_ = v___x_367_;
v_acc_359_ = v_acc_x27_365_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg___boxed(lean_object* v_w_369_, lean_object* v_k_370_, lean_object* v_len_371_, lean_object* v_x_372_, lean_object* v_acc_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_369_, v_k_370_, v_len_371_, v_x_372_, v_acc_373_);
lean_dec(v_x_372_);
lean_dec(v_len_371_);
lean_dec(v_w_369_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux(lean_object* v_w_375_, lean_object* v_k_376_, lean_object* v_len_377_, lean_object* v_x_378_, lean_object* v_acc_379_, lean_object* v_hle_380_){
_start:
{
lean_object* v___x_381_; 
v___x_381_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_375_, v_k_376_, v_len_377_, v_x_378_, v_acc_379_);
return v___x_381_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___boxed(lean_object* v_w_382_, lean_object* v_k_383_, lean_object* v_len_384_, lean_object* v_x_385_, lean_object* v_acc_386_, lean_object* v_hle_387_){
_start:
{
lean_object* v_res_388_; 
v_res_388_ = l_BitVec_Bitblast_extractAndExtendAux(v_w_382_, v_k_383_, v_len_384_, v_x_385_, v_acc_386_, v_hle_387_);
lean_dec(v_x_385_);
lean_dec(v_len_384_);
lean_dec(v_w_382_);
return v_res_388_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg(lean_object* v_x_389_, lean_object* v_h__1_390_, lean_object* v_h__2_391_){
_start:
{
lean_object* v_zero_392_; uint8_t v_isZero_393_; 
v_zero_392_ = lean_unsigned_to_nat(0u);
v_isZero_393_ = lean_nat_dec_eq(v_x_389_, v_zero_392_);
if (v_isZero_393_ == 1)
{
lean_object* v___x_394_; 
lean_dec(v_h__2_391_);
v___x_394_ = lean_apply_1(v_h__1_390_, lean_box(0));
return v___x_394_;
}
else
{
lean_object* v_one_395_; lean_object* v_n_396_; lean_object* v___x_397_; 
lean_dec(v_h__1_390_);
v_one_395_ = lean_unsigned_to_nat(1u);
v_n_396_ = lean_nat_sub(v_x_389_, v_one_395_);
v___x_397_ = lean_apply_2(v_h__2_391_, v_n_396_, lean_box(0));
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg___boxed(lean_object* v_x_398_, lean_object* v_h__1_399_, lean_object* v_h__2_400_){
_start:
{
lean_object* v_res_401_; 
v_res_401_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg(v_x_398_, v_h__1_399_, v_h__2_400_);
lean_dec(v_x_398_);
return v_res_401_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter(lean_object* v_motive_402_, lean_object* v_x_403_, lean_object* v_h__1_404_, lean_object* v_h__2_405_){
_start:
{
lean_object* v_zero_406_; uint8_t v_isZero_407_; 
v_zero_406_ = lean_unsigned_to_nat(0u);
v_isZero_407_ = lean_nat_dec_eq(v_x_403_, v_zero_406_);
if (v_isZero_407_ == 1)
{
lean_object* v___x_408_; 
lean_dec(v_h__2_405_);
v___x_408_ = lean_apply_1(v_h__1_404_, lean_box(0));
return v___x_408_;
}
else
{
lean_object* v_one_409_; lean_object* v_n_410_; lean_object* v___x_411_; 
lean_dec(v_h__1_404_);
v_one_409_ = lean_unsigned_to_nat(1u);
v_n_410_ = lean_nat_sub(v_x_403_, v_one_409_);
v___x_411_ = lean_apply_2(v_h__2_405_, v_n_410_, lean_box(0));
return v___x_411_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___boxed(lean_object* v_motive_412_, lean_object* v_x_413_, lean_object* v_h__1_414_, lean_object* v_h__2_415_){
_start:
{
lean_object* v_res_416_; 
v_res_416_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter(v_motive_412_, v_x_413_, v_h__1_414_, v_h__2_415_);
lean_dec(v_x_413_);
return v_res_416_;
}
}
static lean_object* _init_l_BitVec_Bitblast_extractAndExtend___closed__0(void){
_start:
{
lean_object* v___x_417_; lean_object* v___x_418_; 
v___x_417_ = lean_unsigned_to_nat(0u);
v___x_418_ = l_BitVec_ofNat(v___x_417_, v___x_417_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend(lean_object* v_w_419_, lean_object* v_len_420_, lean_object* v_x_421_){
_start:
{
lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_obj_once(&l_BitVec_Bitblast_extractAndExtend___closed__0, &l_BitVec_Bitblast_extractAndExtend___closed__0_once, _init_l_BitVec_Bitblast_extractAndExtend___closed__0);
v___x_424_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_419_, v___x_422_, v_len_420_, v_x_421_, v___x_423_);
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend___boxed(lean_object* v_w_425_, lean_object* v_len_426_, lean_object* v_x_427_){
_start:
{
lean_object* v_res_428_; 
v_res_428_ = l_BitVec_Bitblast_extractAndExtend(v_w_425_, v_len_426_, v_x_427_);
lean_dec(v_x_427_);
lean_dec(v_len_426_);
lean_dec(v_w_425_);
return v_res_428_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg(lean_object* v_len_429_, lean_object* v_w_430_, lean_object* v_iterNum_431_, lean_object* v_oldLayer_432_, lean_object* v_newLayer_433_){
_start:
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; uint8_t v___x_438_; 
v___x_434_ = lean_unsigned_to_nat(2u);
v___x_435_ = lean_nat_mul(v_iterNum_431_, v___x_434_);
v___x_436_ = lean_nat_sub(v_len_429_, v___x_435_);
lean_dec(v___x_435_);
v___x_437_ = lean_unsigned_to_nat(0u);
v___x_438_ = lean_nat_dec_eq(v___x_436_, v___x_437_);
lean_dec(v___x_436_);
if (v___x_438_ == 0)
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v_op1_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v_op2_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v_newLayer_x27_448_; lean_object* v___x_449_; 
v___x_439_ = lean_nat_mul(v___x_434_, v_iterNum_431_);
v___x_440_ = lean_nat_mul(v___x_439_, v_w_430_);
v_op1_441_ = l_BitVec_extractLsb_x27___redArg(v___x_440_, v_w_430_, v_oldLayer_432_);
lean_dec(v___x_440_);
v___x_442_ = lean_unsigned_to_nat(1u);
v___x_443_ = lean_nat_add(v___x_439_, v___x_442_);
lean_dec(v___x_439_);
v___x_444_ = lean_nat_mul(v___x_443_, v_w_430_);
lean_dec(v___x_443_);
v_op2_445_ = l_BitVec_extractLsb_x27___redArg(v___x_444_, v_w_430_, v_oldLayer_432_);
lean_dec(v___x_444_);
v___x_446_ = lean_nat_mul(v_iterNum_431_, v_w_430_);
v___x_447_ = l_BitVec_add(v_w_430_, v_op1_441_, v_op2_445_);
lean_dec(v_op2_445_);
lean_dec(v_op1_441_);
v_newLayer_x27_448_ = l_BitVec_append___redArg(v___x_446_, v___x_447_, v_newLayer_433_);
lean_dec(v_newLayer_433_);
lean_dec(v___x_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_nat_add(v_iterNum_431_, v___x_442_);
lean_dec(v_iterNum_431_);
v_iterNum_431_ = v___x_449_;
v_newLayer_433_ = v_newLayer_x27_448_;
goto _start;
}
else
{
lean_dec(v_iterNum_431_);
return v_newLayer_433_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg___boxed(lean_object* v_len_451_, lean_object* v_w_452_, lean_object* v_iterNum_453_, lean_object* v_oldLayer_454_, lean_object* v_newLayer_455_){
_start:
{
lean_object* v_res_456_; 
v_res_456_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_451_, v_w_452_, v_iterNum_453_, v_oldLayer_454_, v_newLayer_455_);
lean_dec(v_oldLayer_454_);
lean_dec(v_w_452_);
lean_dec(v_len_451_);
return v_res_456_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer(lean_object* v_len_457_, lean_object* v_w_458_, lean_object* v_iterNum_459_, lean_object* v_oldLayer_460_, lean_object* v_newLayer_461_, lean_object* v_hold_462_){
_start:
{
lean_object* v___x_463_; 
v___x_463_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_457_, v_w_458_, v_iterNum_459_, v_oldLayer_460_, v_newLayer_461_);
return v___x_463_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___boxed(lean_object* v_len_464_, lean_object* v_w_465_, lean_object* v_iterNum_466_, lean_object* v_oldLayer_467_, lean_object* v_newLayer_468_, lean_object* v_hold_469_){
_start:
{
lean_object* v_res_470_; 
v_res_470_ = l_BitVec_Bitblast_cpopLayer(v_len_464_, v_w_465_, v_iterNum_466_, v_oldLayer_467_, v_newLayer_468_, v_hold_469_);
lean_dec(v_oldLayer_467_);
lean_dec(v_w_465_);
lean_dec(v_len_464_);
return v_res_470_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree(lean_object* v_len_471_, lean_object* v_w_472_, lean_object* v_l_473_){
_start:
{
lean_object* v___x_474_; uint8_t v___x_475_; 
v___x_474_ = lean_unsigned_to_nat(0u);
v___x_475_ = lean_nat_dec_eq(v_len_471_, v___x_474_);
if (v___x_475_ == 0)
{
lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_476_ = lean_unsigned_to_nat(1u);
v___x_477_ = lean_nat_dec_eq(v_len_471_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; lean_object* v___x_481_; 
v___x_478_ = lean_nat_add(v_len_471_, v___x_476_);
v___x_479_ = lean_nat_shiftr(v___x_478_, v___x_476_);
lean_dec(v___x_478_);
v___x_480_ = lean_obj_once(&l_BitVec_Bitblast_extractAndExtend___closed__0, &l_BitVec_Bitblast_extractAndExtend___closed__0_once, _init_l_BitVec_Bitblast_extractAndExtend___closed__0);
v___x_481_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_471_, v_w_472_, v___x_474_, v_l_473_, v___x_480_);
lean_dec(v_l_473_);
lean_dec(v_len_471_);
v_len_471_ = v___x_479_;
v_l_473_ = v___x_481_;
goto _start;
}
else
{
lean_dec(v_len_471_);
return v_l_473_;
}
}
else
{
lean_object* v___x_483_; 
lean_dec(v_l_473_);
lean_dec(v_len_471_);
v___x_483_ = l_BitVec_ofNat(v_w_472_, v___x_474_);
return v___x_483_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree___boxed(lean_object* v_len_484_, lean_object* v_w_485_, lean_object* v_l_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_BitVec_Bitblast_cpopTree(v_len_484_, v_w_485_, v_l_486_);
lean_dec(v_w_485_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec(lean_object* v_w_488_, lean_object* v_x_489_){
_start:
{
lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_490_ = lean_unsigned_to_nat(1u);
v___x_491_ = lean_nat_dec_lt(v___x_490_, v_w_488_);
if (v___x_491_ == 0)
{
lean_object* v___x_492_; uint8_t v___x_493_; 
v___x_492_ = lean_unsigned_to_nat(0u);
v___x_493_ = lean_nat_dec_lt(v___x_492_, v_w_488_);
if (v___x_493_ == 0)
{
lean_object* v___x_494_; 
v___x_494_ = l_BitVec_ofNat(v_w_488_, v___x_492_);
lean_dec(v_w_488_);
return v___x_494_;
}
else
{
lean_dec(v_w_488_);
lean_inc(v_x_489_);
return v_x_489_;
}
}
else
{
lean_object* v_extendedBits_495_; lean_object* v___x_496_; 
v_extendedBits_495_ = l_BitVec_Bitblast_extractAndExtend(v_w_488_, v_w_488_, v_x_489_);
lean_inc(v_w_488_);
v___x_496_ = l_BitVec_Bitblast_cpopTree(v_w_488_, v_w_488_, v_extendedBits_495_);
lean_dec(v_w_488_);
return v___x_496_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec___boxed(lean_object* v_w_497_, lean_object* v_x_498_){
_start:
{
lean_object* v_res_499_; 
v_res_499_ = l_BitVec_Bitblast_cpopRec(v_w_497_, v_x_498_);
lean_dec(v_x_498_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(lean_object* v_w_500_, lean_object* v_x_501_, lean_object* v_rem_502_, lean_object* v_acc_503_){
_start:
{
lean_object* v_zero_504_; uint8_t v_isZero_505_; 
v_zero_504_ = lean_unsigned_to_nat(0u);
v_isZero_505_ = lean_nat_dec_eq(v_rem_502_, v_zero_504_);
if (v_isZero_505_ == 1)
{
lean_dec(v_rem_502_);
return v_acc_503_;
}
else
{
lean_object* v_one_506_; lean_object* v_n_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; 
v_one_506_ = lean_unsigned_to_nat(1u);
v_n_507_ = lean_nat_sub(v_rem_502_, v_one_506_);
lean_dec(v_rem_502_);
v___x_508_ = lean_nat_mul(v_n_507_, v_w_500_);
v___x_509_ = l_BitVec_extractLsb_x27___redArg(v___x_508_, v_w_500_, v_x_501_);
lean_dec(v___x_508_);
v___x_510_ = l_BitVec_add(v_w_500_, v_acc_503_, v___x_509_);
lean_dec(v___x_509_);
lean_dec(v_acc_503_);
v_rem_502_ = v_n_507_;
v_acc_503_ = v___x_510_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg___boxed(lean_object* v_w_512_, lean_object* v_x_513_, lean_object* v_rem_514_, lean_object* v_acc_515_){
_start:
{
lean_object* v_res_516_; 
v_res_516_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_512_, v_x_513_, v_rem_514_, v_acc_515_);
lean_dec(v_x_513_);
lean_dec(v_w_512_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(lean_object* v_l_517_, lean_object* v_w_518_, lean_object* v_x_519_, lean_object* v_rem_520_, lean_object* v_acc_521_){
_start:
{
lean_object* v___x_522_; 
v___x_522_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_518_, v_x_519_, v_rem_520_, v_acc_521_);
return v___x_522_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___boxed(lean_object* v_l_523_, lean_object* v_w_524_, lean_object* v_x_525_, lean_object* v_rem_526_, lean_object* v_acc_527_){
_start:
{
lean_object* v_res_528_; 
v_res_528_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(v_l_523_, v_w_524_, v_x_525_, v_rem_526_, v_acc_527_);
lean_dec(v_x_525_);
lean_dec(v_w_524_);
lean_dec(v_l_523_);
return v_res_528_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(lean_object* v_l_529_, lean_object* v_w_530_, lean_object* v_x_531_){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_532_ = lean_unsigned_to_nat(0u);
v___x_533_ = l_BitVec_ofNat(v_w_530_, v___x_532_);
v___x_534_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_530_, v_x_531_, v_l_529_, v___x_533_);
return v___x_534_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec___boxed(lean_object* v_l_535_, lean_object* v_w_536_, lean_object* v_x_537_){
_start:
{
lean_object* v_res_538_; 
v_res_538_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(v_l_535_, v_w_536_, v_x_537_);
lean_dec(v_x_537_);
lean_dec(v_w_536_);
return v_res_538_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adcb(uint8_t v_x_539_, uint8_t v_y_540_, uint8_t v_c_541_){
_start:
{
lean_object* v___x_542_; 
v___x_542_ = l_BitVec_Bitblast_adcb(v_x_539_, v_y_540_, v_c_541_);
return v___x_542_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adcb___boxed(lean_object* v_x_543_, lean_object* v_y_544_, lean_object* v_c_545_){
_start:
{
uint8_t v_x_boxed_546_; uint8_t v_y_boxed_547_; uint8_t v_c_boxed_548_; lean_object* v_res_549_; 
v_x_boxed_546_ = lean_unbox(v_x_543_);
v_y_boxed_547_ = lean_unbox(v_y_544_);
v_c_boxed_548_ = lean_unbox(v_c_545_);
v_res_549_ = l_BitVec_adcb(v_x_boxed_546_, v_y_boxed_547_, v_c_boxed_548_);
return v_res_549_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adc(lean_object* v_w_550_, lean_object* v_x_551_, lean_object* v_y_552_, uint8_t v_a_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_BitVec_Bitblast_adc(v_w_550_, v_x_551_, v_y_552_, v_a_553_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adc___boxed(lean_object* v_w_555_, lean_object* v_x_556_, lean_object* v_y_557_, lean_object* v_a_558_){
_start:
{
uint8_t v_a_4__boxed_559_; lean_object* v_res_560_; 
v_a_4__boxed_559_ = lean_unbox(v_a_558_);
v_res_560_ = l_BitVec_adc(v_w_555_, v_x_556_, v_y_557_, v_a_4__boxed_559_);
lean_dec(v_w_555_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mulRec(lean_object* v_w_561_, lean_object* v_x_562_, lean_object* v_y_563_, lean_object* v_s_564_){
_start:
{
lean_object* v___x_565_; 
v___x_565_ = l_BitVec_Bitblast_mulRec(v_w_561_, v_x_562_, v_y_563_, v_s_564_);
return v___x_565_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mulRec___boxed(lean_object* v_w_566_, lean_object* v_x_567_, lean_object* v_y_568_, lean_object* v_s_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_BitVec_mulRec(v_w_566_, v_x_567_, v_y_568_, v_s_569_);
lean_dec(v_s_569_);
lean_dec(v_y_568_);
lean_dec(v_x_567_);
lean_dec(v_w_566_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec(lean_object* v_w_u2081_571_, lean_object* v_w_u2082_572_, lean_object* v_x_573_, lean_object* v_y_574_, lean_object* v_n_575_){
_start:
{
lean_object* v___x_576_; 
v___x_576_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_571_, v_w_u2082_572_, v_x_573_, v_y_574_, v_n_575_);
return v___x_576_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec___boxed(lean_object* v_w_u2081_577_, lean_object* v_w_u2082_578_, lean_object* v_x_579_, lean_object* v_y_580_, lean_object* v_n_581_){
_start:
{
lean_object* v_res_582_; 
v_res_582_ = l_BitVec_shiftLeftRec(v_w_u2081_577_, v_w_u2082_578_, v_x_579_, v_y_580_, v_n_581_);
lean_dec(v_n_581_);
lean_dec(v_y_580_);
lean_dec(v_x_579_);
lean_dec(v_w_u2082_578_);
lean_dec(v_w_u2081_577_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l_BitVec_DivModState_init(lean_object* v_w_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l_BitVec_Bitblast_DivModState_init(v_w_583_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift(lean_object* v_w_585_, lean_object* v_args_586_, lean_object* v_qr_587_){
_start:
{
lean_object* v___x_588_; 
v___x_588_ = l_BitVec_Bitblast_divSubtractShift(v_w_585_, v_args_586_, v_qr_587_);
return v___x_588_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift___boxed(lean_object* v_w_589_, lean_object* v_args_590_, lean_object* v_qr_591_){
_start:
{
lean_object* v_res_592_; 
v_res_592_ = l_BitVec_divSubtractShift(v_w_589_, v_args_590_, v_qr_591_);
lean_dec_ref(v_args_590_);
lean_dec(v_w_589_);
return v_res_592_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divRec(lean_object* v_w_593_, lean_object* v_m_594_, lean_object* v_args_595_, lean_object* v_qr_596_){
_start:
{
lean_object* v___x_597_; 
v___x_597_ = l_BitVec_Bitblast_divRec(v_w_593_, v_m_594_, v_args_595_, v_qr_596_);
return v___x_597_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divRec___boxed(lean_object* v_w_598_, lean_object* v_m_599_, lean_object* v_args_600_, lean_object* v_qr_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_BitVec_divRec(v_w_598_, v_m_599_, v_args_600_, v_qr_601_);
lean_dec_ref(v_args_600_);
lean_dec(v_w_598_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec(lean_object* v_w_u2081_603_, lean_object* v_w_u2082_604_, lean_object* v_x_605_, lean_object* v_y_606_, lean_object* v_n_607_){
_start:
{
lean_object* v___x_608_; 
v___x_608_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_603_, v_w_u2082_604_, v_x_605_, v_y_606_, v_n_607_);
return v___x_608_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec___boxed(lean_object* v_w_u2081_609_, lean_object* v_w_u2082_610_, lean_object* v_x_611_, lean_object* v_y_612_, lean_object* v_n_613_){
_start:
{
lean_object* v_res_614_; 
v_res_614_ = l_BitVec_sshiftRightRec(v_w_u2081_609_, v_w_u2082_610_, v_x_611_, v_y_612_, v_n_613_);
lean_dec(v_n_613_);
lean_dec(v_y_612_);
lean_dec(v_w_u2082_610_);
lean_dec(v_w_u2081_609_);
return v_res_614_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg(lean_object* v_w_u2082_615_, lean_object* v_x_616_, lean_object* v_y_617_, lean_object* v_n_618_){
_start:
{
lean_object* v___x_619_; 
v___x_619_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_615_, v_x_616_, v_y_617_, v_n_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg___boxed(lean_object* v_w_u2082_620_, lean_object* v_x_621_, lean_object* v_y_622_, lean_object* v_n_623_){
_start:
{
lean_object* v_res_624_; 
v_res_624_ = l_BitVec_ushiftRightRec___redArg(v_w_u2082_620_, v_x_621_, v_y_622_, v_n_623_);
lean_dec(v_n_623_);
lean_dec(v_y_622_);
lean_dec(v_x_621_);
lean_dec(v_w_u2082_620_);
return v_res_624_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec(lean_object* v_w_u2081_625_, lean_object* v_w_u2082_626_, lean_object* v_x_627_, lean_object* v_y_628_, lean_object* v_n_629_){
_start:
{
lean_object* v___x_630_; 
v___x_630_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_626_, v_x_627_, v_y_628_, v_n_629_);
return v___x_630_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___boxed(lean_object* v_w_u2081_631_, lean_object* v_w_u2082_632_, lean_object* v_x_633_, lean_object* v_y_634_, lean_object* v_n_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_BitVec_ushiftRightRec(v_w_u2081_631_, v_w_u2082_632_, v_x_633_, v_y_634_, v_n_635_);
lean_dec(v_n_635_);
lean_dec(v_y_634_);
lean_dec(v_x_633_);
lean_dec(v_w_u2082_632_);
lean_dec(v_w_u2081_631_);
return v_res_636_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uppcRec___redArg(lean_object* v_w_637_, lean_object* v_x_638_, lean_object* v_s_639_){
_start:
{
uint8_t v___x_640_; 
v___x_640_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_637_, v_x_638_, v_s_639_);
return v___x_640_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uppcRec___redArg___boxed(lean_object* v_w_641_, lean_object* v_x_642_, lean_object* v_s_643_){
_start:
{
uint8_t v_res_644_; lean_object* v_r_645_; 
v_res_644_ = l_BitVec_uppcRec___redArg(v_w_641_, v_x_642_, v_s_643_);
lean_dec(v_x_642_);
lean_dec(v_w_641_);
v_r_645_ = lean_box(v_res_644_);
return v_r_645_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uppcRec(lean_object* v_w_646_, lean_object* v_x_647_, lean_object* v_s_648_, lean_object* v_hs_649_){
_start:
{
uint8_t v___x_650_; 
v___x_650_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_646_, v_x_647_, v_s_648_);
return v___x_650_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uppcRec___boxed(lean_object* v_w_651_, lean_object* v_x_652_, lean_object* v_s_653_, lean_object* v_hs_654_){
_start:
{
uint8_t v_res_655_; lean_object* v_r_656_; 
v_res_655_ = l_BitVec_uppcRec(v_w_651_, v_x_652_, v_s_653_, v_hs_654_);
lean_dec(v_x_652_);
lean_dec(v_w_651_);
v_r_656_ = lean_box(v_res_655_);
return v_r_656_;
}
}
LEAN_EXPORT uint8_t l_BitVec_aandRec___redArg(lean_object* v_w_657_, lean_object* v_x_658_, lean_object* v_y_659_, lean_object* v_s_660_){
_start:
{
uint8_t v___x_661_; 
v___x_661_ = l_BitVec_Bitblast_aandRec___redArg(v_w_657_, v_x_658_, v_y_659_, v_s_660_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_BitVec_aandRec___redArg___boxed(lean_object* v_w_662_, lean_object* v_x_663_, lean_object* v_y_664_, lean_object* v_s_665_){
_start:
{
uint8_t v_res_666_; lean_object* v_r_667_; 
v_res_666_ = l_BitVec_aandRec___redArg(v_w_662_, v_x_663_, v_y_664_, v_s_665_);
lean_dec(v_y_664_);
lean_dec(v_x_663_);
lean_dec(v_w_662_);
v_r_667_ = lean_box(v_res_666_);
return v_r_667_;
}
}
LEAN_EXPORT uint8_t l_BitVec_aandRec(lean_object* v_w_668_, lean_object* v_x_669_, lean_object* v_y_670_, lean_object* v_s_671_, lean_object* v_hs_672_){
_start:
{
uint8_t v___x_673_; 
v___x_673_ = l_BitVec_Bitblast_aandRec___redArg(v_w_668_, v_x_669_, v_y_670_, v_s_671_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l_BitVec_aandRec___boxed(lean_object* v_w_674_, lean_object* v_x_675_, lean_object* v_y_676_, lean_object* v_s_677_, lean_object* v_hs_678_){
_start:
{
uint8_t v_res_679_; lean_object* v_r_680_; 
v_res_679_ = l_BitVec_aandRec(v_w_674_, v_x_675_, v_y_676_, v_s_677_, v_hs_678_);
lean_dec(v_y_676_);
lean_dec(v_x_675_);
lean_dec(v_w_674_);
v_r_680_ = lean_box(v_res_679_);
return v_r_680_;
}
}
LEAN_EXPORT uint8_t l_BitVec_resRec___redArg(lean_object* v_w_681_, lean_object* v_x_682_, lean_object* v_y_683_, lean_object* v_s_684_){
_start:
{
uint8_t v___x_685_; 
v___x_685_ = l_BitVec_Bitblast_resRec___redArg(v_w_681_, v_x_682_, v_y_683_, v_s_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l_BitVec_resRec___redArg___boxed(lean_object* v_w_686_, lean_object* v_x_687_, lean_object* v_y_688_, lean_object* v_s_689_){
_start:
{
uint8_t v_res_690_; lean_object* v_r_691_; 
v_res_690_ = l_BitVec_resRec___redArg(v_w_686_, v_x_687_, v_y_688_, v_s_689_);
lean_dec(v_y_688_);
lean_dec(v_x_687_);
lean_dec(v_w_686_);
v_r_691_ = lean_box(v_res_690_);
return v_r_691_;
}
}
LEAN_EXPORT uint8_t l_BitVec_resRec(lean_object* v_w_692_, lean_object* v_x_693_, lean_object* v_y_694_, lean_object* v_s_695_, lean_object* v_hs_696_, lean_object* v_hslt_697_){
_start:
{
uint8_t v___x_698_; 
v___x_698_ = l_BitVec_Bitblast_resRec___redArg(v_w_692_, v_x_693_, v_y_694_, v_s_695_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_BitVec_resRec___boxed(lean_object* v_w_699_, lean_object* v_x_700_, lean_object* v_y_701_, lean_object* v_s_702_, lean_object* v_hs_703_, lean_object* v_hslt_704_){
_start:
{
uint8_t v_res_705_; lean_object* v_r_706_; 
v_res_705_ = l_BitVec_resRec(v_w_699_, v_x_700_, v_y_701_, v_s_702_, v_hs_703_, v_hslt_704_);
lean_dec(v_y_701_);
lean_dec(v_x_700_);
lean_dec(v_w_699_);
v_r_706_ = lean_box(v_res_705_);
return v_r_706_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg(lean_object* v_idx_707_, lean_object* v_len_708_, lean_object* v_x_709_){
_start:
{
lean_object* v___x_710_; 
v___x_710_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_707_, v_len_708_, v_x_709_);
return v___x_710_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg___boxed(lean_object* v_idx_711_, lean_object* v_len_712_, lean_object* v_x_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_BitVec_extractAndExtendBit___redArg(v_idx_711_, v_len_712_, v_x_713_);
lean_dec(v_x_713_);
lean_dec(v_len_712_);
lean_dec(v_idx_711_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit(lean_object* v_w_715_, lean_object* v_idx_716_, lean_object* v_len_717_, lean_object* v_x_718_){
_start:
{
lean_object* v___x_719_; 
v___x_719_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_716_, v_len_717_, v_x_718_);
return v___x_719_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___boxed(lean_object* v_w_720_, lean_object* v_idx_721_, lean_object* v_len_722_, lean_object* v_x_723_){
_start:
{
lean_object* v_res_724_; 
v_res_724_ = l_BitVec_extractAndExtendBit(v_w_720_, v_idx_721_, v_len_722_, v_x_723_);
lean_dec(v_x_723_);
lean_dec(v_len_722_);
lean_dec(v_idx_721_);
lean_dec(v_w_720_);
return v_res_724_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg(lean_object* v_w_725_, lean_object* v_k_726_, lean_object* v_len_727_, lean_object* v_x_728_, lean_object* v_acc_729_){
_start:
{
lean_object* v___x_730_; 
v___x_730_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_725_, v_k_726_, v_len_727_, v_x_728_, v_acc_729_);
return v___x_730_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg___boxed(lean_object* v_w_731_, lean_object* v_k_732_, lean_object* v_len_733_, lean_object* v_x_734_, lean_object* v_acc_735_){
_start:
{
lean_object* v_res_736_; 
v_res_736_ = l_BitVec_extractAndExtendAux___redArg(v_w_731_, v_k_732_, v_len_733_, v_x_734_, v_acc_735_);
lean_dec(v_x_734_);
lean_dec(v_len_733_);
lean_dec(v_w_731_);
return v_res_736_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux(lean_object* v_w_737_, lean_object* v_k_738_, lean_object* v_len_739_, lean_object* v_x_740_, lean_object* v_acc_741_, lean_object* v_hle_742_){
_start:
{
lean_object* v___x_743_; 
v___x_743_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_737_, v_k_738_, v_len_739_, v_x_740_, v_acc_741_);
return v___x_743_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___boxed(lean_object* v_w_744_, lean_object* v_k_745_, lean_object* v_len_746_, lean_object* v_x_747_, lean_object* v_acc_748_, lean_object* v_hle_749_){
_start:
{
lean_object* v_res_750_; 
v_res_750_ = l_BitVec_extractAndExtendAux(v_w_744_, v_k_745_, v_len_746_, v_x_747_, v_acc_748_, v_hle_749_);
lean_dec(v_x_747_);
lean_dec(v_len_746_);
lean_dec(v_w_744_);
return v_res_750_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend(lean_object* v_w_751_, lean_object* v_len_752_, lean_object* v_x_753_){
_start:
{
lean_object* v___x_754_; 
v___x_754_ = l_BitVec_Bitblast_extractAndExtend(v_w_751_, v_len_752_, v_x_753_);
return v___x_754_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend___boxed(lean_object* v_w_755_, lean_object* v_len_756_, lean_object* v_x_757_){
_start:
{
lean_object* v_res_758_; 
v_res_758_ = l_BitVec_extractAndExtend(v_w_755_, v_len_756_, v_x_757_);
lean_dec(v_x_757_);
lean_dec(v_len_756_);
lean_dec(v_w_755_);
return v_res_758_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg(lean_object* v_len_759_, lean_object* v_w_760_, lean_object* v_iterNum_761_, lean_object* v_oldLayer_762_, lean_object* v_newLayer_763_){
_start:
{
lean_object* v___x_764_; 
v___x_764_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_759_, v_w_760_, v_iterNum_761_, v_oldLayer_762_, v_newLayer_763_);
return v___x_764_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg___boxed(lean_object* v_len_765_, lean_object* v_w_766_, lean_object* v_iterNum_767_, lean_object* v_oldLayer_768_, lean_object* v_newLayer_769_){
_start:
{
lean_object* v_res_770_; 
v_res_770_ = l_BitVec_cpopLayer___redArg(v_len_765_, v_w_766_, v_iterNum_767_, v_oldLayer_768_, v_newLayer_769_);
lean_dec(v_oldLayer_768_);
lean_dec(v_w_766_);
lean_dec(v_len_765_);
return v_res_770_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer(lean_object* v_len_771_, lean_object* v_w_772_, lean_object* v_iterNum_773_, lean_object* v_oldLayer_774_, lean_object* v_newLayer_775_, lean_object* v_hold_776_){
_start:
{
lean_object* v___x_777_; 
v___x_777_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_771_, v_w_772_, v_iterNum_773_, v_oldLayer_774_, v_newLayer_775_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___boxed(lean_object* v_len_778_, lean_object* v_w_779_, lean_object* v_iterNum_780_, lean_object* v_oldLayer_781_, lean_object* v_newLayer_782_, lean_object* v_hold_783_){
_start:
{
lean_object* v_res_784_; 
v_res_784_ = l_BitVec_cpopLayer(v_len_778_, v_w_779_, v_iterNum_780_, v_oldLayer_781_, v_newLayer_782_, v_hold_783_);
lean_dec(v_oldLayer_781_);
lean_dec(v_w_779_);
lean_dec(v_len_778_);
return v_res_784_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopTree(lean_object* v_len_785_, lean_object* v_w_786_, lean_object* v_l_787_){
_start:
{
lean_object* v___x_788_; 
v___x_788_ = l_BitVec_Bitblast_cpopTree(v_len_785_, v_w_786_, v_l_787_);
return v___x_788_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopTree___boxed(lean_object* v_len_789_, lean_object* v_w_790_, lean_object* v_l_791_){
_start:
{
lean_object* v_res_792_; 
v_res_792_ = l_BitVec_cpopTree(v_len_789_, v_w_790_, v_l_791_);
lean_dec(v_w_790_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopRec(lean_object* v_w_793_, lean_object* v_x_794_){
_start:
{
lean_object* v___x_795_; 
v___x_795_ = l_BitVec_Bitblast_cpopRec(v_w_793_, v_x_794_);
return v___x_795_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopRec___boxed(lean_object* v_w_796_, lean_object* v_x_797_){
_start:
{
lean_object* v_res_798_; 
v_res_798_ = l_BitVec_cpopRec(v_w_796_, v_x_797_);
lean_dec(v_x_797_);
return v_res_798_;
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
