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
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_DivModState_init(lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___redArg(lean_object* v_s_122_, lean_object* v_h__1_123_, lean_object* v_h__2_124_){
_start:
{
lean_object* v_zero_125_; uint8_t v_isZero_126_; 
v_zero_125_ = lean_unsigned_to_nat(0u);
v_isZero_126_ = lean_nat_dec_eq(v_s_122_, v_zero_125_);
if (v_isZero_126_ == 1)
{
lean_object* v___x_127_; lean_object* v___x_128_; 
lean_dec(v_h__2_124_);
v___x_127_ = lean_box(0);
v___x_128_ = lean_apply_1(v_h__1_123_, v___x_127_);
return v___x_128_;
}
else
{
lean_object* v_one_129_; lean_object* v_n_130_; lean_object* v___x_131_; 
lean_dec(v_h__1_123_);
v_one_129_ = lean_unsigned_to_nat(1u);
v_n_130_ = lean_nat_sub(v_s_122_, v_one_129_);
v___x_131_ = lean_apply_1(v_h__2_124_, v_n_130_);
return v___x_131_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___redArg___boxed(lean_object* v_s_132_, lean_object* v_h__1_133_, lean_object* v_h__2_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___redArg(v_s_132_, v_h__1_133_, v_h__2_134_);
lean_dec(v_s_132_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter(lean_object* v_motive_136_, lean_object* v_s_137_, lean_object* v_h__1_138_, lean_object* v_h__2_139_){
_start:
{
lean_object* v_zero_140_; uint8_t v_isZero_141_; 
v_zero_140_ = lean_unsigned_to_nat(0u);
v_isZero_141_ = lean_nat_dec_eq(v_s_137_, v_zero_140_);
if (v_isZero_141_ == 1)
{
lean_object* v___x_142_; lean_object* v___x_143_; 
lean_dec(v_h__2_139_);
v___x_142_ = lean_box(0);
v___x_143_ = lean_apply_1(v_h__1_138_, v___x_142_);
return v___x_143_;
}
else
{
lean_object* v_one_144_; lean_object* v_n_145_; lean_object* v___x_146_; 
lean_dec(v_h__1_138_);
v_one_144_ = lean_unsigned_to_nat(1u);
v_n_145_ = lean_nat_sub(v_s_137_, v_one_144_);
v___x_146_ = lean_apply_1(v_h__2_139_, v_n_145_);
return v___x_146_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter___boxed(lean_object* v_motive_147_, lean_object* v_s_148_, lean_object* v_h__1_149_, lean_object* v_h__2_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_mulRec_match__1_splitter(v_motive_147_, v_s_148_, v_h__1_149_, v_h__2_150_);
lean_dec(v_s_148_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec(lean_object* v_w_u2081_152_, lean_object* v_w_u2082_153_, lean_object* v_x_154_, lean_object* v_y_155_, lean_object* v_n_156_){
_start:
{
lean_object* v___x_157_; lean_object* v_shiftAmt_158_; lean_object* v_zero_159_; uint8_t v_isZero_160_; 
v___x_157_ = l_BitVec_twoPow(v_w_u2082_153_, v_n_156_);
v_shiftAmt_158_ = lean_nat_land(v_y_155_, v___x_157_);
lean_dec(v___x_157_);
v_zero_159_ = lean_unsigned_to_nat(0u);
v_isZero_160_ = lean_nat_dec_eq(v_n_156_, v_zero_159_);
if (v_isZero_160_ == 1)
{
lean_object* v___x_161_; 
v___x_161_ = l_BitVec_shiftLeft(v_w_u2081_152_, v_x_154_, v_shiftAmt_158_);
lean_dec(v_shiftAmt_158_);
return v___x_161_;
}
else
{
lean_object* v_one_162_; lean_object* v_n_163_; lean_object* v___x_164_; lean_object* v___x_165_; 
v_one_162_ = lean_unsigned_to_nat(1u);
v_n_163_ = lean_nat_sub(v_n_156_, v_one_162_);
v___x_164_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_152_, v_w_u2082_153_, v_x_154_, v_y_155_, v_n_163_);
lean_dec(v_n_163_);
v___x_165_ = l_BitVec_shiftLeft(v_w_u2081_152_, v___x_164_, v_shiftAmt_158_);
lean_dec(v_shiftAmt_158_);
lean_dec(v___x_164_);
return v___x_165_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_shiftLeftRec___boxed(lean_object* v_w_u2081_166_, lean_object* v_w_u2082_167_, lean_object* v_x_168_, lean_object* v_y_169_, lean_object* v_n_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_166_, v_w_u2082_167_, v_x_168_, v_y_169_, v_n_170_);
lean_dec(v_n_170_);
lean_dec(v_y_169_);
lean_dec(v_x_168_);
lean_dec(v_w_u2082_167_);
lean_dec(v_w_u2081_166_);
return v_res_171_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_DivModState_init(lean_object* v_w_172_){
_start:
{
lean_object* v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; 
v___x_173_ = lean_unsigned_to_nat(0u);
v___x_174_ = l_BitVec_ofNat(v_w_172_, v___x_173_);
lean_inc(v___x_174_);
v___x_175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_175_, 0, v_w_172_);
lean_ctor_set(v___x_175_, 1, v___x_173_);
lean_ctor_set(v___x_175_, 2, v___x_174_);
lean_ctor_set(v___x_175_, 3, v___x_174_);
return v___x_175_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift(lean_object* v_w_176_, lean_object* v_args_177_, lean_object* v_qr_178_){
_start:
{
lean_object* v_n_179_; lean_object* v_d_180_; lean_object* v_wn_181_; lean_object* v_wr_182_; lean_object* v_q_183_; lean_object* v_r_184_; lean_object* v___x_186_; uint8_t v_isShared_187_; uint8_t v_isSharedCheck_206_; 
v_n_179_ = lean_ctor_get(v_args_177_, 0);
v_d_180_ = lean_ctor_get(v_args_177_, 1);
v_wn_181_ = lean_ctor_get(v_qr_178_, 0);
v_wr_182_ = lean_ctor_get(v_qr_178_, 1);
v_q_183_ = lean_ctor_get(v_qr_178_, 2);
v_r_184_ = lean_ctor_get(v_qr_178_, 3);
v_isSharedCheck_206_ = !lean_is_exclusive(v_qr_178_);
if (v_isSharedCheck_206_ == 0)
{
v___x_186_ = v_qr_178_;
v_isShared_187_ = v_isSharedCheck_206_;
goto v_resetjp_185_;
}
else
{
lean_inc(v_r_184_);
lean_inc(v_q_183_);
lean_inc(v_wr_182_);
lean_inc(v_wn_181_);
lean_dec(v_qr_178_);
v___x_186_ = lean_box(0);
v_isShared_187_ = v_isSharedCheck_206_;
goto v_resetjp_185_;
}
v_resetjp_185_:
{
lean_object* v___x_188_; lean_object* v_wn_189_; lean_object* v_wr_190_; uint8_t v___x_191_; lean_object* v_r_x27_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_188_ = lean_unsigned_to_nat(1u);
v_wn_189_ = lean_nat_sub(v_wn_181_, v___x_188_);
lean_dec(v_wn_181_);
v_wr_190_ = lean_nat_add(v_wr_182_, v___x_188_);
lean_dec(v_wr_182_);
v___x_191_ = l_Nat_testBit(v_n_179_, v_wn_189_);
v_r_x27_192_ = l_BitVec_shiftConcat(v_w_176_, v_r_184_, v___x_191_);
lean_dec(v_r_184_);
v___x_193_ = lean_nat_add(v_r_x27_192_, v___x_188_);
v___x_194_ = lean_nat_dec_le(v___x_193_, v_d_180_);
lean_dec(v___x_193_);
if (v___x_194_ == 0)
{
uint8_t v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_195_ = 1;
v___x_196_ = l_BitVec_shiftConcat(v_w_176_, v_q_183_, v___x_195_);
lean_dec(v_q_183_);
v___x_197_ = l_BitVec_sub(v_w_176_, v_r_x27_192_, v_d_180_);
lean_dec(v_r_x27_192_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 3, v___x_197_);
lean_ctor_set(v___x_186_, 2, v___x_196_);
lean_ctor_set(v___x_186_, 1, v_wr_190_);
lean_ctor_set(v___x_186_, 0, v_wn_189_);
v___x_199_ = v___x_186_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_200_; 
v_reuseFailAlloc_200_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_200_, 0, v_wn_189_);
lean_ctor_set(v_reuseFailAlloc_200_, 1, v_wr_190_);
lean_ctor_set(v_reuseFailAlloc_200_, 2, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_200_, 3, v___x_197_);
v___x_199_ = v_reuseFailAlloc_200_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
return v___x_199_;
}
}
else
{
uint8_t v___x_201_; lean_object* v___x_202_; lean_object* v___x_204_; 
v___x_201_ = 0;
v___x_202_ = l_BitVec_shiftConcat(v_w_176_, v_q_183_, v___x_201_);
lean_dec(v_q_183_);
if (v_isShared_187_ == 0)
{
lean_ctor_set(v___x_186_, 3, v_r_x27_192_);
lean_ctor_set(v___x_186_, 2, v___x_202_);
lean_ctor_set(v___x_186_, 1, v_wr_190_);
lean_ctor_set(v___x_186_, 0, v_wn_189_);
v___x_204_ = v___x_186_;
goto v_reusejp_203_;
}
else
{
lean_object* v_reuseFailAlloc_205_; 
v_reuseFailAlloc_205_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_205_, 0, v_wn_189_);
lean_ctor_set(v_reuseFailAlloc_205_, 1, v_wr_190_);
lean_ctor_set(v_reuseFailAlloc_205_, 2, v___x_202_);
lean_ctor_set(v_reuseFailAlloc_205_, 3, v_r_x27_192_);
v___x_204_ = v_reuseFailAlloc_205_;
goto v_reusejp_203_;
}
v_reusejp_203_:
{
return v___x_204_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divSubtractShift___boxed(lean_object* v_w_207_, lean_object* v_args_208_, lean_object* v_qr_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_BitVec_Bitblast_divSubtractShift(v_w_207_, v_args_208_, v_qr_209_);
lean_dec_ref(v_args_208_);
lean_dec(v_w_207_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter___redArg(lean_object* v_args_211_, lean_object* v_h__1_212_){
_start:
{
lean_object* v_n_213_; lean_object* v_d_214_; lean_object* v___x_215_; 
v_n_213_ = lean_ctor_get(v_args_211_, 0);
lean_inc(v_n_213_);
v_d_214_ = lean_ctor_get(v_args_211_, 1);
lean_inc(v_d_214_);
lean_dec_ref(v_args_211_);
v___x_215_ = lean_apply_2(v_h__1_212_, v_n_213_, v_d_214_);
return v___x_215_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter(lean_object* v_w_216_, lean_object* v_motive_217_, lean_object* v_args_218_, lean_object* v_h__1_219_){
_start:
{
lean_object* v_n_220_; lean_object* v_d_221_; lean_object* v___x_222_; 
v_n_220_ = lean_ctor_get(v_args_218_, 0);
lean_inc(v_n_220_);
v_d_221_ = lean_ctor_get(v_args_218_, 1);
lean_inc(v_d_221_);
lean_dec_ref(v_args_218_);
v___x_222_ = lean_apply_2(v_h__1_219_, v_n_220_, v_d_221_);
return v___x_222_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter___boxed(lean_object* v_w_223_, lean_object* v_motive_224_, lean_object* v_args_225_, lean_object* v_h__1_226_){
_start:
{
lean_object* v_res_227_; 
v_res_227_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_divSubtractShift_match__1_splitter(v_w_223_, v_motive_224_, v_args_225_, v_h__1_226_);
lean_dec(v_w_223_);
return v_res_227_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec(lean_object* v_w_228_, lean_object* v_m_229_, lean_object* v_args_230_, lean_object* v_qr_231_){
_start:
{
lean_object* v_zero_232_; uint8_t v_isZero_233_; 
v_zero_232_ = lean_unsigned_to_nat(0u);
v_isZero_233_ = lean_nat_dec_eq(v_m_229_, v_zero_232_);
if (v_isZero_233_ == 1)
{
lean_dec(v_m_229_);
return v_qr_231_;
}
else
{
lean_object* v_one_234_; lean_object* v_n_235_; lean_object* v___x_236_; 
v_one_234_ = lean_unsigned_to_nat(1u);
v_n_235_ = lean_nat_sub(v_m_229_, v_one_234_);
lean_dec(v_m_229_);
v___x_236_ = l_BitVec_Bitblast_divSubtractShift(v_w_228_, v_args_230_, v_qr_231_);
v_m_229_ = v_n_235_;
v_qr_231_ = v___x_236_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_divRec___boxed(lean_object* v_w_238_, lean_object* v_m_239_, lean_object* v_args_240_, lean_object* v_qr_241_){
_start:
{
lean_object* v_res_242_; 
v_res_242_ = l_BitVec_Bitblast_divRec(v_w_238_, v_m_239_, v_args_240_, v_qr_241_);
lean_dec_ref(v_args_240_);
lean_dec(v_w_238_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec(lean_object* v_w_u2081_243_, lean_object* v_w_u2082_244_, lean_object* v_x_245_, lean_object* v_y_246_, lean_object* v_n_247_){
_start:
{
lean_object* v___x_248_; lean_object* v_shiftAmt_249_; lean_object* v_zero_250_; uint8_t v_isZero_251_; 
v___x_248_ = l_BitVec_twoPow(v_w_u2082_244_, v_n_247_);
v_shiftAmt_249_ = lean_nat_land(v_y_246_, v___x_248_);
lean_dec(v___x_248_);
v_zero_250_ = lean_unsigned_to_nat(0u);
v_isZero_251_ = lean_nat_dec_eq(v_n_247_, v_zero_250_);
if (v_isZero_251_ == 1)
{
lean_object* v___x_252_; 
v___x_252_ = l_BitVec_sshiftRight(v_w_u2081_243_, v_x_245_, v_shiftAmt_249_);
lean_dec(v_shiftAmt_249_);
return v___x_252_;
}
else
{
lean_object* v_one_253_; lean_object* v_n_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v_one_253_ = lean_unsigned_to_nat(1u);
v_n_254_ = lean_nat_sub(v_n_247_, v_one_253_);
v___x_255_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_243_, v_w_u2082_244_, v_x_245_, v_y_246_, v_n_254_);
lean_dec(v_n_254_);
v___x_256_ = l_BitVec_sshiftRight(v_w_u2081_243_, v___x_255_, v_shiftAmt_249_);
lean_dec(v_shiftAmt_249_);
return v___x_256_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_sshiftRightRec___boxed(lean_object* v_w_u2081_257_, lean_object* v_w_u2082_258_, lean_object* v_x_259_, lean_object* v_y_260_, lean_object* v_n_261_){
_start:
{
lean_object* v_res_262_; 
v_res_262_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_257_, v_w_u2082_258_, v_x_259_, v_y_260_, v_n_261_);
lean_dec(v_n_261_);
lean_dec(v_y_260_);
lean_dec(v_w_u2082_258_);
lean_dec(v_w_u2081_257_);
return v_res_262_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg(lean_object* v_w_u2082_263_, lean_object* v_x_264_, lean_object* v_y_265_, lean_object* v_n_266_){
_start:
{
lean_object* v___x_267_; lean_object* v_shiftAmt_268_; lean_object* v_zero_269_; uint8_t v_isZero_270_; 
v___x_267_ = l_BitVec_twoPow(v_w_u2082_263_, v_n_266_);
v_shiftAmt_268_ = lean_nat_land(v_y_265_, v___x_267_);
lean_dec(v___x_267_);
v_zero_269_ = lean_unsigned_to_nat(0u);
v_isZero_270_ = lean_nat_dec_eq(v_n_266_, v_zero_269_);
if (v_isZero_270_ == 1)
{
lean_object* v___x_271_; 
v___x_271_ = lean_nat_shiftr(v_x_264_, v_shiftAmt_268_);
lean_dec(v_shiftAmt_268_);
return v___x_271_;
}
else
{
lean_object* v_one_272_; lean_object* v_n_273_; lean_object* v___x_274_; lean_object* v___x_275_; 
v_one_272_ = lean_unsigned_to_nat(1u);
v_n_273_ = lean_nat_sub(v_n_266_, v_one_272_);
v___x_274_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_263_, v_x_264_, v_y_265_, v_n_273_);
lean_dec(v_n_273_);
v___x_275_ = lean_nat_shiftr(v___x_274_, v_shiftAmt_268_);
lean_dec(v_shiftAmt_268_);
lean_dec(v___x_274_);
return v___x_275_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___redArg___boxed(lean_object* v_w_u2082_276_, lean_object* v_x_277_, lean_object* v_y_278_, lean_object* v_n_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_276_, v_x_277_, v_y_278_, v_n_279_);
lean_dec(v_n_279_);
lean_dec(v_y_278_);
lean_dec(v_x_277_);
lean_dec(v_w_u2082_276_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec(lean_object* v_w_u2081_281_, lean_object* v_w_u2082_282_, lean_object* v_x_283_, lean_object* v_y_284_, lean_object* v_n_285_){
_start:
{
lean_object* v___x_286_; 
v___x_286_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_282_, v_x_283_, v_y_284_, v_n_285_);
return v___x_286_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_ushiftRightRec___boxed(lean_object* v_w_u2081_287_, lean_object* v_w_u2082_288_, lean_object* v_x_289_, lean_object* v_y_290_, lean_object* v_n_291_){
_start:
{
lean_object* v_res_292_; 
v_res_292_ = l_BitVec_Bitblast_ushiftRightRec(v_w_u2081_287_, v_w_u2082_288_, v_x_289_, v_y_290_, v_n_291_);
lean_dec(v_n_291_);
lean_dec(v_y_290_);
lean_dec(v_x_289_);
lean_dec(v_w_u2082_288_);
lean_dec(v_w_u2081_287_);
return v_res_292_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec___redArg(lean_object* v_w_293_, lean_object* v_x_294_, lean_object* v_s_295_){
_start:
{
lean_object* v_zero_296_; uint8_t v_isZero_297_; 
v_zero_296_ = lean_unsigned_to_nat(0u);
v_isZero_297_ = lean_nat_dec_eq(v_s_295_, v_zero_296_);
if (v_isZero_297_ == 1)
{
uint8_t v___x_298_; 
lean_dec(v_s_295_);
v___x_298_ = lean_nat_dec_lt(v_zero_296_, v_w_293_);
if (v___x_298_ == 0)
{
return v___x_298_;
}
else
{
lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; 
v___x_299_ = lean_unsigned_to_nat(1u);
v___x_300_ = lean_nat_sub(v_w_293_, v___x_299_);
v___x_301_ = l_Nat_testBit(v_x_294_, v___x_300_);
lean_dec(v___x_300_);
return v___x_301_;
}
}
else
{
lean_object* v_one_302_; lean_object* v_n_303_; lean_object* v___x_304_; lean_object* v___x_305_; uint8_t v___x_306_; 
v_one_302_ = lean_unsigned_to_nat(1u);
v_n_303_ = lean_nat_sub(v_s_295_, v_one_302_);
lean_dec(v_s_295_);
v___x_304_ = lean_nat_sub(v_w_293_, v_one_302_);
v___x_305_ = lean_nat_sub(v___x_304_, v_n_303_);
lean_dec(v___x_304_);
v___x_306_ = l_Nat_testBit(v_x_294_, v___x_305_);
lean_dec(v___x_305_);
if (v___x_306_ == 0)
{
v_s_295_ = v_n_303_;
goto _start;
}
else
{
lean_dec(v_n_303_);
return v___x_306_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___redArg___boxed(lean_object* v_w_308_, lean_object* v_x_309_, lean_object* v_s_310_){
_start:
{
uint8_t v_res_311_; lean_object* v_r_312_; 
v_res_311_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_308_, v_x_309_, v_s_310_);
lean_dec(v_x_309_);
lean_dec(v_w_308_);
v_r_312_ = lean_box(v_res_311_);
return v_r_312_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_uppcRec(lean_object* v_w_313_, lean_object* v_x_314_, lean_object* v_s_315_, lean_object* v_hs_316_){
_start:
{
uint8_t v___x_317_; 
v___x_317_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_313_, v_x_314_, v_s_315_);
return v___x_317_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_uppcRec___boxed(lean_object* v_w_318_, lean_object* v_x_319_, lean_object* v_s_320_, lean_object* v_hs_321_){
_start:
{
uint8_t v_res_322_; lean_object* v_r_323_; 
v_res_322_ = l_BitVec_Bitblast_uppcRec(v_w_318_, v_x_319_, v_s_320_, v_hs_321_);
lean_dec(v_x_319_);
lean_dec(v_w_318_);
v_r_323_ = lean_box(v_res_322_);
return v_r_323_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___redArg(lean_object* v_s_324_, lean_object* v_h__1_325_, lean_object* v_h__2_326_){
_start:
{
lean_object* v_zero_327_; uint8_t v_isZero_328_; 
v_zero_327_ = lean_unsigned_to_nat(0u);
v_isZero_328_ = lean_nat_dec_eq(v_s_324_, v_zero_327_);
if (v_isZero_328_ == 1)
{
lean_object* v___x_329_; 
lean_dec(v_h__2_326_);
v___x_329_ = lean_apply_1(v_h__1_325_, lean_box(0));
return v___x_329_;
}
else
{
lean_object* v_one_330_; lean_object* v_n_331_; lean_object* v___x_332_; 
lean_dec(v_h__1_325_);
v_one_330_ = lean_unsigned_to_nat(1u);
v_n_331_ = lean_nat_sub(v_s_324_, v_one_330_);
v___x_332_ = lean_apply_2(v_h__2_326_, v_n_331_, lean_box(0));
return v___x_332_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___redArg___boxed(lean_object* v_s_333_, lean_object* v_h__1_334_, lean_object* v_h__2_335_){
_start:
{
lean_object* v_res_336_; 
v_res_336_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___redArg(v_s_333_, v_h__1_334_, v_h__2_335_);
lean_dec(v_s_333_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter(lean_object* v_w_337_, lean_object* v_motive_338_, lean_object* v_s_339_, lean_object* v_hs_340_, lean_object* v_h__1_341_, lean_object* v_h__2_342_){
_start:
{
lean_object* v_zero_343_; uint8_t v_isZero_344_; 
v_zero_343_ = lean_unsigned_to_nat(0u);
v_isZero_344_ = lean_nat_dec_eq(v_s_339_, v_zero_343_);
if (v_isZero_344_ == 1)
{
lean_object* v___x_345_; 
lean_dec(v_h__2_342_);
v___x_345_ = lean_apply_1(v_h__1_341_, lean_box(0));
return v___x_345_;
}
else
{
lean_object* v_one_346_; lean_object* v_n_347_; lean_object* v___x_348_; 
lean_dec(v_h__1_341_);
v_one_346_ = lean_unsigned_to_nat(1u);
v_n_347_ = lean_nat_sub(v_s_339_, v_one_346_);
v___x_348_ = lean_apply_2(v_h__2_342_, v_n_347_, lean_box(0));
return v___x_348_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter___boxed(lean_object* v_w_349_, lean_object* v_motive_350_, lean_object* v_s_351_, lean_object* v_hs_352_, lean_object* v_h__1_353_, lean_object* v_h__2_354_){
_start:
{
lean_object* v_res_355_; 
v_res_355_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_uppcRec_match__1_splitter(v_w_349_, v_motive_350_, v_s_351_, v_hs_352_, v_h__1_353_, v_h__2_354_);
lean_dec(v_s_351_);
lean_dec(v_w_349_);
return v_res_355_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec___redArg(lean_object* v_w_356_, lean_object* v_x_357_, lean_object* v_y_358_, lean_object* v_s_359_){
_start:
{
uint8_t v___x_360_; 
v___x_360_ = l_Nat_testBit(v_y_358_, v_s_359_);
if (v___x_360_ == 0)
{
lean_dec(v_s_359_);
return v___x_360_;
}
else
{
uint8_t v___x_361_; 
v___x_361_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_356_, v_x_357_, v_s_359_);
return v___x_361_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___redArg___boxed(lean_object* v_w_362_, lean_object* v_x_363_, lean_object* v_y_364_, lean_object* v_s_365_){
_start:
{
uint8_t v_res_366_; lean_object* v_r_367_; 
v_res_366_ = l_BitVec_Bitblast_aandRec___redArg(v_w_362_, v_x_363_, v_y_364_, v_s_365_);
lean_dec(v_y_364_);
lean_dec(v_x_363_);
lean_dec(v_w_362_);
v_r_367_ = lean_box(v_res_366_);
return v_r_367_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_aandRec(lean_object* v_w_368_, lean_object* v_x_369_, lean_object* v_y_370_, lean_object* v_s_371_, lean_object* v_hs_372_){
_start:
{
uint8_t v___x_373_; 
v___x_373_ = l_BitVec_Bitblast_aandRec___redArg(v_w_368_, v_x_369_, v_y_370_, v_s_371_);
return v___x_373_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_aandRec___boxed(lean_object* v_w_374_, lean_object* v_x_375_, lean_object* v_y_376_, lean_object* v_s_377_, lean_object* v_hs_378_){
_start:
{
uint8_t v_res_379_; lean_object* v_r_380_; 
v_res_379_ = l_BitVec_Bitblast_aandRec(v_w_374_, v_x_375_, v_y_376_, v_s_377_, v_hs_378_);
lean_dec(v_y_376_);
lean_dec(v_x_375_);
lean_dec(v_w_374_);
v_r_380_ = lean_box(v_res_379_);
return v_r_380_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec___redArg(lean_object* v_w_381_, lean_object* v_x_382_, lean_object* v_y_383_, lean_object* v_s_384_){
_start:
{
lean_object* v_zero_385_; uint8_t v_isZero_386_; lean_object* v_one_387_; lean_object* v_n_388_; uint8_t v_isZero_389_; 
v_zero_385_ = lean_unsigned_to_nat(0u);
v_isZero_386_ = lean_nat_dec_eq(v_s_384_, v_zero_385_);
v_one_387_ = lean_unsigned_to_nat(1u);
v_n_388_ = lean_nat_sub(v_s_384_, v_one_387_);
v_isZero_389_ = lean_nat_dec_eq(v_n_388_, v_zero_385_);
if (v_isZero_389_ == 1)
{
uint8_t v___x_390_; 
lean_dec(v_n_388_);
lean_dec(v_s_384_);
v___x_390_ = l_BitVec_Bitblast_aandRec___redArg(v_w_381_, v_x_382_, v_y_383_, v_one_387_);
return v___x_390_;
}
else
{
uint8_t v___x_391_; 
v___x_391_ = l_BitVec_Bitblast_resRec___redArg(v_w_381_, v_x_382_, v_y_383_, v_n_388_);
if (v___x_391_ == 0)
{
uint8_t v___x_392_; 
v___x_392_ = l_BitVec_Bitblast_aandRec___redArg(v_w_381_, v_x_382_, v_y_383_, v_s_384_);
return v___x_392_;
}
else
{
lean_dec(v_s_384_);
return v___x_391_;
}
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___redArg___boxed(lean_object* v_w_393_, lean_object* v_x_394_, lean_object* v_y_395_, lean_object* v_s_396_){
_start:
{
uint8_t v_res_397_; lean_object* v_r_398_; 
v_res_397_ = l_BitVec_Bitblast_resRec___redArg(v_w_393_, v_x_394_, v_y_395_, v_s_396_);
lean_dec(v_y_395_);
lean_dec(v_x_394_);
lean_dec(v_w_393_);
v_r_398_ = lean_box(v_res_397_);
return v_r_398_;
}
}
LEAN_EXPORT uint8_t l_BitVec_Bitblast_resRec(lean_object* v_w_399_, lean_object* v_x_400_, lean_object* v_y_401_, lean_object* v_s_402_, lean_object* v_hs_403_, lean_object* v_hslt_404_){
_start:
{
uint8_t v___x_405_; 
v___x_405_ = l_BitVec_Bitblast_resRec___redArg(v_w_399_, v_x_400_, v_y_401_, v_s_402_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_resRec___boxed(lean_object* v_w_406_, lean_object* v_x_407_, lean_object* v_y_408_, lean_object* v_s_409_, lean_object* v_hs_410_, lean_object* v_hslt_411_){
_start:
{
uint8_t v_res_412_; lean_object* v_r_413_; 
v_res_412_ = l_BitVec_Bitblast_resRec(v_w_406_, v_x_407_, v_y_408_, v_s_409_, v_hs_410_, v_hslt_411_);
lean_dec(v_y_408_);
lean_dec(v_x_407_);
lean_dec(v_w_406_);
v_r_413_ = lean_box(v_res_412_);
return v_r_413_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___redArg(lean_object* v_s_414_, lean_object* v_h__1_415_, lean_object* v_h__2_416_){
_start:
{
lean_object* v_zero_417_; uint8_t v_isZero_418_; 
v_zero_417_ = lean_unsigned_to_nat(0u);
v_isZero_418_ = lean_nat_dec_eq(v_s_414_, v_zero_417_);
if (v_isZero_418_ == 1)
{
lean_object* v___x_419_; 
lean_dec(v_h__2_416_);
v___x_419_ = lean_apply_3(v_h__1_415_, lean_box(0), lean_box(0), lean_box(0));
return v___x_419_;
}
else
{
lean_object* v_one_420_; lean_object* v_n_421_; lean_object* v___x_422_; 
lean_dec(v_h__1_415_);
v_one_420_ = lean_unsigned_to_nat(1u);
v_n_421_ = lean_nat_sub(v_s_414_, v_one_420_);
v___x_422_ = lean_apply_4(v_h__2_416_, v_n_421_, lean_box(0), lean_box(0), lean_box(0));
return v___x_422_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___redArg___boxed(lean_object* v_s_423_, lean_object* v_h__1_424_, lean_object* v_h__2_425_){
_start:
{
lean_object* v_res_426_; 
v_res_426_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___redArg(v_s_423_, v_h__1_424_, v_h__2_425_);
lean_dec(v_s_423_);
return v_res_426_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter(lean_object* v_w_427_, lean_object* v_motive_428_, lean_object* v_s_429_, lean_object* v_hs_430_, lean_object* v_hslt_431_, lean_object* v_h__1_432_, lean_object* v_h__2_433_){
_start:
{
lean_object* v_zero_434_; uint8_t v_isZero_435_; 
v_zero_434_ = lean_unsigned_to_nat(0u);
v_isZero_435_ = lean_nat_dec_eq(v_s_429_, v_zero_434_);
if (v_isZero_435_ == 1)
{
lean_object* v___x_436_; 
lean_dec(v_h__2_433_);
v___x_436_ = lean_apply_3(v_h__1_432_, lean_box(0), lean_box(0), lean_box(0));
return v___x_436_;
}
else
{
lean_object* v_one_437_; lean_object* v_n_438_; lean_object* v___x_439_; 
lean_dec(v_h__1_432_);
v_one_437_ = lean_unsigned_to_nat(1u);
v_n_438_ = lean_nat_sub(v_s_429_, v_one_437_);
v___x_439_ = lean_apply_4(v_h__2_433_, v_n_438_, lean_box(0), lean_box(0), lean_box(0));
return v___x_439_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter___boxed(lean_object* v_w_440_, lean_object* v_motive_441_, lean_object* v_s_442_, lean_object* v_hs_443_, lean_object* v_hslt_444_, lean_object* v_h__1_445_, lean_object* v_h__2_446_){
_start:
{
lean_object* v_res_447_; 
v_res_447_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__3_splitter(v_w_440_, v_motive_441_, v_s_442_, v_hs_443_, v_hslt_444_, v_h__1_445_, v_h__2_446_);
lean_dec(v_s_442_);
lean_dec(v_w_440_);
return v_res_447_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___redArg(lean_object* v_s_x27_448_, lean_object* v_h__1_449_, lean_object* v_h__2_450_){
_start:
{
lean_object* v_zero_451_; uint8_t v_isZero_452_; 
v_zero_451_ = lean_unsigned_to_nat(0u);
v_isZero_452_ = lean_nat_dec_eq(v_s_x27_448_, v_zero_451_);
if (v_isZero_452_ == 1)
{
lean_object* v___x_453_; 
lean_dec(v_h__2_450_);
v___x_453_ = lean_apply_4(v_h__1_449_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_453_;
}
else
{
lean_object* v_one_454_; lean_object* v_n_455_; lean_object* v___x_456_; 
lean_dec(v_h__1_449_);
v_one_454_ = lean_unsigned_to_nat(1u);
v_n_455_ = lean_nat_sub(v_s_x27_448_, v_one_454_);
v___x_456_ = lean_apply_5(v_h__2_450_, v_n_455_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_456_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___redArg___boxed(lean_object* v_s_x27_457_, lean_object* v_h__1_458_, lean_object* v_h__2_459_){
_start:
{
lean_object* v_res_460_; 
v_res_460_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___redArg(v_s_x27_457_, v_h__1_458_, v_h__2_459_);
lean_dec(v_s_x27_457_);
return v_res_460_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter(lean_object* v_w_461_, lean_object* v_s_462_, lean_object* v_motive_463_, lean_object* v_s_x27_464_, lean_object* v_hs_465_, lean_object* v_hslt_466_, lean_object* v_hs0_467_, lean_object* v_h__1_468_, lean_object* v_h__2_469_){
_start:
{
lean_object* v_zero_470_; uint8_t v_isZero_471_; 
v_zero_470_ = lean_unsigned_to_nat(0u);
v_isZero_471_ = lean_nat_dec_eq(v_s_x27_464_, v_zero_470_);
if (v_isZero_471_ == 1)
{
lean_object* v___x_472_; 
lean_dec(v_h__2_469_);
v___x_472_ = lean_apply_4(v_h__1_468_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_472_;
}
else
{
lean_object* v_one_473_; lean_object* v_n_474_; lean_object* v___x_475_; 
lean_dec(v_h__1_468_);
v_one_473_ = lean_unsigned_to_nat(1u);
v_n_474_ = lean_nat_sub(v_s_x27_464_, v_one_473_);
v___x_475_ = lean_apply_5(v_h__2_469_, v_n_474_, lean_box(0), lean_box(0), lean_box(0), lean_box(0));
return v___x_475_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter___boxed(lean_object* v_w_476_, lean_object* v_s_477_, lean_object* v_motive_478_, lean_object* v_s_x27_479_, lean_object* v_hs_480_, lean_object* v_hslt_481_, lean_object* v_hs0_482_, lean_object* v_h__1_483_, lean_object* v_h__2_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_resRec_match__1_splitter(v_w_476_, v_s_477_, v_motive_478_, v_s_x27_479_, v_hs_480_, v_hslt_481_, v_hs0_482_, v_h__1_483_, v_h__2_484_);
lean_dec(v_s_x27_479_);
lean_dec(v_s_477_);
lean_dec(v_w_476_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg(lean_object* v_idx_486_, lean_object* v_len_487_, lean_object* v_x_488_){
_start:
{
lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
v___x_489_ = lean_unsigned_to_nat(1u);
v___x_490_ = l_BitVec_extractLsb_x27___redArg(v_idx_486_, v___x_489_, v_x_488_);
v___x_491_ = l_BitVec_setWidth(v___x_489_, v_len_487_, v___x_490_);
lean_dec(v___x_490_);
return v___x_491_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___redArg___boxed(lean_object* v_idx_492_, lean_object* v_len_493_, lean_object* v_x_494_){
_start:
{
lean_object* v_res_495_; 
v_res_495_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_492_, v_len_493_, v_x_494_);
lean_dec(v_x_494_);
lean_dec(v_len_493_);
lean_dec(v_idx_492_);
return v_res_495_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit(lean_object* v_w_496_, lean_object* v_idx_497_, lean_object* v_len_498_, lean_object* v_x_499_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_497_, v_len_498_, v_x_499_);
return v___x_500_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendBit___boxed(lean_object* v_w_501_, lean_object* v_idx_502_, lean_object* v_len_503_, lean_object* v_x_504_){
_start:
{
lean_object* v_res_505_; 
v_res_505_ = l_BitVec_Bitblast_extractAndExtendBit(v_w_501_, v_idx_502_, v_len_503_, v_x_504_);
lean_dec(v_x_504_);
lean_dec(v_len_503_);
lean_dec(v_idx_502_);
lean_dec(v_w_501_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg(lean_object* v_w_506_, lean_object* v_k_507_, lean_object* v_len_508_, lean_object* v_x_509_, lean_object* v_acc_510_){
_start:
{
lean_object* v___x_511_; lean_object* v_zero_512_; uint8_t v_isZero_513_; 
v___x_511_ = lean_nat_sub(v_w_506_, v_k_507_);
v_zero_512_ = lean_unsigned_to_nat(0u);
v_isZero_513_ = lean_nat_dec_eq(v___x_511_, v_zero_512_);
lean_dec(v___x_511_);
if (v_isZero_513_ == 1)
{
lean_dec(v_k_507_);
return v_acc_510_;
}
else
{
lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v_acc_x27_516_; lean_object* v___x_517_; lean_object* v___x_518_; 
v___x_514_ = lean_nat_mul(v_k_507_, v_len_508_);
v___x_515_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_k_507_, v_len_508_, v_x_509_);
v_acc_x27_516_ = l_BitVec_append___redArg(v___x_514_, v___x_515_, v_acc_510_);
lean_dec(v_acc_510_);
lean_dec(v___x_515_);
lean_dec(v___x_514_);
v___x_517_ = lean_unsigned_to_nat(1u);
v___x_518_ = lean_nat_add(v_k_507_, v___x_517_);
lean_dec(v_k_507_);
v_k_507_ = v___x_518_;
v_acc_510_ = v_acc_x27_516_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___redArg___boxed(lean_object* v_w_520_, lean_object* v_k_521_, lean_object* v_len_522_, lean_object* v_x_523_, lean_object* v_acc_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_520_, v_k_521_, v_len_522_, v_x_523_, v_acc_524_);
lean_dec(v_x_523_);
lean_dec(v_len_522_);
lean_dec(v_w_520_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux(lean_object* v_w_526_, lean_object* v_k_527_, lean_object* v_len_528_, lean_object* v_x_529_, lean_object* v_acc_530_, lean_object* v_hle_531_){
_start:
{
lean_object* v___x_532_; 
v___x_532_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_526_, v_k_527_, v_len_528_, v_x_529_, v_acc_530_);
return v___x_532_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtendAux___boxed(lean_object* v_w_533_, lean_object* v_k_534_, lean_object* v_len_535_, lean_object* v_x_536_, lean_object* v_acc_537_, lean_object* v_hle_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = l_BitVec_Bitblast_extractAndExtendAux(v_w_533_, v_k_534_, v_len_535_, v_x_536_, v_acc_537_, v_hle_538_);
lean_dec(v_x_536_);
lean_dec(v_len_535_);
lean_dec(v_w_533_);
return v_res_539_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg(lean_object* v_x_540_, lean_object* v_h__1_541_, lean_object* v_h__2_542_){
_start:
{
lean_object* v_zero_543_; uint8_t v_isZero_544_; 
v_zero_543_ = lean_unsigned_to_nat(0u);
v_isZero_544_ = lean_nat_dec_eq(v_x_540_, v_zero_543_);
if (v_isZero_544_ == 1)
{
lean_object* v___x_545_; 
lean_dec(v_h__2_542_);
v___x_545_ = lean_apply_1(v_h__1_541_, lean_box(0));
return v___x_545_;
}
else
{
lean_object* v_one_546_; lean_object* v_n_547_; lean_object* v___x_548_; 
lean_dec(v_h__1_541_);
v_one_546_ = lean_unsigned_to_nat(1u);
v_n_547_ = lean_nat_sub(v_x_540_, v_one_546_);
v___x_548_ = lean_apply_2(v_h__2_542_, v_n_547_, lean_box(0));
return v___x_548_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg___boxed(lean_object* v_x_549_, lean_object* v_h__1_550_, lean_object* v_h__2_551_){
_start:
{
lean_object* v_res_552_; 
v_res_552_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___redArg(v_x_549_, v_h__1_550_, v_h__2_551_);
lean_dec(v_x_549_);
return v_res_552_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter(lean_object* v_motive_553_, lean_object* v_x_554_, lean_object* v_h__1_555_, lean_object* v_h__2_556_){
_start:
{
lean_object* v_zero_557_; uint8_t v_isZero_558_; 
v_zero_557_ = lean_unsigned_to_nat(0u);
v_isZero_558_ = lean_nat_dec_eq(v_x_554_, v_zero_557_);
if (v_isZero_558_ == 1)
{
lean_object* v___x_559_; 
lean_dec(v_h__2_556_);
v___x_559_ = lean_apply_1(v_h__1_555_, lean_box(0));
return v___x_559_;
}
else
{
lean_object* v_one_560_; lean_object* v_n_561_; lean_object* v___x_562_; 
lean_dec(v_h__1_555_);
v_one_560_ = lean_unsigned_to_nat(1u);
v_n_561_ = lean_nat_sub(v_x_554_, v_one_560_);
v___x_562_ = lean_apply_2(v_h__2_556_, v_n_561_, lean_box(0));
return v___x_562_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter___boxed(lean_object* v_motive_563_, lean_object* v_x_564_, lean_object* v_h__1_565_, lean_object* v_h__2_566_){
_start:
{
lean_object* v_res_567_; 
v_res_567_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_extractAndExtendAux_match__1_splitter(v_motive_563_, v_x_564_, v_h__1_565_, v_h__2_566_);
lean_dec(v_x_564_);
return v_res_567_;
}
}
static lean_object* _init_l_BitVec_Bitblast_extractAndExtend___closed__0(void){
_start:
{
lean_object* v___x_568_; lean_object* v___x_569_; 
v___x_568_ = lean_unsigned_to_nat(0u);
v___x_569_ = l_BitVec_ofNat(v___x_568_, v___x_568_);
return v___x_569_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend(lean_object* v_w_570_, lean_object* v_len_571_, lean_object* v_x_572_){
_start:
{
lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_573_ = lean_unsigned_to_nat(0u);
v___x_574_ = lean_obj_once(&l_BitVec_Bitblast_extractAndExtend___closed__0, &l_BitVec_Bitblast_extractAndExtend___closed__0_once, _init_l_BitVec_Bitblast_extractAndExtend___closed__0);
v___x_575_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_570_, v___x_573_, v_len_571_, v_x_572_, v___x_574_);
return v___x_575_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_extractAndExtend___boxed(lean_object* v_w_576_, lean_object* v_len_577_, lean_object* v_x_578_){
_start:
{
lean_object* v_res_579_; 
v_res_579_ = l_BitVec_Bitblast_extractAndExtend(v_w_576_, v_len_577_, v_x_578_);
lean_dec(v_x_578_);
lean_dec(v_len_577_);
lean_dec(v_w_576_);
return v_res_579_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg(lean_object* v_len_580_, lean_object* v_w_581_, lean_object* v_iterNum_582_, lean_object* v_oldLayer_583_, lean_object* v_newLayer_584_){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_585_ = lean_unsigned_to_nat(2u);
v___x_586_ = lean_nat_mul(v_iterNum_582_, v___x_585_);
v___x_587_ = lean_nat_sub(v_len_580_, v___x_586_);
lean_dec(v___x_586_);
v___x_588_ = lean_unsigned_to_nat(0u);
v___x_589_ = lean_nat_dec_eq(v___x_587_, v___x_588_);
lean_dec(v___x_587_);
if (v___x_589_ == 0)
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v_op1_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v_op2_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v_newLayer_x27_599_; lean_object* v___x_600_; 
v___x_590_ = lean_nat_mul(v___x_585_, v_iterNum_582_);
v___x_591_ = lean_nat_mul(v___x_590_, v_w_581_);
v_op1_592_ = l_BitVec_extractLsb_x27___redArg(v___x_591_, v_w_581_, v_oldLayer_583_);
lean_dec(v___x_591_);
v___x_593_ = lean_unsigned_to_nat(1u);
v___x_594_ = lean_nat_add(v___x_590_, v___x_593_);
lean_dec(v___x_590_);
v___x_595_ = lean_nat_mul(v___x_594_, v_w_581_);
lean_dec(v___x_594_);
v_op2_596_ = l_BitVec_extractLsb_x27___redArg(v___x_595_, v_w_581_, v_oldLayer_583_);
lean_dec(v___x_595_);
v___x_597_ = lean_nat_mul(v_iterNum_582_, v_w_581_);
v___x_598_ = l_BitVec_add(v_w_581_, v_op1_592_, v_op2_596_);
lean_dec(v_op2_596_);
lean_dec(v_op1_592_);
v_newLayer_x27_599_ = l_BitVec_append___redArg(v___x_597_, v___x_598_, v_newLayer_584_);
lean_dec(v_newLayer_584_);
lean_dec(v___x_598_);
lean_dec(v___x_597_);
v___x_600_ = lean_nat_add(v_iterNum_582_, v___x_593_);
lean_dec(v_iterNum_582_);
v_iterNum_582_ = v___x_600_;
v_newLayer_584_ = v_newLayer_x27_599_;
goto _start;
}
else
{
lean_dec(v_iterNum_582_);
return v_newLayer_584_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___redArg___boxed(lean_object* v_len_602_, lean_object* v_w_603_, lean_object* v_iterNum_604_, lean_object* v_oldLayer_605_, lean_object* v_newLayer_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_602_, v_w_603_, v_iterNum_604_, v_oldLayer_605_, v_newLayer_606_);
lean_dec(v_oldLayer_605_);
lean_dec(v_w_603_);
lean_dec(v_len_602_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer(lean_object* v_len_608_, lean_object* v_w_609_, lean_object* v_iterNum_610_, lean_object* v_oldLayer_611_, lean_object* v_newLayer_612_, lean_object* v_hold_613_){
_start:
{
lean_object* v___x_614_; 
v___x_614_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_608_, v_w_609_, v_iterNum_610_, v_oldLayer_611_, v_newLayer_612_);
return v___x_614_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopLayer___boxed(lean_object* v_len_615_, lean_object* v_w_616_, lean_object* v_iterNum_617_, lean_object* v_oldLayer_618_, lean_object* v_newLayer_619_, lean_object* v_hold_620_){
_start:
{
lean_object* v_res_621_; 
v_res_621_ = l_BitVec_Bitblast_cpopLayer(v_len_615_, v_w_616_, v_iterNum_617_, v_oldLayer_618_, v_newLayer_619_, v_hold_620_);
lean_dec(v_oldLayer_618_);
lean_dec(v_w_616_);
lean_dec(v_len_615_);
return v_res_621_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree(lean_object* v_len_622_, lean_object* v_w_623_, lean_object* v_l_624_){
_start:
{
lean_object* v___x_625_; uint8_t v___x_626_; 
v___x_625_ = lean_unsigned_to_nat(0u);
v___x_626_ = lean_nat_dec_eq(v_len_622_, v___x_625_);
if (v___x_626_ == 0)
{
lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_627_ = lean_unsigned_to_nat(1u);
v___x_628_ = lean_nat_dec_eq(v_len_622_, v___x_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; 
v___x_629_ = lean_nat_add(v_len_622_, v___x_627_);
v___x_630_ = lean_nat_shiftr(v___x_629_, v___x_627_);
lean_dec(v___x_629_);
v___x_631_ = lean_obj_once(&l_BitVec_Bitblast_extractAndExtend___closed__0, &l_BitVec_Bitblast_extractAndExtend___closed__0_once, _init_l_BitVec_Bitblast_extractAndExtend___closed__0);
v___x_632_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_622_, v_w_623_, v___x_625_, v_l_624_, v___x_631_);
lean_dec(v_l_624_);
lean_dec(v_len_622_);
v_len_622_ = v___x_630_;
v_l_624_ = v___x_632_;
goto _start;
}
else
{
lean_dec(v_len_622_);
return v_l_624_;
}
}
else
{
lean_object* v___x_634_; 
lean_dec(v_l_624_);
lean_dec(v_len_622_);
v___x_634_ = l_BitVec_ofNat(v_w_623_, v___x_625_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopTree___boxed(lean_object* v_len_635_, lean_object* v_w_636_, lean_object* v_l_637_){
_start:
{
lean_object* v_res_638_; 
v_res_638_ = l_BitVec_Bitblast_cpopTree(v_len_635_, v_w_636_, v_l_637_);
lean_dec(v_w_636_);
return v_res_638_;
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec(lean_object* v_w_639_, lean_object* v_x_640_){
_start:
{
lean_object* v___x_641_; uint8_t v___x_642_; 
v___x_641_ = lean_unsigned_to_nat(1u);
v___x_642_ = lean_nat_dec_lt(v___x_641_, v_w_639_);
if (v___x_642_ == 0)
{
lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_643_ = lean_unsigned_to_nat(0u);
v___x_644_ = lean_nat_dec_lt(v___x_643_, v_w_639_);
if (v___x_644_ == 0)
{
lean_object* v___x_645_; 
v___x_645_ = l_BitVec_ofNat(v_w_639_, v___x_643_);
lean_dec(v_w_639_);
return v___x_645_;
}
else
{
lean_dec(v_w_639_);
lean_inc(v_x_640_);
return v_x_640_;
}
}
else
{
lean_object* v_extendedBits_646_; lean_object* v___x_647_; 
v_extendedBits_646_ = l_BitVec_Bitblast_extractAndExtend(v_w_639_, v_w_639_, v_x_640_);
lean_inc(v_w_639_);
v___x_647_ = l_BitVec_Bitblast_cpopTree(v_w_639_, v_w_639_, v_extendedBits_646_);
lean_dec(v_w_639_);
return v___x_647_;
}
}
}
LEAN_EXPORT lean_object* l_BitVec_Bitblast_cpopRec___boxed(lean_object* v_w_648_, lean_object* v_x_649_){
_start:
{
lean_object* v_res_650_; 
v_res_650_ = l_BitVec_Bitblast_cpopRec(v_w_648_, v_x_649_);
lean_dec(v_x_649_);
return v_res_650_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(lean_object* v_w_651_, lean_object* v_x_652_, lean_object* v_rem_653_, lean_object* v_acc_654_){
_start:
{
lean_object* v_zero_655_; uint8_t v_isZero_656_; 
v_zero_655_ = lean_unsigned_to_nat(0u);
v_isZero_656_ = lean_nat_dec_eq(v_rem_653_, v_zero_655_);
if (v_isZero_656_ == 1)
{
lean_dec(v_rem_653_);
return v_acc_654_;
}
else
{
lean_object* v_one_657_; lean_object* v_n_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; 
v_one_657_ = lean_unsigned_to_nat(1u);
v_n_658_ = lean_nat_sub(v_rem_653_, v_one_657_);
lean_dec(v_rem_653_);
v___x_659_ = lean_nat_mul(v_n_658_, v_w_651_);
v___x_660_ = l_BitVec_extractLsb_x27___redArg(v___x_659_, v_w_651_, v_x_652_);
lean_dec(v___x_659_);
v___x_661_ = l_BitVec_add(v_w_651_, v_acc_654_, v___x_660_);
lean_dec(v___x_660_);
lean_dec(v_acc_654_);
v_rem_653_ = v_n_658_;
v_acc_654_ = v___x_661_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg___boxed(lean_object* v_w_663_, lean_object* v_x_664_, lean_object* v_rem_665_, lean_object* v_acc_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_663_, v_x_664_, v_rem_665_, v_acc_666_);
lean_dec(v_x_664_);
lean_dec(v_w_663_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(lean_object* v_l_668_, lean_object* v_w_669_, lean_object* v_x_670_, lean_object* v_rem_671_, lean_object* v_acc_672_){
_start:
{
lean_object* v___x_673_; 
v___x_673_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_669_, v_x_670_, v_rem_671_, v_acc_672_);
return v___x_673_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___boxed(lean_object* v_l_674_, lean_object* v_w_675_, lean_object* v_x_676_, lean_object* v_rem_677_, lean_object* v_acc_678_){
_start:
{
lean_object* v_res_679_; 
v_res_679_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux(v_l_674_, v_w_675_, v_x_676_, v_rem_677_, v_acc_678_);
lean_dec(v_x_676_);
lean_dec(v_w_675_);
lean_dec(v_l_674_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(lean_object* v_l_680_, lean_object* v_w_681_, lean_object* v_x_682_){
_start:
{
lean_object* v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; 
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = l_BitVec_ofNat(v_w_681_, v___x_683_);
v___x_685_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRecAux___redArg(v_w_681_, v_x_682_, v_l_680_, v___x_684_);
return v___x_685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec___boxed(lean_object* v_l_686_, lean_object* v_w_687_, lean_object* v_x_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l___private_Init_Data_BitVec_Bitblast_0__BitVec_Bitblast_addRec(v_l_686_, v_w_687_, v_x_688_);
lean_dec(v_x_688_);
lean_dec(v_w_687_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adcb(uint8_t v_x_690_, uint8_t v_y_691_, uint8_t v_c_692_){
_start:
{
lean_object* v___x_693_; 
v___x_693_ = l_BitVec_Bitblast_adcb(v_x_690_, v_y_691_, v_c_692_);
return v___x_693_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adcb___boxed(lean_object* v_x_694_, lean_object* v_y_695_, lean_object* v_c_696_){
_start:
{
uint8_t v_x_boxed_697_; uint8_t v_y_boxed_698_; uint8_t v_c_boxed_699_; lean_object* v_res_700_; 
v_x_boxed_697_ = lean_unbox(v_x_694_);
v_y_boxed_698_ = lean_unbox(v_y_695_);
v_c_boxed_699_ = lean_unbox(v_c_696_);
v_res_700_ = l_BitVec_adcb(v_x_boxed_697_, v_y_boxed_698_, v_c_boxed_699_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adc(lean_object* v_w_701_, lean_object* v_x_702_, lean_object* v_y_703_, uint8_t v_a_704_){
_start:
{
lean_object* v___x_705_; 
v___x_705_ = l_BitVec_Bitblast_adc(v_w_701_, v_x_702_, v_y_703_, v_a_704_);
return v___x_705_;
}
}
LEAN_EXPORT lean_object* l_BitVec_adc___boxed(lean_object* v_w_706_, lean_object* v_x_707_, lean_object* v_y_708_, lean_object* v_a_709_){
_start:
{
uint8_t v_a_4__boxed_710_; lean_object* v_res_711_; 
v_a_4__boxed_710_ = lean_unbox(v_a_709_);
v_res_711_ = l_BitVec_adc(v_w_706_, v_x_707_, v_y_708_, v_a_4__boxed_710_);
lean_dec(v_w_706_);
return v_res_711_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mulRec(lean_object* v_w_712_, lean_object* v_x_713_, lean_object* v_y_714_, lean_object* v_s_715_){
_start:
{
lean_object* v___x_716_; 
v___x_716_ = l_BitVec_Bitblast_mulRec(v_w_712_, v_x_713_, v_y_714_, v_s_715_);
return v___x_716_;
}
}
LEAN_EXPORT lean_object* l_BitVec_mulRec___boxed(lean_object* v_w_717_, lean_object* v_x_718_, lean_object* v_y_719_, lean_object* v_s_720_){
_start:
{
lean_object* v_res_721_; 
v_res_721_ = l_BitVec_mulRec(v_w_717_, v_x_718_, v_y_719_, v_s_720_);
lean_dec(v_s_720_);
lean_dec(v_y_719_);
lean_dec(v_x_718_);
lean_dec(v_w_717_);
return v_res_721_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec(lean_object* v_w_u2081_722_, lean_object* v_w_u2082_723_, lean_object* v_x_724_, lean_object* v_y_725_, lean_object* v_n_726_){
_start:
{
lean_object* v___x_727_; 
v___x_727_ = l_BitVec_Bitblast_shiftLeftRec(v_w_u2081_722_, v_w_u2082_723_, v_x_724_, v_y_725_, v_n_726_);
return v___x_727_;
}
}
LEAN_EXPORT lean_object* l_BitVec_shiftLeftRec___boxed(lean_object* v_w_u2081_728_, lean_object* v_w_u2082_729_, lean_object* v_x_730_, lean_object* v_y_731_, lean_object* v_n_732_){
_start:
{
lean_object* v_res_733_; 
v_res_733_ = l_BitVec_shiftLeftRec(v_w_u2081_728_, v_w_u2082_729_, v_x_730_, v_y_731_, v_n_732_);
lean_dec(v_n_732_);
lean_dec(v_y_731_);
lean_dec(v_x_730_);
lean_dec(v_w_u2082_729_);
lean_dec(v_w_u2081_728_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_BitVec_DivModState_init(lean_object* v_w_734_){
_start:
{
lean_object* v___x_735_; 
v___x_735_ = l_BitVec_Bitblast_DivModState_init(v_w_734_);
return v___x_735_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift(lean_object* v_w_736_, lean_object* v_args_737_, lean_object* v_qr_738_){
_start:
{
lean_object* v___x_739_; 
v___x_739_ = l_BitVec_Bitblast_divSubtractShift(v_w_736_, v_args_737_, v_qr_738_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divSubtractShift___boxed(lean_object* v_w_740_, lean_object* v_args_741_, lean_object* v_qr_742_){
_start:
{
lean_object* v_res_743_; 
v_res_743_ = l_BitVec_divSubtractShift(v_w_740_, v_args_741_, v_qr_742_);
lean_dec_ref(v_args_741_);
lean_dec(v_w_740_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divRec(lean_object* v_w_744_, lean_object* v_m_745_, lean_object* v_args_746_, lean_object* v_qr_747_){
_start:
{
lean_object* v___x_748_; 
v___x_748_ = l_BitVec_Bitblast_divRec(v_w_744_, v_m_745_, v_args_746_, v_qr_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_BitVec_divRec___boxed(lean_object* v_w_749_, lean_object* v_m_750_, lean_object* v_args_751_, lean_object* v_qr_752_){
_start:
{
lean_object* v_res_753_; 
v_res_753_ = l_BitVec_divRec(v_w_749_, v_m_750_, v_args_751_, v_qr_752_);
lean_dec_ref(v_args_751_);
lean_dec(v_w_749_);
return v_res_753_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec(lean_object* v_w_u2081_754_, lean_object* v_w_u2082_755_, lean_object* v_x_756_, lean_object* v_y_757_, lean_object* v_n_758_){
_start:
{
lean_object* v___x_759_; 
v___x_759_ = l_BitVec_Bitblast_sshiftRightRec(v_w_u2081_754_, v_w_u2082_755_, v_x_756_, v_y_757_, v_n_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_BitVec_sshiftRightRec___boxed(lean_object* v_w_u2081_760_, lean_object* v_w_u2082_761_, lean_object* v_x_762_, lean_object* v_y_763_, lean_object* v_n_764_){
_start:
{
lean_object* v_res_765_; 
v_res_765_ = l_BitVec_sshiftRightRec(v_w_u2081_760_, v_w_u2082_761_, v_x_762_, v_y_763_, v_n_764_);
lean_dec(v_n_764_);
lean_dec(v_y_763_);
lean_dec(v_w_u2082_761_);
lean_dec(v_w_u2081_760_);
return v_res_765_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg(lean_object* v_w_u2082_766_, lean_object* v_x_767_, lean_object* v_y_768_, lean_object* v_n_769_){
_start:
{
lean_object* v___x_770_; 
v___x_770_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_766_, v_x_767_, v_y_768_, v_n_769_);
return v___x_770_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___redArg___boxed(lean_object* v_w_u2082_771_, lean_object* v_x_772_, lean_object* v_y_773_, lean_object* v_n_774_){
_start:
{
lean_object* v_res_775_; 
v_res_775_ = l_BitVec_ushiftRightRec___redArg(v_w_u2082_771_, v_x_772_, v_y_773_, v_n_774_);
lean_dec(v_n_774_);
lean_dec(v_y_773_);
lean_dec(v_x_772_);
lean_dec(v_w_u2082_771_);
return v_res_775_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec(lean_object* v_w_u2081_776_, lean_object* v_w_u2082_777_, lean_object* v_x_778_, lean_object* v_y_779_, lean_object* v_n_780_){
_start:
{
lean_object* v___x_781_; 
v___x_781_ = l_BitVec_Bitblast_ushiftRightRec___redArg(v_w_u2082_777_, v_x_778_, v_y_779_, v_n_780_);
return v___x_781_;
}
}
LEAN_EXPORT lean_object* l_BitVec_ushiftRightRec___boxed(lean_object* v_w_u2081_782_, lean_object* v_w_u2082_783_, lean_object* v_x_784_, lean_object* v_y_785_, lean_object* v_n_786_){
_start:
{
lean_object* v_res_787_; 
v_res_787_ = l_BitVec_ushiftRightRec(v_w_u2081_782_, v_w_u2082_783_, v_x_784_, v_y_785_, v_n_786_);
lean_dec(v_n_786_);
lean_dec(v_y_785_);
lean_dec(v_x_784_);
lean_dec(v_w_u2082_783_);
lean_dec(v_w_u2081_782_);
return v_res_787_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uppcRec___redArg(lean_object* v_w_788_, lean_object* v_x_789_, lean_object* v_s_790_){
_start:
{
uint8_t v___x_791_; 
v___x_791_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_788_, v_x_789_, v_s_790_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uppcRec___redArg___boxed(lean_object* v_w_792_, lean_object* v_x_793_, lean_object* v_s_794_){
_start:
{
uint8_t v_res_795_; lean_object* v_r_796_; 
v_res_795_ = l_BitVec_uppcRec___redArg(v_w_792_, v_x_793_, v_s_794_);
lean_dec(v_x_793_);
lean_dec(v_w_792_);
v_r_796_ = lean_box(v_res_795_);
return v_r_796_;
}
}
LEAN_EXPORT uint8_t l_BitVec_uppcRec(lean_object* v_w_797_, lean_object* v_x_798_, lean_object* v_s_799_, lean_object* v_hs_800_){
_start:
{
uint8_t v___x_801_; 
v___x_801_ = l_BitVec_Bitblast_uppcRec___redArg(v_w_797_, v_x_798_, v_s_799_);
return v___x_801_;
}
}
LEAN_EXPORT lean_object* l_BitVec_uppcRec___boxed(lean_object* v_w_802_, lean_object* v_x_803_, lean_object* v_s_804_, lean_object* v_hs_805_){
_start:
{
uint8_t v_res_806_; lean_object* v_r_807_; 
v_res_806_ = l_BitVec_uppcRec(v_w_802_, v_x_803_, v_s_804_, v_hs_805_);
lean_dec(v_x_803_);
lean_dec(v_w_802_);
v_r_807_ = lean_box(v_res_806_);
return v_r_807_;
}
}
LEAN_EXPORT uint8_t l_BitVec_aandRec___redArg(lean_object* v_w_808_, lean_object* v_x_809_, lean_object* v_y_810_, lean_object* v_s_811_){
_start:
{
uint8_t v___x_812_; 
v___x_812_ = l_BitVec_Bitblast_aandRec___redArg(v_w_808_, v_x_809_, v_y_810_, v_s_811_);
return v___x_812_;
}
}
LEAN_EXPORT lean_object* l_BitVec_aandRec___redArg___boxed(lean_object* v_w_813_, lean_object* v_x_814_, lean_object* v_y_815_, lean_object* v_s_816_){
_start:
{
uint8_t v_res_817_; lean_object* v_r_818_; 
v_res_817_ = l_BitVec_aandRec___redArg(v_w_813_, v_x_814_, v_y_815_, v_s_816_);
lean_dec(v_y_815_);
lean_dec(v_x_814_);
lean_dec(v_w_813_);
v_r_818_ = lean_box(v_res_817_);
return v_r_818_;
}
}
LEAN_EXPORT uint8_t l_BitVec_aandRec(lean_object* v_w_819_, lean_object* v_x_820_, lean_object* v_y_821_, lean_object* v_s_822_, lean_object* v_hs_823_){
_start:
{
uint8_t v___x_824_; 
v___x_824_ = l_BitVec_Bitblast_aandRec___redArg(v_w_819_, v_x_820_, v_y_821_, v_s_822_);
return v___x_824_;
}
}
LEAN_EXPORT lean_object* l_BitVec_aandRec___boxed(lean_object* v_w_825_, lean_object* v_x_826_, lean_object* v_y_827_, lean_object* v_s_828_, lean_object* v_hs_829_){
_start:
{
uint8_t v_res_830_; lean_object* v_r_831_; 
v_res_830_ = l_BitVec_aandRec(v_w_825_, v_x_826_, v_y_827_, v_s_828_, v_hs_829_);
lean_dec(v_y_827_);
lean_dec(v_x_826_);
lean_dec(v_w_825_);
v_r_831_ = lean_box(v_res_830_);
return v_r_831_;
}
}
LEAN_EXPORT uint8_t l_BitVec_resRec___redArg(lean_object* v_w_832_, lean_object* v_x_833_, lean_object* v_y_834_, lean_object* v_s_835_){
_start:
{
uint8_t v___x_836_; 
v___x_836_ = l_BitVec_Bitblast_resRec___redArg(v_w_832_, v_x_833_, v_y_834_, v_s_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_BitVec_resRec___redArg___boxed(lean_object* v_w_837_, lean_object* v_x_838_, lean_object* v_y_839_, lean_object* v_s_840_){
_start:
{
uint8_t v_res_841_; lean_object* v_r_842_; 
v_res_841_ = l_BitVec_resRec___redArg(v_w_837_, v_x_838_, v_y_839_, v_s_840_);
lean_dec(v_y_839_);
lean_dec(v_x_838_);
lean_dec(v_w_837_);
v_r_842_ = lean_box(v_res_841_);
return v_r_842_;
}
}
LEAN_EXPORT uint8_t l_BitVec_resRec(lean_object* v_w_843_, lean_object* v_x_844_, lean_object* v_y_845_, lean_object* v_s_846_, lean_object* v_hs_847_, lean_object* v_hslt_848_){
_start:
{
uint8_t v___x_849_; 
v___x_849_ = l_BitVec_Bitblast_resRec___redArg(v_w_843_, v_x_844_, v_y_845_, v_s_846_);
return v___x_849_;
}
}
LEAN_EXPORT lean_object* l_BitVec_resRec___boxed(lean_object* v_w_850_, lean_object* v_x_851_, lean_object* v_y_852_, lean_object* v_s_853_, lean_object* v_hs_854_, lean_object* v_hslt_855_){
_start:
{
uint8_t v_res_856_; lean_object* v_r_857_; 
v_res_856_ = l_BitVec_resRec(v_w_850_, v_x_851_, v_y_852_, v_s_853_, v_hs_854_, v_hslt_855_);
lean_dec(v_y_852_);
lean_dec(v_x_851_);
lean_dec(v_w_850_);
v_r_857_ = lean_box(v_res_856_);
return v_r_857_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg(lean_object* v_idx_858_, lean_object* v_len_859_, lean_object* v_x_860_){
_start:
{
lean_object* v___x_861_; 
v___x_861_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_858_, v_len_859_, v_x_860_);
return v___x_861_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___redArg___boxed(lean_object* v_idx_862_, lean_object* v_len_863_, lean_object* v_x_864_){
_start:
{
lean_object* v_res_865_; 
v_res_865_ = l_BitVec_extractAndExtendBit___redArg(v_idx_862_, v_len_863_, v_x_864_);
lean_dec(v_x_864_);
lean_dec(v_len_863_);
lean_dec(v_idx_862_);
return v_res_865_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit(lean_object* v_w_866_, lean_object* v_idx_867_, lean_object* v_len_868_, lean_object* v_x_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = l_BitVec_Bitblast_extractAndExtendBit___redArg(v_idx_867_, v_len_868_, v_x_869_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendBit___boxed(lean_object* v_w_871_, lean_object* v_idx_872_, lean_object* v_len_873_, lean_object* v_x_874_){
_start:
{
lean_object* v_res_875_; 
v_res_875_ = l_BitVec_extractAndExtendBit(v_w_871_, v_idx_872_, v_len_873_, v_x_874_);
lean_dec(v_x_874_);
lean_dec(v_len_873_);
lean_dec(v_idx_872_);
lean_dec(v_w_871_);
return v_res_875_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg(lean_object* v_w_876_, lean_object* v_k_877_, lean_object* v_len_878_, lean_object* v_x_879_, lean_object* v_acc_880_){
_start:
{
lean_object* v___x_881_; 
v___x_881_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_876_, v_k_877_, v_len_878_, v_x_879_, v_acc_880_);
return v___x_881_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___redArg___boxed(lean_object* v_w_882_, lean_object* v_k_883_, lean_object* v_len_884_, lean_object* v_x_885_, lean_object* v_acc_886_){
_start:
{
lean_object* v_res_887_; 
v_res_887_ = l_BitVec_extractAndExtendAux___redArg(v_w_882_, v_k_883_, v_len_884_, v_x_885_, v_acc_886_);
lean_dec(v_x_885_);
lean_dec(v_len_884_);
lean_dec(v_w_882_);
return v_res_887_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux(lean_object* v_w_888_, lean_object* v_k_889_, lean_object* v_len_890_, lean_object* v_x_891_, lean_object* v_acc_892_, lean_object* v_hle_893_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l_BitVec_Bitblast_extractAndExtendAux___redArg(v_w_888_, v_k_889_, v_len_890_, v_x_891_, v_acc_892_);
return v___x_894_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtendAux___boxed(lean_object* v_w_895_, lean_object* v_k_896_, lean_object* v_len_897_, lean_object* v_x_898_, lean_object* v_acc_899_, lean_object* v_hle_900_){
_start:
{
lean_object* v_res_901_; 
v_res_901_ = l_BitVec_extractAndExtendAux(v_w_895_, v_k_896_, v_len_897_, v_x_898_, v_acc_899_, v_hle_900_);
lean_dec(v_x_898_);
lean_dec(v_len_897_);
lean_dec(v_w_895_);
return v_res_901_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend(lean_object* v_w_902_, lean_object* v_len_903_, lean_object* v_x_904_){
_start:
{
lean_object* v___x_905_; 
v___x_905_ = l_BitVec_Bitblast_extractAndExtend(v_w_902_, v_len_903_, v_x_904_);
return v___x_905_;
}
}
LEAN_EXPORT lean_object* l_BitVec_extractAndExtend___boxed(lean_object* v_w_906_, lean_object* v_len_907_, lean_object* v_x_908_){
_start:
{
lean_object* v_res_909_; 
v_res_909_ = l_BitVec_extractAndExtend(v_w_906_, v_len_907_, v_x_908_);
lean_dec(v_x_908_);
lean_dec(v_len_907_);
lean_dec(v_w_906_);
return v_res_909_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg(lean_object* v_len_910_, lean_object* v_w_911_, lean_object* v_iterNum_912_, lean_object* v_oldLayer_913_, lean_object* v_newLayer_914_){
_start:
{
lean_object* v___x_915_; 
v___x_915_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_910_, v_w_911_, v_iterNum_912_, v_oldLayer_913_, v_newLayer_914_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___redArg___boxed(lean_object* v_len_916_, lean_object* v_w_917_, lean_object* v_iterNum_918_, lean_object* v_oldLayer_919_, lean_object* v_newLayer_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l_BitVec_cpopLayer___redArg(v_len_916_, v_w_917_, v_iterNum_918_, v_oldLayer_919_, v_newLayer_920_);
lean_dec(v_oldLayer_919_);
lean_dec(v_w_917_);
lean_dec(v_len_916_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer(lean_object* v_len_922_, lean_object* v_w_923_, lean_object* v_iterNum_924_, lean_object* v_oldLayer_925_, lean_object* v_newLayer_926_, lean_object* v_hold_927_){
_start:
{
lean_object* v___x_928_; 
v___x_928_ = l_BitVec_Bitblast_cpopLayer___redArg(v_len_922_, v_w_923_, v_iterNum_924_, v_oldLayer_925_, v_newLayer_926_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopLayer___boxed(lean_object* v_len_929_, lean_object* v_w_930_, lean_object* v_iterNum_931_, lean_object* v_oldLayer_932_, lean_object* v_newLayer_933_, lean_object* v_hold_934_){
_start:
{
lean_object* v_res_935_; 
v_res_935_ = l_BitVec_cpopLayer(v_len_929_, v_w_930_, v_iterNum_931_, v_oldLayer_932_, v_newLayer_933_, v_hold_934_);
lean_dec(v_oldLayer_932_);
lean_dec(v_w_930_);
lean_dec(v_len_929_);
return v_res_935_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopTree(lean_object* v_len_936_, lean_object* v_w_937_, lean_object* v_l_938_){
_start:
{
lean_object* v___x_939_; 
v___x_939_ = l_BitVec_Bitblast_cpopTree(v_len_936_, v_w_937_, v_l_938_);
return v___x_939_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopTree___boxed(lean_object* v_len_940_, lean_object* v_w_941_, lean_object* v_l_942_){
_start:
{
lean_object* v_res_943_; 
v_res_943_ = l_BitVec_cpopTree(v_len_940_, v_w_941_, v_l_942_);
lean_dec(v_w_941_);
return v_res_943_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopRec(lean_object* v_w_944_, lean_object* v_x_945_){
_start:
{
lean_object* v___x_946_; 
v___x_946_ = l_BitVec_Bitblast_cpopRec(v_w_944_, v_x_945_);
return v___x_946_;
}
}
LEAN_EXPORT lean_object* l_BitVec_cpopRec___boxed(lean_object* v_w_947_, lean_object* v_x_948_){
_start:
{
lean_object* v_res_949_; 
v_res_949_ = l_BitVec_cpopRec(v_w_947_, v_x_948_);
lean_dec(v_x_948_);
return v_res_949_;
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
