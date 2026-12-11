// Lean compiler output
// Module: Init.Data.Nat.Big.Div
// Imports: public import Init.Data.Nat.Big.Mul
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
lean_object* l_Nat_Big_ofUInt64(uint64_t);
lean_object* l_Nat_Big_shiftLeft(lean_object*, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_Nat_Big_BigNat_instInhabited;
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_Big_BigNat_n(lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Nat_Big_mul(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_System_Platform_numBits;
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
lean_object* l_Nat_Big_shlLoop___redArg(lean_object*, size_t, size_t, uint64_t, size_t, uint64_t, lean_object*);
lean_object* l_Nat_Big_copyLoop___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
uint64_t lean_uint64_add(uint64_t, uint64_t);
lean_object* lean_byte_array_uset_uint64_le(lean_object*, size_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
size_t lean_usize_shift_left(size_t, size_t);
uint64_t lean_byte_array_uget_uint64_le(lean_object*, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* l_Nat_Big_chunksLoop(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
uint8_t l_Nat_Big_cmp(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_bignum_panic_out_of_memory(lean_object*);
size_t l_Nat_Big_BigNat_topNonzero___redArg(lean_object*, size_t);
size_t lean_usize_sub(size_t, size_t);
uint64_t lean_uint64_log2(uint64_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_mul_hi(uint64_t, uint64_t);
uint64_t lean_uint64_div_wide(uint64_t, uint64_t, uint64_t);
lean_object* l_Nat_Big_shrLoop___redArg(lean_object*, size_t, size_t, uint64_t, size_t, lean_object*);
lean_object* l_Nat_Big_divModSmall(lean_object*, uint64_t);
lean_object* l_Nat_Big_shiftRight(lean_object*, size_t);
lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
lean_object* l_Nat_Big_add(lean_object*, lean_object*);
size_t lean_uint64_to_usize(uint64_t);
lean_object* lean_nat_pow(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Nat_Big_renderDecimal(lean_object*);
lean_object* lean_nat_shiftl(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
lean_object* l_Nat_Big_ofDigits(lean_object*, lean_object*, lean_object*);
size_t l_Nat_Big_log2(lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_recheck(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_recheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_trial(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_trial___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___redArg(uint64_t, lean_object*, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop(uint64_t, lean_object*, size_t, lean_object*, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___redArg(lean_object*, size_t, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace(lean_object*, size_t, size_t, lean_object*, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___redArg(lean_object*, size_t, size_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace(lean_object*, size_t, size_t, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___redArg(lean_object*, size_t, uint64_t, uint64_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop(lean_object*, size_t, lean_object*, lean_object*, uint64_t, uint64_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor(lean_object*, size_t, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend(lean_object*, size_t, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg(lean_object*, size_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem(lean_object*, size_t, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg(lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore(lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuth___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuth___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuth(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuth___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divModBasecase(lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_bitLen(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_bitLen___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_pow2(size_t);
LEAN_EXPORT lean_object* l_Nat_Big_pow2___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_recip(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_recip___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_newtonDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_newtonUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_newtonFinish(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divModNewton(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_divMod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_gcdLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_gcd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_powModLoop(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_powModLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_powMod(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_powMod___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_decimalBasecaseDigits;
LEAN_EXPORT lean_object* l_Nat_Big_decimalSplitDigits;
LEAN_EXPORT lean_object* l_Nat_Big_decimalPows(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_decimalPows___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_chunksPadded___boxed__const__1;
LEAN_EXPORT lean_object* l_Nat_Big_chunksPadded(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_chunksPadded___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_chunksRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_chunksRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_toDecimal(lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_parseBasecaseDigits;
LEAN_EXPORT lean_object* l_Nat_Big_parsePows(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_parsePows___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsRec(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsRec___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsDC(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsDC___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_recheck(uint64_t v_qh_1_, uint64_t v_rh_2_, uint64_t v_vtop_3_, uint64_t v_vsec_4_, uint64_t v_unext_5_){
_start:
{
uint64_t v___x_6_; uint64_t v___y_8_; uint64_t v___y_9_; uint64_t v___y_10_; uint64_t v___y_19_; uint64_t v___y_20_; uint64_t v_lo_27_; uint64_t v___y_29_; uint64_t v___y_30_; uint64_t v_hi_36_; uint64_t v___y_38_; uint8_t v___x_42_; 
v___x_6_ = 0ULL;
v_lo_27_ = lean_uint64_mul(v_qh_1_, v_vsec_4_);
v_hi_36_ = lean_uint64_mul_hi(v_qh_1_, v_vsec_4_);
v___x_42_ = lean_uint64_dec_lt(v_lo_27_, v_lo_27_);
if (v___x_42_ == 0)
{
v___y_38_ = v___x_6_;
goto v___jp_37_;
}
else
{
uint64_t v___x_43_; 
v___x_43_ = 1ULL;
v___y_38_ = v___x_43_;
goto v___jp_37_;
}
v___jp_7_:
{
uint64_t v___x_11_; uint8_t v___x_12_; 
v___x_11_ = lean_uint64_add(v___y_9_, v___y_10_);
v___x_12_ = lean_uint64_dec_eq(v___x_11_, v___x_6_);
if (v___x_12_ == 0)
{
uint64_t v___x_13_; uint64_t v___x_14_; 
v___x_13_ = 1ULL;
v___x_14_ = lean_uint64_sub(v_qh_1_, v___x_13_);
return v___x_14_;
}
else
{
uint64_t v___x_15_; uint64_t v___x_16_; 
v___x_15_ = 1ULL;
v___x_16_ = lean_uint64_sub(v_qh_1_, v___x_15_);
v_qh_1_ = v___x_16_;
v_rh_2_ = v___y_8_;
goto _start;
}
}
v___jp_18_:
{
uint8_t v___x_21_; 
v___x_21_ = lean_uint64_dec_lt(v___y_19_, v___y_19_);
if (v___x_21_ == 0)
{
v___y_8_ = v___y_19_;
v___y_9_ = v___y_20_;
v___y_10_ = v___x_6_;
goto v___jp_7_;
}
else
{
uint64_t v___x_22_; 
v___x_22_ = 1ULL;
v___y_8_ = v___y_19_;
v___y_9_ = v___y_20_;
v___y_10_ = v___x_22_;
goto v___jp_7_;
}
}
v___jp_23_:
{
uint64_t v_s_24_; uint8_t v___x_25_; 
v_s_24_ = lean_uint64_add(v_rh_2_, v_vtop_3_);
v___x_25_ = lean_uint64_dec_lt(v_s_24_, v_rh_2_);
if (v___x_25_ == 0)
{
v___y_19_ = v_s_24_;
v___y_20_ = v___x_6_;
goto v___jp_18_;
}
else
{
uint64_t v___x_26_; 
v___x_26_ = 1ULL;
v___y_19_ = v_s_24_;
v___y_20_ = v___x_26_;
goto v___jp_18_;
}
}
v___jp_28_:
{
uint8_t v___x_31_; 
v___x_31_ = lean_uint64_dec_eq(v_qh_1_, v___x_6_);
if (v___x_31_ == 0)
{
uint64_t v___x_32_; uint8_t v___x_33_; 
v___x_32_ = lean_uint64_add(v___y_29_, v___y_30_);
v___x_33_ = lean_uint64_dec_lt(v_rh_2_, v___x_32_);
if (v___x_33_ == 0)
{
uint8_t v___x_34_; 
v___x_34_ = lean_uint64_dec_eq(v_rh_2_, v___x_32_);
if (v___x_34_ == 0)
{
return v_qh_1_;
}
else
{
uint8_t v___x_35_; 
v___x_35_ = lean_uint64_dec_lt(v_unext_5_, v_lo_27_);
if (v___x_35_ == 0)
{
return v_qh_1_;
}
else
{
goto v___jp_23_;
}
}
}
else
{
goto v___jp_23_;
}
}
else
{
return v_qh_1_;
}
}
v___jp_37_:
{
uint64_t v_h1_39_; uint8_t v___x_40_; 
v_h1_39_ = lean_uint64_add(v_hi_36_, v___y_38_);
v___x_40_ = lean_uint64_dec_lt(v_lo_27_, v_lo_27_);
if (v___x_40_ == 0)
{
v___y_29_ = v_h1_39_;
v___y_30_ = v___x_6_;
goto v___jp_28_;
}
else
{
uint64_t v___x_41_; 
v___x_41_ = 1ULL;
v___y_29_ = v_h1_39_;
v___y_30_ = v___x_41_;
goto v___jp_28_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_recheck___boxed(lean_object* v_qh_44_, lean_object* v_rh_45_, lean_object* v_vtop_46_, lean_object* v_vsec_47_, lean_object* v_unext_48_){
_start:
{
uint64_t v_qh_boxed_49_; uint64_t v_rh_boxed_50_; uint64_t v_vtop_boxed_51_; uint64_t v_vsec_boxed_52_; uint64_t v_unext_boxed_53_; uint64_t v_res_54_; lean_object* v_r_55_; 
v_qh_boxed_49_ = lean_unbox_uint64(v_qh_44_);
lean_dec_ref(v_qh_44_);
v_rh_boxed_50_ = lean_unbox_uint64(v_rh_45_);
lean_dec_ref(v_rh_45_);
v_vtop_boxed_51_ = lean_unbox_uint64(v_vtop_46_);
lean_dec_ref(v_vtop_46_);
v_vsec_boxed_52_ = lean_unbox_uint64(v_vsec_47_);
lean_dec_ref(v_vsec_47_);
v_unext_boxed_53_ = lean_unbox_uint64(v_unext_48_);
lean_dec_ref(v_unext_48_);
v_res_54_ = l_Nat_Big_recheck(v_qh_boxed_49_, v_rh_boxed_50_, v_vtop_boxed_51_, v_vsec_boxed_52_, v_unext_boxed_53_);
v_r_55_ = lean_box_uint64(v_res_54_);
return v_r_55_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_trial(uint64_t v_uh_56_, uint64_t v_ul_57_, uint64_t v_u2_58_, uint64_t v_vtop_59_, uint64_t v_vsec_60_){
_start:
{
uint8_t v___x_61_; 
v___x_61_ = lean_uint64_dec_lt(v_uh_56_, v_vtop_59_);
if (v___x_61_ == 0)
{
uint64_t v___x_62_; uint64_t v_s_63_; uint64_t v___y_65_; uint64_t v___y_66_; uint64_t v___y_73_; uint8_t v___x_76_; 
v___x_62_ = 0ULL;
v_s_63_ = lean_uint64_add(v_ul_57_, v_vtop_59_);
v___x_76_ = lean_uint64_dec_lt(v_s_63_, v_ul_57_);
if (v___x_76_ == 0)
{
v___y_73_ = v___x_62_;
goto v___jp_72_;
}
else
{
uint64_t v___x_77_; 
v___x_77_ = 1ULL;
v___y_73_ = v___x_77_;
goto v___jp_72_;
}
v___jp_64_:
{
uint64_t v___x_67_; uint8_t v___x_68_; 
v___x_67_ = lean_uint64_add(v___y_65_, v___y_66_);
v___x_68_ = lean_uint64_dec_eq(v___x_67_, v___x_62_);
if (v___x_68_ == 0)
{
uint64_t v___x_69_; 
v___x_69_ = 18446744073709551615ULL;
return v___x_69_;
}
else
{
uint64_t v___x_70_; uint64_t v___x_71_; 
v___x_70_ = 18446744073709551615ULL;
v___x_71_ = l_Nat_Big_recheck(v___x_70_, v_s_63_, v_vtop_59_, v_vsec_60_, v_u2_58_);
return v___x_71_;
}
}
v___jp_72_:
{
uint8_t v___x_74_; 
v___x_74_ = lean_uint64_dec_lt(v_s_63_, v_s_63_);
if (v___x_74_ == 0)
{
v___y_65_ = v___y_73_;
v___y_66_ = v___x_62_;
goto v___jp_64_;
}
else
{
uint64_t v___x_75_; 
v___x_75_ = 1ULL;
v___y_65_ = v___y_73_;
v___y_66_ = v___x_75_;
goto v___jp_64_;
}
}
}
else
{
uint64_t v_q_78_; uint64_t v___x_79_; uint64_t v___x_80_; uint64_t v___x_81_; 
v_q_78_ = lean_uint64_div_wide(v_uh_56_, v_ul_57_, v_vtop_59_);
v___x_79_ = lean_uint64_mul(v_q_78_, v_vtop_59_);
v___x_80_ = lean_uint64_sub(v_ul_57_, v___x_79_);
v___x_81_ = l_Nat_Big_recheck(v_q_78_, v___x_80_, v_vtop_59_, v_vsec_60_, v_u2_58_);
return v___x_81_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_trial___boxed(lean_object* v_uh_82_, lean_object* v_ul_83_, lean_object* v_u2_84_, lean_object* v_vtop_85_, lean_object* v_vsec_86_){
_start:
{
uint64_t v_uh_boxed_87_; uint64_t v_ul_boxed_88_; uint64_t v_u2_boxed_89_; uint64_t v_vtop_boxed_90_; uint64_t v_vsec_boxed_91_; uint64_t v_res_92_; lean_object* v_r_93_; 
v_uh_boxed_87_ = lean_unbox_uint64(v_uh_82_);
lean_dec_ref(v_uh_82_);
v_ul_boxed_88_ = lean_unbox_uint64(v_ul_83_);
lean_dec_ref(v_ul_83_);
v_u2_boxed_89_ = lean_unbox_uint64(v_u2_84_);
lean_dec_ref(v_u2_84_);
v_vtop_boxed_90_ = lean_unbox_uint64(v_vtop_85_);
lean_dec_ref(v_vtop_85_);
v_vsec_boxed_91_ = lean_unbox_uint64(v_vsec_86_);
lean_dec_ref(v_vsec_86_);
v_res_92_ = l_Nat_Big_trial(v_uh_boxed_87_, v_ul_boxed_88_, v_u2_boxed_89_, v_vtop_boxed_90_, v_vsec_boxed_91_);
v_r_93_ = lean_box_uint64(v_res_92_);
return v_r_93_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___redArg(uint64_t v_q_94_, lean_object* v_v_95_, size_t v_n_96_, size_t v_i_97_, uint64_t v_k_98_, lean_object* v_ms_99_){
_start:
{
uint8_t v___x_100_; 
v___x_100_ = lean_usize_dec_lt(v_i_97_, v_n_96_);
if (v___x_100_ == 0)
{
size_t v___x_101_; size_t v___x_102_; lean_object* v___x_103_; 
v___x_101_ = ((size_t)3ULL);
v___x_102_ = lean_usize_shift_left(v_n_96_, v___x_101_);
v___x_103_ = lean_byte_array_uset_uint64_le(v_ms_99_, v___x_102_, v_k_98_);
return v___x_103_;
}
else
{
size_t v___x_104_; size_t v___x_105_; uint64_t v___y_107_; uint64_t v___y_108_; uint64_t v___y_109_; uint64_t v___x_115_; uint64_t v_lo_116_; uint64_t v_hi_117_; uint64_t v___y_119_; uint8_t v___x_125_; 
v___x_104_ = ((size_t)3ULL);
v___x_105_ = lean_usize_shift_left(v_i_97_, v___x_104_);
v___x_115_ = lean_byte_array_uget_uint64_le(v_v_95_, v___x_105_);
v_lo_116_ = lean_uint64_mul(v_q_94_, v___x_115_);
v_hi_117_ = lean_uint64_mul_hi(v_q_94_, v___x_115_);
v___x_125_ = lean_uint64_dec_lt(v_lo_116_, v_lo_116_);
if (v___x_125_ == 0)
{
uint64_t v___x_126_; 
v___x_126_ = 0ULL;
v___y_119_ = v___x_126_;
goto v___jp_118_;
}
else
{
uint64_t v___x_127_; 
v___x_127_ = 1ULL;
v___y_119_ = v___x_127_;
goto v___jp_118_;
}
v___jp_106_:
{
uint64_t v___x_110_; size_t v___x_111_; size_t v___x_112_; lean_object* v___x_113_; 
v___x_110_ = lean_uint64_add(v___y_107_, v___y_109_);
v___x_111_ = ((size_t)1ULL);
v___x_112_ = lean_usize_add(v_i_97_, v___x_111_);
v___x_113_ = lean_byte_array_uset_uint64_le(v_ms_99_, v___x_105_, v___y_108_);
v_i_97_ = v___x_112_;
v_k_98_ = v___x_110_;
v_ms_99_ = v___x_113_;
goto _start;
}
v___jp_118_:
{
uint64_t v_h1_120_; uint64_t v_l2_121_; uint8_t v___x_122_; 
v_h1_120_ = lean_uint64_add(v_hi_117_, v___y_119_);
v_l2_121_ = lean_uint64_add(v_lo_116_, v_k_98_);
v___x_122_ = lean_uint64_dec_lt(v_l2_121_, v_lo_116_);
if (v___x_122_ == 0)
{
uint64_t v___x_123_; 
v___x_123_ = 0ULL;
v___y_107_ = v_h1_120_;
v___y_108_ = v_l2_121_;
v___y_109_ = v___x_123_;
goto v___jp_106_;
}
else
{
uint64_t v___x_124_; 
v___x_124_ = 1ULL;
v___y_107_ = v_h1_120_;
v___y_108_ = v_l2_121_;
v___y_109_ = v___x_124_;
goto v___jp_106_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___redArg___boxed(lean_object* v_q_128_, lean_object* v_v_129_, lean_object* v_n_130_, lean_object* v_i_131_, lean_object* v_k_132_, lean_object* v_ms_133_){
_start:
{
uint64_t v_q_boxed_134_; size_t v_n_boxed_135_; size_t v_i_boxed_136_; uint64_t v_k_boxed_137_; lean_object* v_res_138_; 
v_q_boxed_134_ = lean_unbox_uint64(v_q_128_);
lean_dec_ref(v_q_128_);
v_n_boxed_135_ = lean_unbox_usize(v_n_130_);
lean_dec(v_n_130_);
v_i_boxed_136_ = lean_unbox_usize(v_i_131_);
lean_dec(v_i_131_);
v_k_boxed_137_ = lean_unbox_uint64(v_k_132_);
lean_dec_ref(v_k_132_);
v_res_138_ = l_Nat_Big_mul1Loop___redArg(v_q_boxed_134_, v_v_129_, v_n_boxed_135_, v_i_boxed_136_, v_k_boxed_137_, v_ms_133_);
lean_dec_ref(v_v_129_);
return v_res_138_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop(uint64_t v_q_139_, lean_object* v_v_140_, size_t v_n_141_, lean_object* v_hn_142_, size_t v_i_143_, uint64_t v_k_144_, lean_object* v_ms_145_, lean_object* v_hms_146_, lean_object* v___hi_147_){
_start:
{
lean_object* v___x_148_; 
v___x_148_ = l_Nat_Big_mul1Loop___redArg(v_q_139_, v_v_140_, v_n_141_, v_i_143_, v_k_144_, v_ms_145_);
return v___x_148_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___boxed(lean_object* v_q_149_, lean_object* v_v_150_, lean_object* v_n_151_, lean_object* v_hn_152_, lean_object* v_i_153_, lean_object* v_k_154_, lean_object* v_ms_155_, lean_object* v_hms_156_, lean_object* v___hi_157_){
_start:
{
uint64_t v_q_boxed_158_; size_t v_n_boxed_159_; size_t v_i_boxed_160_; uint64_t v_k_boxed_161_; lean_object* v_res_162_; 
v_q_boxed_158_ = lean_unbox_uint64(v_q_149_);
lean_dec_ref(v_q_149_);
v_n_boxed_159_ = lean_unbox_usize(v_n_151_);
lean_dec(v_n_151_);
v_i_boxed_160_ = lean_unbox_usize(v_i_153_);
lean_dec(v_i_153_);
v_k_boxed_161_ = lean_unbox_uint64(v_k_154_);
lean_dec_ref(v_k_154_);
v_res_162_ = l_Nat_Big_mul1Loop(v_q_boxed_158_, v_v_150_, v_n_boxed_159_, v_hn_152_, v_i_boxed_160_, v_k_boxed_161_, v_ms_155_, v_hms_156_, v___hi_157_);
lean_dec_ref(v_v_150_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___redArg(lean_object* v_b_163_, size_t v_len_164_, size_t v_off_165_, size_t v_i_166_, uint64_t v_k_167_, lean_object* v_u_168_){
_start:
{
uint8_t v___x_169_; 
v___x_169_ = lean_usize_dec_lt(v_i_166_, v_len_164_);
if (v___x_169_ == 0)
{
return v_u_168_;
}
else
{
size_t v___x_170_; size_t v___x_171_; size_t v___x_172_; uint64_t v___x_173_; size_t v___x_174_; uint64_t v___x_175_; uint64_t v_d_176_; uint64_t v___x_177_; uint64_t v___y_179_; uint64_t v___y_180_; uint64_t v___y_187_; uint8_t v___x_191_; 
v___x_170_ = lean_usize_add(v_off_165_, v_i_166_);
v___x_171_ = ((size_t)3ULL);
v___x_172_ = lean_usize_shift_left(v___x_170_, v___x_171_);
v___x_173_ = lean_byte_array_uget_uint64_le(v_u_168_, v___x_172_);
v___x_174_ = lean_usize_shift_left(v_i_166_, v___x_171_);
v___x_175_ = lean_byte_array_uget_uint64_le(v_b_163_, v___x_174_);
v_d_176_ = lean_uint64_sub(v___x_173_, v___x_175_);
v___x_177_ = lean_uint64_sub(v_d_176_, v_k_167_);
v___x_191_ = lean_uint64_dec_lt(v___x_173_, v___x_175_);
if (v___x_191_ == 0)
{
uint64_t v___x_192_; 
v___x_192_ = 0ULL;
v___y_187_ = v___x_192_;
goto v___jp_186_;
}
else
{
uint64_t v___x_193_; 
v___x_193_ = 1ULL;
v___y_187_ = v___x_193_;
goto v___jp_186_;
}
v___jp_178_:
{
uint64_t v___x_181_; size_t v___x_182_; size_t v___x_183_; lean_object* v___x_184_; 
v___x_181_ = lean_uint64_add(v___y_179_, v___y_180_);
v___x_182_ = ((size_t)1ULL);
v___x_183_ = lean_usize_add(v_i_166_, v___x_182_);
v___x_184_ = lean_byte_array_uset_uint64_le(v_u_168_, v___x_172_, v___x_177_);
v_i_166_ = v___x_183_;
v_k_167_ = v___x_181_;
v_u_168_ = v___x_184_;
goto _start;
}
v___jp_186_:
{
uint8_t v___x_188_; 
v___x_188_ = lean_uint64_dec_lt(v_d_176_, v_k_167_);
if (v___x_188_ == 0)
{
uint64_t v___x_189_; 
v___x_189_ = 0ULL;
v___y_179_ = v___y_187_;
v___y_180_ = v___x_189_;
goto v___jp_178_;
}
else
{
uint64_t v___x_190_; 
v___x_190_ = 1ULL;
v___y_179_ = v___y_187_;
v___y_180_ = v___x_190_;
goto v___jp_178_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___redArg___boxed(lean_object* v_b_194_, lean_object* v_len_195_, lean_object* v_off_196_, lean_object* v_i_197_, lean_object* v_k_198_, lean_object* v_u_199_){
_start:
{
size_t v_len_boxed_200_; size_t v_off_boxed_201_; size_t v_i_boxed_202_; uint64_t v_k_boxed_203_; lean_object* v_res_204_; 
v_len_boxed_200_ = lean_unbox_usize(v_len_195_);
lean_dec(v_len_195_);
v_off_boxed_201_ = lean_unbox_usize(v_off_196_);
lean_dec(v_off_196_);
v_i_boxed_202_ = lean_unbox_usize(v_i_197_);
lean_dec(v_i_197_);
v_k_boxed_203_ = lean_unbox_uint64(v_k_198_);
lean_dec_ref(v_k_198_);
v_res_204_ = l_Nat_Big_subInPlace___redArg(v_b_194_, v_len_boxed_200_, v_off_boxed_201_, v_i_boxed_202_, v_k_boxed_203_, v_u_199_);
lean_dec_ref(v_b_194_);
return v_res_204_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace(lean_object* v_b_205_, size_t v_len_206_, size_t v_off_207_, lean_object* v_hb_208_, size_t v_i_209_, uint64_t v_k_210_, lean_object* v_u_211_, lean_object* v_hu_212_, lean_object* v___hi_213_){
_start:
{
lean_object* v___x_214_; 
v___x_214_ = l_Nat_Big_subInPlace___redArg(v_b_205_, v_len_206_, v_off_207_, v_i_209_, v_k_210_, v_u_211_);
return v___x_214_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___boxed(lean_object* v_b_215_, lean_object* v_len_216_, lean_object* v_off_217_, lean_object* v_hb_218_, lean_object* v_i_219_, lean_object* v_k_220_, lean_object* v_u_221_, lean_object* v_hu_222_, lean_object* v___hi_223_){
_start:
{
size_t v_len_boxed_224_; size_t v_off_boxed_225_; size_t v_i_boxed_226_; uint64_t v_k_boxed_227_; lean_object* v_res_228_; 
v_len_boxed_224_ = lean_unbox_usize(v_len_216_);
lean_dec(v_len_216_);
v_off_boxed_225_ = lean_unbox_usize(v_off_217_);
lean_dec(v_off_217_);
v_i_boxed_226_ = lean_unbox_usize(v_i_219_);
lean_dec(v_i_219_);
v_k_boxed_227_ = lean_unbox_uint64(v_k_220_);
lean_dec_ref(v_k_220_);
v_res_228_ = l_Nat_Big_subInPlace(v_b_215_, v_len_boxed_224_, v_off_boxed_225_, v_hb_218_, v_i_boxed_226_, v_k_boxed_227_, v_u_221_, v_hu_222_, v___hi_223_);
lean_dec_ref(v_b_215_);
return v_res_228_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___redArg(lean_object* v_v_229_, size_t v_len_230_, size_t v_off_231_, size_t v_i_232_, uint64_t v_k_233_, lean_object* v_u_234_){
_start:
{
size_t v___y_236_; uint64_t v___y_237_; uint64_t v___y_238_; uint64_t v___y_239_; size_t v___y_246_; uint64_t v___y_247_; uint64_t v___y_248_; uint64_t v___y_249_; uint64_t v___y_254_; uint8_t v___x_264_; 
v___x_264_ = lean_usize_dec_lt(v_i_232_, v_len_230_);
if (v___x_264_ == 0)
{
return v_u_234_;
}
else
{
size_t v___x_265_; size_t v___x_266_; size_t v___x_267_; uint8_t v___x_268_; 
v___x_265_ = lean_sarray_size(v_v_229_);
v___x_266_ = ((size_t)3ULL);
v___x_267_ = lean_usize_shift_right(v___x_265_, v___x_266_);
v___x_268_ = lean_usize_dec_lt(v_i_232_, v___x_267_);
if (v___x_268_ == 0)
{
uint64_t v___x_269_; 
v___x_269_ = 0ULL;
v___y_254_ = v___x_269_;
goto v___jp_253_;
}
else
{
size_t v___x_270_; uint64_t v___x_271_; 
v___x_270_ = lean_usize_shift_left(v_i_232_, v___x_266_);
v___x_271_ = lean_byte_array_uget_uint64_le(v_v_229_, v___x_270_);
v___y_254_ = v___x_271_;
goto v___jp_253_;
}
}
v___jp_235_:
{
uint64_t v___x_240_; size_t v___x_241_; size_t v___x_242_; lean_object* v___x_243_; 
v___x_240_ = lean_uint64_add(v___y_237_, v___y_239_);
v___x_241_ = ((size_t)1ULL);
v___x_242_ = lean_usize_add(v_i_232_, v___x_241_);
v___x_243_ = lean_byte_array_uset_uint64_le(v_u_234_, v___y_236_, v___y_238_);
v_i_232_ = v___x_242_;
v_k_233_ = v___x_240_;
v_u_234_ = v___x_243_;
goto _start;
}
v___jp_245_:
{
uint8_t v___x_250_; 
v___x_250_ = lean_uint64_dec_lt(v___y_248_, v___y_247_);
if (v___x_250_ == 0)
{
uint64_t v___x_251_; 
v___x_251_ = 0ULL;
v___y_236_ = v___y_246_;
v___y_237_ = v___y_249_;
v___y_238_ = v___y_248_;
v___y_239_ = v___x_251_;
goto v___jp_235_;
}
else
{
uint64_t v___x_252_; 
v___x_252_ = 1ULL;
v___y_236_ = v___y_246_;
v___y_237_ = v___y_249_;
v___y_238_ = v___y_248_;
v___y_239_ = v___x_252_;
goto v___jp_235_;
}
}
v___jp_253_:
{
size_t v___x_255_; size_t v___x_256_; size_t v___x_257_; uint64_t v___x_258_; uint64_t v_s_259_; uint64_t v_t_260_; uint8_t v___x_261_; 
v___x_255_ = lean_usize_add(v_off_231_, v_i_232_);
v___x_256_ = ((size_t)3ULL);
v___x_257_ = lean_usize_shift_left(v___x_255_, v___x_256_);
v___x_258_ = lean_byte_array_uget_uint64_le(v_u_234_, v___x_257_);
v_s_259_ = lean_uint64_add(v___y_254_, v___x_258_);
v_t_260_ = lean_uint64_add(v_s_259_, v_k_233_);
v___x_261_ = lean_uint64_dec_lt(v_s_259_, v___y_254_);
if (v___x_261_ == 0)
{
uint64_t v___x_262_; 
v___x_262_ = 0ULL;
v___y_246_ = v___x_257_;
v___y_247_ = v_s_259_;
v___y_248_ = v_t_260_;
v___y_249_ = v___x_262_;
goto v___jp_245_;
}
else
{
uint64_t v___x_263_; 
v___x_263_ = 1ULL;
v___y_246_ = v___x_257_;
v___y_247_ = v_s_259_;
v___y_248_ = v_t_260_;
v___y_249_ = v___x_263_;
goto v___jp_245_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___redArg___boxed(lean_object* v_v_272_, lean_object* v_len_273_, lean_object* v_off_274_, lean_object* v_i_275_, lean_object* v_k_276_, lean_object* v_u_277_){
_start:
{
size_t v_len_boxed_278_; size_t v_off_boxed_279_; size_t v_i_boxed_280_; uint64_t v_k_boxed_281_; lean_object* v_res_282_; 
v_len_boxed_278_ = lean_unbox_usize(v_len_273_);
lean_dec(v_len_273_);
v_off_boxed_279_ = lean_unbox_usize(v_off_274_);
lean_dec(v_off_274_);
v_i_boxed_280_ = lean_unbox_usize(v_i_275_);
lean_dec(v_i_275_);
v_k_boxed_281_ = lean_unbox_uint64(v_k_276_);
lean_dec_ref(v_k_276_);
v_res_282_ = l_Nat_Big_addInPlace___redArg(v_v_272_, v_len_boxed_278_, v_off_boxed_279_, v_i_boxed_280_, v_k_boxed_281_, v_u_277_);
lean_dec_ref(v_v_272_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace(lean_object* v_v_283_, size_t v_len_284_, size_t v_off_285_, size_t v_i_286_, uint64_t v_k_287_, lean_object* v_u_288_, lean_object* v_hu_289_, lean_object* v___hi_290_){
_start:
{
lean_object* v___x_291_; 
v___x_291_ = l_Nat_Big_addInPlace___redArg(v_v_283_, v_len_284_, v_off_285_, v_i_286_, v_k_287_, v_u_288_);
return v___x_291_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___boxed(lean_object* v_v_292_, lean_object* v_len_293_, lean_object* v_off_294_, lean_object* v_i_295_, lean_object* v_k_296_, lean_object* v_u_297_, lean_object* v_hu_298_, lean_object* v___hi_299_){
_start:
{
size_t v_len_boxed_300_; size_t v_off_boxed_301_; size_t v_i_boxed_302_; uint64_t v_k_boxed_303_; lean_object* v_res_304_; 
v_len_boxed_300_ = lean_unbox_usize(v_len_293_);
lean_dec(v_len_293_);
v_off_boxed_301_ = lean_unbox_usize(v_off_294_);
lean_dec(v_off_294_);
v_i_boxed_302_ = lean_unbox_usize(v_i_295_);
lean_dec(v_i_295_);
v_k_boxed_303_ = lean_unbox_uint64(v_k_296_);
lean_dec_ref(v_k_296_);
v_res_304_ = l_Nat_Big_addInPlace(v_v_292_, v_len_boxed_300_, v_off_boxed_301_, v_i_boxed_302_, v_k_boxed_303_, v_u_297_, v_hu_298_, v___hi_299_);
lean_dec_ref(v_v_292_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___redArg(lean_object* v_v_305_, size_t v_n_306_, uint64_t v_vtop_307_, uint64_t v_vsec_308_, size_t v_j1_309_, lean_object* v_q_310_, lean_object* v_u_311_, lean_object* v_ms_312_){
_start:
{
size_t v___x_313_; uint8_t v___x_314_; 
v___x_313_ = ((size_t)0ULL);
v___x_314_ = lean_usize_dec_eq(v_j1_309_, v___x_313_);
if (v___x_314_ == 0)
{
size_t v___x_315_; size_t v_j_316_; size_t v___x_317_; uint64_t v___y_319_; size_t v___x_337_; size_t v___x_338_; uint64_t v___x_339_; size_t v___x_340_; size_t v___x_341_; uint64_t v___x_342_; size_t v___x_343_; size_t v___x_344_; size_t v___x_345_; uint64_t v___x_346_; uint8_t v___x_347_; 
v___x_315_ = ((size_t)1ULL);
v_j_316_ = lean_usize_sub(v_j1_309_, v___x_315_);
v___x_317_ = lean_usize_add(v_j_316_, v_n_306_);
v___x_337_ = ((size_t)3ULL);
v___x_338_ = lean_usize_shift_left(v___x_317_, v___x_337_);
v___x_339_ = lean_byte_array_uget_uint64_le(v_u_311_, v___x_338_);
v___x_340_ = lean_usize_sub(v___x_317_, v___x_315_);
v___x_341_ = lean_usize_shift_left(v___x_340_, v___x_337_);
v___x_342_ = lean_byte_array_uget_uint64_le(v_u_311_, v___x_341_);
v___x_343_ = ((size_t)2ULL);
v___x_344_ = lean_usize_sub(v___x_317_, v___x_343_);
v___x_345_ = lean_usize_shift_left(v___x_344_, v___x_337_);
v___x_346_ = lean_byte_array_uget_uint64_le(v_u_311_, v___x_345_);
v___x_347_ = lean_uint64_dec_lt(v___x_339_, v_vtop_307_);
if (v___x_347_ == 0)
{
uint64_t v___x_348_; uint64_t v_s_349_; uint64_t v___y_351_; uint64_t v___y_352_; uint64_t v___y_359_; uint8_t v___x_362_; 
v___x_348_ = 0ULL;
v_s_349_ = lean_uint64_add(v___x_342_, v_vtop_307_);
v___x_362_ = lean_uint64_dec_lt(v_s_349_, v___x_342_);
if (v___x_362_ == 0)
{
v___y_359_ = v___x_348_;
goto v___jp_358_;
}
else
{
uint64_t v___x_363_; 
v___x_363_ = 1ULL;
v___y_359_ = v___x_363_;
goto v___jp_358_;
}
v___jp_350_:
{
uint64_t v___x_353_; uint8_t v___x_354_; 
v___x_353_ = lean_uint64_add(v___y_351_, v___y_352_);
v___x_354_ = lean_uint64_dec_eq(v___x_353_, v___x_348_);
if (v___x_354_ == 0)
{
uint64_t v___x_355_; 
v___x_355_ = 18446744073709551615ULL;
v___y_319_ = v___x_355_;
goto v___jp_318_;
}
else
{
uint64_t v___x_356_; uint64_t v___x_357_; 
v___x_356_ = 18446744073709551615ULL;
v___x_357_ = l_Nat_Big_recheck(v___x_356_, v_s_349_, v_vtop_307_, v_vsec_308_, v___x_346_);
v___y_319_ = v___x_357_;
goto v___jp_318_;
}
}
v___jp_358_:
{
uint8_t v___x_360_; 
v___x_360_ = lean_uint64_dec_lt(v_s_349_, v_s_349_);
if (v___x_360_ == 0)
{
v___y_351_ = v___y_359_;
v___y_352_ = v___x_348_;
goto v___jp_350_;
}
else
{
uint64_t v___x_361_; 
v___x_361_ = 1ULL;
v___y_351_ = v___y_359_;
v___y_352_ = v___x_361_;
goto v___jp_350_;
}
}
}
else
{
uint64_t v_q_364_; uint64_t v___x_365_; uint64_t v___x_366_; uint64_t v___x_367_; 
v_q_364_ = lean_uint64_div_wide(v___x_339_, v___x_342_, v_vtop_307_);
v___x_365_ = lean_uint64_mul(v_q_364_, v_vtop_307_);
v___x_366_ = lean_uint64_sub(v___x_342_, v___x_365_);
v___x_367_ = l_Nat_Big_recheck(v_q_364_, v___x_366_, v_vtop_307_, v_vsec_308_, v___x_346_);
v___y_319_ = v___x_367_;
goto v___jp_318_;
}
v___jp_318_:
{
uint64_t v___x_320_; lean_object* v_ms1_321_; size_t v___x_322_; lean_object* v_u1_323_; size_t v___x_324_; size_t v___x_325_; uint64_t v___x_326_; uint8_t v___x_327_; 
v___x_320_ = 0ULL;
v_ms1_321_ = l_Nat_Big_mul1Loop___redArg(v___y_319_, v_v_305_, v_n_306_, v___x_313_, v___x_320_, v_ms_312_);
v___x_322_ = lean_usize_add(v_n_306_, v___x_315_);
v_u1_323_ = l_Nat_Big_subInPlace___redArg(v_ms1_321_, v___x_322_, v_j_316_, v___x_313_, v___x_320_, v_u_311_);
v___x_324_ = ((size_t)3ULL);
v___x_325_ = lean_usize_shift_left(v___x_317_, v___x_324_);
v___x_326_ = lean_byte_array_uget_uint64_le(v_u1_323_, v___x_325_);
v___x_327_ = lean_uint64_dec_eq(v___x_326_, v___x_320_);
if (v___x_327_ == 0)
{
uint64_t v___x_328_; uint64_t v___x_329_; size_t v___x_330_; lean_object* v___x_331_; lean_object* v___x_332_; 
v___x_328_ = 1ULL;
v___x_329_ = lean_uint64_sub(v___y_319_, v___x_328_);
v___x_330_ = lean_usize_shift_left(v_j_316_, v___x_324_);
v___x_331_ = lean_byte_array_uset_uint64_le(v_q_310_, v___x_330_, v___x_329_);
v___x_332_ = l_Nat_Big_addInPlace___redArg(v_v_305_, v___x_322_, v_j_316_, v___x_313_, v___x_320_, v_u1_323_);
v_j1_309_ = v_j_316_;
v_q_310_ = v___x_331_;
v_u_311_ = v___x_332_;
v_ms_312_ = v_ms1_321_;
goto _start;
}
else
{
size_t v___x_334_; lean_object* v___x_335_; 
v___x_334_ = lean_usize_shift_left(v_j_316_, v___x_324_);
v___x_335_ = lean_byte_array_uset_uint64_le(v_q_310_, v___x_334_, v___y_319_);
v_j1_309_ = v_j_316_;
v_q_310_ = v___x_335_;
v_u_311_ = v_u1_323_;
v_ms_312_ = v_ms1_321_;
goto _start;
}
}
}
else
{
lean_object* v___x_368_; 
lean_dec_ref(v_ms_312_);
v___x_368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_368_, 0, v_q_310_);
lean_ctor_set(v___x_368_, 1, v_u_311_);
return v___x_368_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___redArg___boxed(lean_object* v_v_369_, lean_object* v_n_370_, lean_object* v_vtop_371_, lean_object* v_vsec_372_, lean_object* v_j1_373_, lean_object* v_q_374_, lean_object* v_u_375_, lean_object* v_ms_376_){
_start:
{
size_t v_n_boxed_377_; uint64_t v_vtop_boxed_378_; uint64_t v_vsec_boxed_379_; size_t v_j1_boxed_380_; lean_object* v_res_381_; 
v_n_boxed_377_ = lean_unbox_usize(v_n_370_);
lean_dec(v_n_370_);
v_vtop_boxed_378_ = lean_unbox_uint64(v_vtop_371_);
lean_dec_ref(v_vtop_371_);
v_vsec_boxed_379_ = lean_unbox_uint64(v_vsec_372_);
lean_dec_ref(v_vsec_372_);
v_j1_boxed_380_ = lean_unbox_usize(v_j1_373_);
lean_dec(v_j1_373_);
v_res_381_ = l_Nat_Big_divNLoop___redArg(v_v_369_, v_n_boxed_377_, v_vtop_boxed_378_, v_vsec_boxed_379_, v_j1_boxed_380_, v_q_374_, v_u_375_, v_ms_376_);
lean_dec_ref(v_v_369_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop(lean_object* v_v_382_, size_t v_n_383_, lean_object* v_hn2_384_, lean_object* v_hnv_385_, uint64_t v_vtop_386_, uint64_t v_vsec_387_, size_t v_j1_388_, lean_object* v_q_389_, lean_object* v_u_390_, lean_object* v_ms_391_, lean_object* v_hq_392_, lean_object* v_hu_393_, lean_object* v_hms_394_){
_start:
{
lean_object* v___x_395_; 
v___x_395_ = l_Nat_Big_divNLoop___redArg(v_v_382_, v_n_383_, v_vtop_386_, v_vsec_387_, v_j1_388_, v_q_389_, v_u_390_, v_ms_391_);
return v___x_395_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___boxed(lean_object* v_v_396_, lean_object* v_n_397_, lean_object* v_hn2_398_, lean_object* v_hnv_399_, lean_object* v_vtop_400_, lean_object* v_vsec_401_, lean_object* v_j1_402_, lean_object* v_q_403_, lean_object* v_u_404_, lean_object* v_ms_405_, lean_object* v_hq_406_, lean_object* v_hu_407_, lean_object* v_hms_408_){
_start:
{
size_t v_n_boxed_409_; uint64_t v_vtop_boxed_410_; uint64_t v_vsec_boxed_411_; size_t v_j1_boxed_412_; lean_object* v_res_413_; 
v_n_boxed_409_ = lean_unbox_usize(v_n_397_);
lean_dec(v_n_397_);
v_vtop_boxed_410_ = lean_unbox_uint64(v_vtop_400_);
lean_dec_ref(v_vtop_400_);
v_vsec_boxed_411_ = lean_unbox_uint64(v_vsec_401_);
lean_dec_ref(v_vsec_401_);
v_j1_boxed_412_ = lean_unbox_usize(v_j1_402_);
lean_dec(v_j1_402_);
v_res_413_ = l_Nat_Big_divNLoop(v_v_396_, v_n_boxed_409_, v_hn2_398_, v_hnv_399_, v_vtop_boxed_410_, v_vsec_boxed_411_, v_j1_boxed_412_, v_q_403_, v_u_404_, v_ms_405_, v_hq_406_, v_hu_407_, v_hms_408_);
lean_dec_ref(v_v_396_);
return v_res_413_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg(lean_object* v_b_414_, size_t v_lb_415_, uint64_t v_s_416_){
_start:
{
uint64_t v___x_417_; uint8_t v___x_418_; 
v___x_417_ = 0ULL;
v___x_418_ = lean_uint64_dec_eq(v_s_416_, v___x_417_);
if (v___x_418_ == 0)
{
size_t v___x_419_; size_t v___x_420_; size_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; uint8_t v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v___x_419_ = ((size_t)0ULL);
v___x_420_ = ((size_t)1ULL);
v___x_421_ = lean_usize_add(v_lb_415_, v___x_420_);
v___x_422_ = lean_usize_to_nat(v___x_421_);
v___x_423_ = lean_unsigned_to_nat(8u);
v___x_424_ = lean_nat_mul(v___x_422_, v___x_423_);
lean_dec(v___x_422_);
v___x_425_ = lean_unsigned_to_nat(1u);
v___x_426_ = lean_nat_add(v___x_424_, v___x_425_);
v___x_427_ = 0;
v___x_428_ = lean_byte_array_replicate(v___x_426_, v___x_427_);
lean_dec(v___x_426_);
v___x_429_ = lean_byte_array_shrink(v___x_428_, v___x_424_);
lean_dec(v___x_424_);
v___x_430_ = l_Nat_Big_shlLoop___redArg(v_b_414_, v_lb_415_, v___x_419_, v_s_416_, v___x_419_, v___x_417_, v___x_429_);
return v___x_430_;
}
else
{
lean_inc_ref(v_b_414_);
return v_b_414_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg___boxed(lean_object* v_b_431_, lean_object* v_lb_432_, lean_object* v_s_433_){
_start:
{
size_t v_lb_boxed_434_; uint64_t v_s_boxed_435_; lean_object* v_res_436_; 
v_lb_boxed_434_ = lean_unbox_usize(v_lb_432_);
lean_dec(v_lb_432_);
v_s_boxed_435_ = lean_unbox_uint64(v_s_433_);
lean_dec_ref(v_s_433_);
v_res_436_ = l_Nat_Big_shiftDivisor___redArg(v_b_431_, v_lb_boxed_434_, v_s_boxed_435_);
lean_dec_ref(v_b_431_);
return v_res_436_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor(lean_object* v_b_437_, size_t v_lb_438_, lean_object* v_hlb_439_, uint64_t v_s_440_, lean_object* v_h_441_){
_start:
{
uint64_t v___x_442_; uint8_t v___x_443_; 
v___x_442_ = 0ULL;
v___x_443_ = lean_uint64_dec_eq(v_s_440_, v___x_442_);
if (v___x_443_ == 0)
{
size_t v___x_444_; size_t v___x_445_; size_t v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; uint8_t v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_444_ = ((size_t)0ULL);
v___x_445_ = ((size_t)1ULL);
v___x_446_ = lean_usize_add(v_lb_438_, v___x_445_);
v___x_447_ = lean_usize_to_nat(v___x_446_);
v___x_448_ = lean_unsigned_to_nat(8u);
v___x_449_ = lean_nat_mul(v___x_447_, v___x_448_);
lean_dec(v___x_447_);
v___x_450_ = lean_unsigned_to_nat(1u);
v___x_451_ = lean_nat_add(v___x_449_, v___x_450_);
v___x_452_ = 0;
v___x_453_ = lean_byte_array_replicate(v___x_451_, v___x_452_);
lean_dec(v___x_451_);
v___x_454_ = lean_byte_array_shrink(v___x_453_, v___x_449_);
lean_dec(v___x_449_);
v___x_455_ = l_Nat_Big_shlLoop___redArg(v_b_437_, v_lb_438_, v___x_444_, v_s_440_, v___x_444_, v___x_442_, v___x_454_);
return v___x_455_;
}
else
{
lean_inc_ref(v_b_437_);
return v_b_437_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___boxed(lean_object* v_b_456_, lean_object* v_lb_457_, lean_object* v_hlb_458_, lean_object* v_s_459_, lean_object* v_h_460_){
_start:
{
size_t v_lb_boxed_461_; uint64_t v_s_boxed_462_; lean_object* v_res_463_; 
v_lb_boxed_461_ = lean_unbox_usize(v_lb_457_);
lean_dec(v_lb_457_);
v_s_boxed_462_ = lean_unbox_uint64(v_s_459_);
lean_dec_ref(v_s_459_);
v_res_463_ = l_Nat_Big_shiftDivisor(v_b_456_, v_lb_boxed_461_, v_hlb_458_, v_s_boxed_462_, v_h_460_);
lean_dec_ref(v_b_456_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg(lean_object* v_a_464_, size_t v_la_465_, uint64_t v_s_466_){
_start:
{
uint64_t v___x_467_; uint8_t v___x_468_; 
v___x_467_ = 0ULL;
v___x_468_ = lean_uint64_dec_eq(v_s_466_, v___x_467_);
if (v___x_468_ == 0)
{
size_t v___x_469_; size_t v___x_470_; size_t v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_469_ = ((size_t)0ULL);
v___x_470_ = ((size_t)1ULL);
v___x_471_ = lean_usize_add(v_la_465_, v___x_470_);
v___x_472_ = lean_usize_to_nat(v___x_471_);
v___x_473_ = lean_unsigned_to_nat(8u);
v___x_474_ = lean_nat_mul(v___x_472_, v___x_473_);
lean_dec(v___x_472_);
v___x_475_ = lean_unsigned_to_nat(1u);
v___x_476_ = lean_nat_add(v___x_474_, v___x_475_);
v___x_477_ = 0;
v___x_478_ = lean_byte_array_replicate(v___x_476_, v___x_477_);
lean_dec(v___x_476_);
v___x_479_ = lean_byte_array_shrink(v___x_478_, v___x_474_);
lean_dec(v___x_474_);
v___x_480_ = l_Nat_Big_shlLoop___redArg(v_a_464_, v_la_465_, v___x_469_, v_s_466_, v___x_469_, v___x_467_, v___x_479_);
return v___x_480_;
}
else
{
size_t v___x_481_; size_t v___x_482_; size_t v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; 
v___x_481_ = ((size_t)0ULL);
v___x_482_ = ((size_t)1ULL);
v___x_483_ = lean_usize_add(v_la_465_, v___x_482_);
v___x_484_ = lean_usize_to_nat(v___x_483_);
v___x_485_ = lean_unsigned_to_nat(8u);
v___x_486_ = lean_nat_mul(v___x_484_, v___x_485_);
lean_dec(v___x_484_);
v___x_487_ = lean_unsigned_to_nat(1u);
v___x_488_ = lean_nat_add(v___x_486_, v___x_487_);
v___x_489_ = 0;
v___x_490_ = lean_byte_array_replicate(v___x_488_, v___x_489_);
lean_dec(v___x_488_);
v___x_491_ = lean_byte_array_shrink(v___x_490_, v___x_486_);
lean_dec(v___x_486_);
v___x_492_ = l_Nat_Big_copyLoop___redArg(v_a_464_, v_la_465_, v___x_481_, v___x_481_, v___x_491_);
return v___x_492_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg___boxed(lean_object* v_a_493_, lean_object* v_la_494_, lean_object* v_s_495_){
_start:
{
size_t v_la_boxed_496_; uint64_t v_s_boxed_497_; lean_object* v_res_498_; 
v_la_boxed_496_ = lean_unbox_usize(v_la_494_);
lean_dec(v_la_494_);
v_s_boxed_497_ = lean_unbox_uint64(v_s_495_);
lean_dec_ref(v_s_495_);
v_res_498_ = l_Nat_Big_shiftDividend___redArg(v_a_493_, v_la_boxed_496_, v_s_boxed_497_);
lean_dec_ref(v_a_493_);
return v_res_498_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend(lean_object* v_a_499_, size_t v_la_500_, lean_object* v_hla_501_, uint64_t v_s_502_, lean_object* v_h_503_){
_start:
{
uint64_t v___x_504_; uint8_t v___x_505_; 
v___x_504_ = 0ULL;
v___x_505_ = lean_uint64_dec_eq(v_s_502_, v___x_504_);
if (v___x_505_ == 0)
{
size_t v___x_506_; size_t v___x_507_; size_t v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; uint8_t v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; 
v___x_506_ = ((size_t)0ULL);
v___x_507_ = ((size_t)1ULL);
v___x_508_ = lean_usize_add(v_la_500_, v___x_507_);
v___x_509_ = lean_usize_to_nat(v___x_508_);
v___x_510_ = lean_unsigned_to_nat(8u);
v___x_511_ = lean_nat_mul(v___x_509_, v___x_510_);
lean_dec(v___x_509_);
v___x_512_ = lean_unsigned_to_nat(1u);
v___x_513_ = lean_nat_add(v___x_511_, v___x_512_);
v___x_514_ = 0;
v___x_515_ = lean_byte_array_replicate(v___x_513_, v___x_514_);
lean_dec(v___x_513_);
v___x_516_ = lean_byte_array_shrink(v___x_515_, v___x_511_);
lean_dec(v___x_511_);
v___x_517_ = l_Nat_Big_shlLoop___redArg(v_a_499_, v_la_500_, v___x_506_, v_s_502_, v___x_506_, v___x_504_, v___x_516_);
return v___x_517_;
}
else
{
size_t v___x_518_; size_t v___x_519_; size_t v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; lean_object* v___x_525_; uint8_t v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; lean_object* v___x_529_; 
v___x_518_ = ((size_t)0ULL);
v___x_519_ = ((size_t)1ULL);
v___x_520_ = lean_usize_add(v_la_500_, v___x_519_);
v___x_521_ = lean_usize_to_nat(v___x_520_);
v___x_522_ = lean_unsigned_to_nat(8u);
v___x_523_ = lean_nat_mul(v___x_521_, v___x_522_);
lean_dec(v___x_521_);
v___x_524_ = lean_unsigned_to_nat(1u);
v___x_525_ = lean_nat_add(v___x_523_, v___x_524_);
v___x_526_ = 0;
v___x_527_ = lean_byte_array_replicate(v___x_525_, v___x_526_);
lean_dec(v___x_525_);
v___x_528_ = lean_byte_array_shrink(v___x_527_, v___x_523_);
lean_dec(v___x_523_);
v___x_529_ = l_Nat_Big_copyLoop___redArg(v_a_499_, v_la_500_, v___x_518_, v___x_518_, v___x_528_);
return v___x_529_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___boxed(lean_object* v_a_530_, lean_object* v_la_531_, lean_object* v_hla_532_, lean_object* v_s_533_, lean_object* v_h_534_){
_start:
{
size_t v_la_boxed_535_; uint64_t v_s_boxed_536_; lean_object* v_res_537_; 
v_la_boxed_535_ = lean_unbox_usize(v_la_531_);
lean_dec(v_la_531_);
v_s_boxed_536_ = lean_unbox_uint64(v_s_533_);
lean_dec_ref(v_s_533_);
v_res_537_ = l_Nat_Big_shiftDividend(v_a_530_, v_la_boxed_535_, v_hla_532_, v_s_boxed_536_, v_h_534_);
lean_dec_ref(v_a_530_);
return v_res_537_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg(lean_object* v_u_538_, size_t v_lb_539_, uint64_t v_s_540_){
_start:
{
uint64_t v___x_541_; uint8_t v___x_542_; 
v___x_541_ = 0ULL;
v___x_542_ = lean_uint64_dec_eq(v_s_540_, v___x_541_);
if (v___x_542_ == 0)
{
lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; size_t v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; uint8_t v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; 
v___x_543_ = lean_usize_to_nat(v_lb_539_);
v___x_544_ = lean_unsigned_to_nat(8u);
v___x_545_ = lean_nat_mul(v___x_543_, v___x_544_);
lean_dec(v___x_543_);
v___x_546_ = lean_byte_array_shrink(v_u_538_, v___x_545_);
v___x_547_ = ((size_t)0ULL);
v___x_548_ = lean_unsigned_to_nat(1u);
v___x_549_ = lean_nat_add(v___x_545_, v___x_548_);
v___x_550_ = 0;
v___x_551_ = lean_byte_array_replicate(v___x_549_, v___x_550_);
lean_dec(v___x_549_);
v___x_552_ = lean_byte_array_shrink(v___x_551_, v___x_545_);
lean_dec(v___x_545_);
v___x_553_ = l_Nat_Big_shrLoop___redArg(v___x_546_, v___x_547_, v_lb_539_, v_s_540_, v___x_547_, v___x_552_);
lean_dec_ref(v___x_546_);
return v___x_553_;
}
else
{
lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; 
v___x_554_ = lean_usize_to_nat(v_lb_539_);
v___x_555_ = lean_unsigned_to_nat(8u);
v___x_556_ = lean_nat_mul(v___x_554_, v___x_555_);
lean_dec(v___x_554_);
v___x_557_ = lean_byte_array_shrink(v_u_538_, v___x_556_);
lean_dec(v___x_556_);
return v___x_557_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg___boxed(lean_object* v_u_558_, lean_object* v_lb_559_, lean_object* v_s_560_){
_start:
{
size_t v_lb_boxed_561_; uint64_t v_s_boxed_562_; lean_object* v_res_563_; 
v_lb_boxed_561_ = lean_unbox_usize(v_lb_559_);
lean_dec(v_lb_559_);
v_s_boxed_562_ = lean_unbox_uint64(v_s_560_);
lean_dec_ref(v_s_560_);
v_res_563_ = l_Nat_Big_knuthRem___redArg(v_u_558_, v_lb_boxed_561_, v_s_boxed_562_);
return v_res_563_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem(lean_object* v_u_564_, size_t v_lb_565_, lean_object* v_hlb_566_, uint64_t v_s_567_, lean_object* v_h_568_){
_start:
{
uint64_t v___x_569_; uint8_t v___x_570_; 
v___x_569_ = 0ULL;
v___x_570_ = lean_uint64_dec_eq(v_s_567_, v___x_569_);
if (v___x_570_ == 0)
{
lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; size_t v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; uint8_t v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; 
v___x_571_ = lean_usize_to_nat(v_lb_565_);
v___x_572_ = lean_unsigned_to_nat(8u);
v___x_573_ = lean_nat_mul(v___x_571_, v___x_572_);
lean_dec(v___x_571_);
v___x_574_ = lean_byte_array_shrink(v_u_564_, v___x_573_);
v___x_575_ = ((size_t)0ULL);
v___x_576_ = lean_unsigned_to_nat(1u);
v___x_577_ = lean_nat_add(v___x_573_, v___x_576_);
v___x_578_ = 0;
v___x_579_ = lean_byte_array_replicate(v___x_577_, v___x_578_);
lean_dec(v___x_577_);
v___x_580_ = lean_byte_array_shrink(v___x_579_, v___x_573_);
lean_dec(v___x_573_);
v___x_581_ = l_Nat_Big_shrLoop___redArg(v___x_574_, v___x_575_, v_lb_565_, v_s_567_, v___x_575_, v___x_580_);
lean_dec_ref(v___x_574_);
return v___x_581_;
}
else
{
lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; 
v___x_582_ = lean_usize_to_nat(v_lb_565_);
v___x_583_ = lean_unsigned_to_nat(8u);
v___x_584_ = lean_nat_mul(v___x_582_, v___x_583_);
lean_dec(v___x_582_);
v___x_585_ = lean_byte_array_shrink(v_u_564_, v___x_584_);
lean_dec(v___x_584_);
return v___x_585_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___boxed(lean_object* v_u_586_, lean_object* v_lb_587_, lean_object* v_hlb_588_, lean_object* v_s_589_, lean_object* v_h_590_){
_start:
{
size_t v_lb_boxed_591_; uint64_t v_s_boxed_592_; lean_object* v_res_593_; 
v_lb_boxed_591_ = lean_unbox_usize(v_lb_587_);
lean_dec(v_lb_587_);
v_s_boxed_592_ = lean_unbox_uint64(v_s_589_);
lean_dec_ref(v_s_589_);
v_res_593_ = l_Nat_Big_knuthRem(v_u_586_, v_lb_boxed_591_, v_hlb_588_, v_s_boxed_592_, v_h_590_);
return v_res_593_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg(lean_object* v_a_594_, lean_object* v_b_595_, uint64_t v_s_596_, lean_object* v_v_597_, lean_object* v_u_598_){
_start:
{
size_t v___x_599_; size_t v___x_600_; size_t v___x_601_; size_t v___x_602_; size_t v___x_603_; size_t v___x_604_; uint64_t v___x_605_; size_t v___x_606_; size_t v___x_607_; size_t v___x_608_; uint64_t v___x_609_; size_t v___x_610_; size_t v___x_611_; size_t v___x_612_; size_t v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; size_t v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v_p_628_; lean_object* v_fst_629_; lean_object* v_snd_630_; lean_object* v___x_632_; uint8_t v_isShared_633_; uint8_t v_isSharedCheck_664_; 
v___x_599_ = lean_sarray_size(v_b_595_);
v___x_600_ = ((size_t)3ULL);
v___x_601_ = lean_usize_shift_right(v___x_599_, v___x_600_);
v___x_602_ = ((size_t)1ULL);
v___x_603_ = lean_usize_sub(v___x_601_, v___x_602_);
v___x_604_ = lean_usize_shift_left(v___x_603_, v___x_600_);
v___x_605_ = lean_byte_array_uget_uint64_le(v_v_597_, v___x_604_);
v___x_606_ = ((size_t)2ULL);
v___x_607_ = lean_usize_sub(v___x_601_, v___x_606_);
v___x_608_ = lean_usize_shift_left(v___x_607_, v___x_600_);
v___x_609_ = lean_byte_array_uget_uint64_le(v_v_597_, v___x_608_);
v___x_610_ = lean_sarray_size(v_a_594_);
v___x_611_ = lean_usize_shift_right(v___x_610_, v___x_600_);
v___x_612_ = lean_usize_sub(v___x_611_, v___x_601_);
v___x_613_ = lean_usize_add(v___x_612_, v___x_602_);
v___x_614_ = lean_usize_to_nat(v___x_613_);
v___x_615_ = lean_unsigned_to_nat(8u);
v___x_616_ = lean_nat_mul(v___x_614_, v___x_615_);
lean_dec(v___x_614_);
v___x_617_ = lean_unsigned_to_nat(1u);
v___x_618_ = lean_nat_add(v___x_616_, v___x_617_);
v___x_619_ = 0;
v___x_620_ = lean_byte_array_replicate(v___x_618_, v___x_619_);
lean_dec(v___x_618_);
v___x_621_ = lean_byte_array_shrink(v___x_620_, v___x_616_);
lean_dec(v___x_616_);
v___x_622_ = lean_usize_add(v___x_601_, v___x_602_);
v___x_623_ = lean_usize_to_nat(v___x_622_);
v___x_624_ = lean_nat_mul(v___x_623_, v___x_615_);
lean_dec(v___x_623_);
v___x_625_ = lean_nat_add(v___x_624_, v___x_617_);
v___x_626_ = lean_byte_array_replicate(v___x_625_, v___x_619_);
lean_dec(v___x_625_);
v___x_627_ = lean_byte_array_shrink(v___x_626_, v___x_624_);
lean_dec(v___x_624_);
v_p_628_ = l_Nat_Big_divNLoop___redArg(v_v_597_, v___x_601_, v___x_605_, v___x_609_, v___x_613_, v___x_621_, v_u_598_, v___x_627_);
v_fst_629_ = lean_ctor_get(v_p_628_, 0);
v_snd_630_ = lean_ctor_get(v_p_628_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v_p_628_);
if (v_isSharedCheck_664_ == 0)
{
v___x_632_ = v_p_628_;
v_isShared_633_ = v_isSharedCheck_664_;
goto v_resetjp_631_;
}
else
{
lean_inc(v_snd_630_);
lean_inc(v_fst_629_);
lean_dec(v_p_628_);
v___x_632_ = lean_box(0);
v_isShared_633_ = v_isSharedCheck_664_;
goto v_resetjp_631_;
}
v_resetjp_631_:
{
size_t v___x_634_; size_t v___x_635_; size_t v___x_636_; lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; lean_object* v___y_641_; uint64_t v___x_651_; uint8_t v___x_652_; 
v___x_634_ = lean_sarray_size(v_fst_629_);
v___x_635_ = lean_usize_shift_right(v___x_634_, v___x_600_);
v___x_636_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_629_, v___x_635_);
v___x_637_ = lean_usize_to_nat(v___x_636_);
v___x_638_ = lean_nat_mul(v___x_637_, v___x_615_);
lean_dec(v___x_637_);
v___x_639_ = lean_byte_array_shrink(v_fst_629_, v___x_638_);
lean_dec(v___x_638_);
v___x_651_ = 0ULL;
v___x_652_ = lean_uint64_dec_eq(v_s_596_, v___x_651_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; lean_object* v___x_654_; lean_object* v___x_655_; size_t v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_653_ = lean_usize_to_nat(v___x_601_);
v___x_654_ = lean_nat_mul(v___x_653_, v___x_615_);
lean_dec(v___x_653_);
v___x_655_ = lean_byte_array_shrink(v_snd_630_, v___x_654_);
v___x_656_ = ((size_t)0ULL);
v___x_657_ = lean_nat_add(v___x_654_, v___x_617_);
v___x_658_ = lean_byte_array_replicate(v___x_657_, v___x_619_);
lean_dec(v___x_657_);
v___x_659_ = lean_byte_array_shrink(v___x_658_, v___x_654_);
lean_dec(v___x_654_);
v___x_660_ = l_Nat_Big_shrLoop___redArg(v___x_655_, v___x_656_, v___x_601_, v_s_596_, v___x_656_, v___x_659_);
lean_dec_ref(v___x_655_);
v___y_641_ = v___x_660_;
goto v___jp_640_;
}
else
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; 
v___x_661_ = lean_usize_to_nat(v___x_601_);
v___x_662_ = lean_nat_mul(v___x_661_, v___x_615_);
lean_dec(v___x_661_);
v___x_663_ = lean_byte_array_shrink(v_snd_630_, v___x_662_);
lean_dec(v___x_662_);
v___y_641_ = v___x_663_;
goto v___jp_640_;
}
v___jp_640_:
{
size_t v___x_642_; size_t v___x_643_; size_t v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_649_; 
v___x_642_ = lean_sarray_size(v___y_641_);
v___x_643_ = lean_usize_shift_right(v___x_642_, v___x_600_);
v___x_644_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_641_, v___x_643_);
v___x_645_ = lean_usize_to_nat(v___x_644_);
v___x_646_ = lean_nat_mul(v___x_645_, v___x_615_);
lean_dec(v___x_645_);
v___x_647_ = lean_byte_array_shrink(v___y_641_, v___x_646_);
lean_dec(v___x_646_);
if (v_isShared_633_ == 0)
{
lean_ctor_set(v___x_632_, 1, v___x_647_);
lean_ctor_set(v___x_632_, 0, v___x_639_);
v___x_649_ = v___x_632_;
goto v_reusejp_648_;
}
else
{
lean_object* v_reuseFailAlloc_650_; 
v_reuseFailAlloc_650_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_650_, 0, v___x_639_);
lean_ctor_set(v_reuseFailAlloc_650_, 1, v___x_647_);
v___x_649_ = v_reuseFailAlloc_650_;
goto v_reusejp_648_;
}
v_reusejp_648_:
{
return v___x_649_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg___boxed(lean_object* v_a_665_, lean_object* v_b_666_, lean_object* v_s_667_, lean_object* v_v_668_, lean_object* v_u_669_){
_start:
{
uint64_t v_s_boxed_670_; lean_object* v_res_671_; 
v_s_boxed_670_ = lean_unbox_uint64(v_s_667_);
lean_dec_ref(v_s_667_);
v_res_671_ = l_Nat_Big_knuthCore___redArg(v_a_665_, v_b_666_, v_s_boxed_670_, v_v_668_, v_u_669_);
lean_dec_ref(v_v_668_);
lean_dec_ref(v_b_666_);
lean_dec_ref(v_a_665_);
return v_res_671_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore(lean_object* v_a_672_, lean_object* v_b_673_, lean_object* v_h_674_, uint64_t v_s_675_, lean_object* v_v_676_, lean_object* v_u_677_){
_start:
{
size_t v___x_678_; size_t v___x_679_; size_t v___x_680_; size_t v___x_681_; size_t v___x_682_; size_t v___x_683_; uint64_t v___x_684_; size_t v___x_685_; size_t v___x_686_; size_t v___x_687_; uint64_t v___x_688_; size_t v___x_689_; size_t v___x_690_; size_t v___x_691_; size_t v___x_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; uint8_t v___x_698_; lean_object* v___x_699_; lean_object* v___x_700_; size_t v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v_p_707_; lean_object* v_fst_708_; lean_object* v_snd_709_; lean_object* v___x_711_; uint8_t v_isShared_712_; uint8_t v_isSharedCheck_743_; 
v___x_678_ = lean_sarray_size(v_b_673_);
v___x_679_ = ((size_t)3ULL);
v___x_680_ = lean_usize_shift_right(v___x_678_, v___x_679_);
v___x_681_ = ((size_t)1ULL);
v___x_682_ = lean_usize_sub(v___x_680_, v___x_681_);
v___x_683_ = lean_usize_shift_left(v___x_682_, v___x_679_);
v___x_684_ = lean_byte_array_uget_uint64_le(v_v_676_, v___x_683_);
v___x_685_ = ((size_t)2ULL);
v___x_686_ = lean_usize_sub(v___x_680_, v___x_685_);
v___x_687_ = lean_usize_shift_left(v___x_686_, v___x_679_);
v___x_688_ = lean_byte_array_uget_uint64_le(v_v_676_, v___x_687_);
v___x_689_ = lean_sarray_size(v_a_672_);
v___x_690_ = lean_usize_shift_right(v___x_689_, v___x_679_);
v___x_691_ = lean_usize_sub(v___x_690_, v___x_680_);
v___x_692_ = lean_usize_add(v___x_691_, v___x_681_);
v___x_693_ = lean_usize_to_nat(v___x_692_);
v___x_694_ = lean_unsigned_to_nat(8u);
v___x_695_ = lean_nat_mul(v___x_693_, v___x_694_);
lean_dec(v___x_693_);
v___x_696_ = lean_unsigned_to_nat(1u);
v___x_697_ = lean_nat_add(v___x_695_, v___x_696_);
v___x_698_ = 0;
v___x_699_ = lean_byte_array_replicate(v___x_697_, v___x_698_);
lean_dec(v___x_697_);
v___x_700_ = lean_byte_array_shrink(v___x_699_, v___x_695_);
lean_dec(v___x_695_);
v___x_701_ = lean_usize_add(v___x_680_, v___x_681_);
v___x_702_ = lean_usize_to_nat(v___x_701_);
v___x_703_ = lean_nat_mul(v___x_702_, v___x_694_);
lean_dec(v___x_702_);
v___x_704_ = lean_nat_add(v___x_703_, v___x_696_);
v___x_705_ = lean_byte_array_replicate(v___x_704_, v___x_698_);
lean_dec(v___x_704_);
v___x_706_ = lean_byte_array_shrink(v___x_705_, v___x_703_);
lean_dec(v___x_703_);
v_p_707_ = l_Nat_Big_divNLoop___redArg(v_v_676_, v___x_680_, v___x_684_, v___x_688_, v___x_692_, v___x_700_, v_u_677_, v___x_706_);
v_fst_708_ = lean_ctor_get(v_p_707_, 0);
v_snd_709_ = lean_ctor_get(v_p_707_, 1);
v_isSharedCheck_743_ = !lean_is_exclusive(v_p_707_);
if (v_isSharedCheck_743_ == 0)
{
v___x_711_ = v_p_707_;
v_isShared_712_ = v_isSharedCheck_743_;
goto v_resetjp_710_;
}
else
{
lean_inc(v_snd_709_);
lean_inc(v_fst_708_);
lean_dec(v_p_707_);
v___x_711_ = lean_box(0);
v_isShared_712_ = v_isSharedCheck_743_;
goto v_resetjp_710_;
}
v_resetjp_710_:
{
size_t v___x_713_; size_t v___x_714_; size_t v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; lean_object* v___x_718_; lean_object* v___y_720_; uint64_t v___x_730_; uint8_t v___x_731_; 
v___x_713_ = lean_sarray_size(v_fst_708_);
v___x_714_ = lean_usize_shift_right(v___x_713_, v___x_679_);
v___x_715_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_708_, v___x_714_);
v___x_716_ = lean_usize_to_nat(v___x_715_);
v___x_717_ = lean_nat_mul(v___x_716_, v___x_694_);
lean_dec(v___x_716_);
v___x_718_ = lean_byte_array_shrink(v_fst_708_, v___x_717_);
lean_dec(v___x_717_);
v___x_730_ = 0ULL;
v___x_731_ = lean_uint64_dec_eq(v_s_675_, v___x_730_);
if (v___x_731_ == 0)
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___x_734_; size_t v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v___x_732_ = lean_usize_to_nat(v___x_680_);
v___x_733_ = lean_nat_mul(v___x_732_, v___x_694_);
lean_dec(v___x_732_);
v___x_734_ = lean_byte_array_shrink(v_snd_709_, v___x_733_);
v___x_735_ = ((size_t)0ULL);
v___x_736_ = lean_nat_add(v___x_733_, v___x_696_);
v___x_737_ = lean_byte_array_replicate(v___x_736_, v___x_698_);
lean_dec(v___x_736_);
v___x_738_ = lean_byte_array_shrink(v___x_737_, v___x_733_);
lean_dec(v___x_733_);
v___x_739_ = l_Nat_Big_shrLoop___redArg(v___x_734_, v___x_735_, v___x_680_, v_s_675_, v___x_735_, v___x_738_);
lean_dec_ref(v___x_734_);
v___y_720_ = v___x_739_;
goto v___jp_719_;
}
else
{
lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; 
v___x_740_ = lean_usize_to_nat(v___x_680_);
v___x_741_ = lean_nat_mul(v___x_740_, v___x_694_);
lean_dec(v___x_740_);
v___x_742_ = lean_byte_array_shrink(v_snd_709_, v___x_741_);
lean_dec(v___x_741_);
v___y_720_ = v___x_742_;
goto v___jp_719_;
}
v___jp_719_:
{
size_t v___x_721_; size_t v___x_722_; size_t v___x_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_728_; 
v___x_721_ = lean_sarray_size(v___y_720_);
v___x_722_ = lean_usize_shift_right(v___x_721_, v___x_679_);
v___x_723_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_720_, v___x_722_);
v___x_724_ = lean_usize_to_nat(v___x_723_);
v___x_725_ = lean_nat_mul(v___x_724_, v___x_694_);
lean_dec(v___x_724_);
v___x_726_ = lean_byte_array_shrink(v___y_720_, v___x_725_);
lean_dec(v___x_725_);
if (v_isShared_712_ == 0)
{
lean_ctor_set(v___x_711_, 1, v___x_726_);
lean_ctor_set(v___x_711_, 0, v___x_718_);
v___x_728_ = v___x_711_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v___x_718_);
lean_ctor_set(v_reuseFailAlloc_729_, 1, v___x_726_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___boxed(lean_object* v_a_744_, lean_object* v_b_745_, lean_object* v_h_746_, lean_object* v_s_747_, lean_object* v_v_748_, lean_object* v_u_749_){
_start:
{
uint64_t v_s_boxed_750_; lean_object* v_res_751_; 
v_s_boxed_750_ = lean_unbox_uint64(v_s_747_);
lean_dec_ref(v_s_747_);
v_res_751_ = l_Nat_Big_knuthCore(v_a_744_, v_b_745_, v_h_746_, v_s_boxed_750_, v_v_748_, v_u_749_);
lean_dec_ref(v_v_748_);
lean_dec_ref(v_b_745_);
lean_dec_ref(v_a_744_);
return v_res_751_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth___redArg(lean_object* v_a_752_, lean_object* v_b_753_){
_start:
{
uint64_t v___x_754_; size_t v___x_755_; size_t v___x_756_; lean_object* v___y_758_; lean_object* v___y_759_; lean_object* v___y_760_; size_t v___x_768_; size_t v___x_769_; size_t v___x_770_; size_t v___x_771_; uint64_t v___x_772_; uint64_t v___x_773_; uint64_t v_s_774_; lean_object* v___y_776_; lean_object* v___y_777_; lean_object* v___y_824_; uint64_t v___x_851_; uint8_t v___x_852_; 
v___x_754_ = 63ULL;
v___x_755_ = lean_sarray_size(v_b_753_);
v___x_756_ = ((size_t)3ULL);
v___x_768_ = lean_usize_shift_right(v___x_755_, v___x_756_);
v___x_769_ = ((size_t)1ULL);
v___x_770_ = lean_usize_sub(v___x_768_, v___x_769_);
v___x_771_ = lean_usize_shift_left(v___x_770_, v___x_756_);
v___x_772_ = lean_byte_array_uget_uint64_le(v_b_753_, v___x_771_);
v___x_773_ = lean_uint64_log2(v___x_772_);
v_s_774_ = lean_uint64_sub(v___x_754_, v___x_773_);
v___x_851_ = 0ULL;
v___x_852_ = lean_uint64_dec_eq(v_s_774_, v___x_851_);
if (v___x_852_ == 0)
{
size_t v___x_853_; size_t v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___x_857_; lean_object* v___x_858_; lean_object* v___x_859_; uint8_t v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; 
v___x_853_ = ((size_t)0ULL);
v___x_854_ = lean_usize_add(v___x_768_, v___x_769_);
v___x_855_ = lean_usize_to_nat(v___x_854_);
v___x_856_ = lean_unsigned_to_nat(8u);
v___x_857_ = lean_nat_mul(v___x_855_, v___x_856_);
lean_dec(v___x_855_);
v___x_858_ = lean_unsigned_to_nat(1u);
v___x_859_ = lean_nat_add(v___x_857_, v___x_858_);
v___x_860_ = 0;
v___x_861_ = lean_byte_array_replicate(v___x_859_, v___x_860_);
lean_dec(v___x_859_);
v___x_862_ = lean_byte_array_shrink(v___x_861_, v___x_857_);
lean_dec(v___x_857_);
v___x_863_ = l_Nat_Big_shlLoop___redArg(v_b_753_, v___x_768_, v___x_853_, v_s_774_, v___x_853_, v___x_851_, v___x_862_);
lean_dec_ref(v_b_753_);
v___y_824_ = v___x_863_;
goto v___jp_823_;
}
else
{
v___y_824_ = v_b_753_;
goto v___jp_823_;
}
v___jp_757_:
{
size_t v___x_761_; size_t v___x_762_; size_t v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; 
v___x_761_ = lean_sarray_size(v___y_760_);
v___x_762_ = lean_usize_shift_right(v___x_761_, v___x_756_);
v___x_763_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_760_, v___x_762_);
v___x_764_ = lean_usize_to_nat(v___x_763_);
v___x_765_ = lean_nat_mul(v___x_764_, v___y_758_);
lean_dec(v___x_764_);
v___x_766_ = lean_byte_array_shrink(v___y_760_, v___x_765_);
lean_dec(v___x_765_);
v___x_767_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_767_, 0, v___y_759_);
lean_ctor_set(v___x_767_, 1, v___x_766_);
return v___x_767_;
}
v___jp_775_:
{
uint64_t v___x_778_; size_t v___x_779_; size_t v___x_780_; size_t v___x_781_; uint64_t v___x_782_; size_t v___x_783_; size_t v___x_784_; size_t v___x_785_; size_t v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; lean_object* v___x_793_; lean_object* v___x_794_; size_t v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; lean_object* v___x_800_; lean_object* v_p_801_; lean_object* v_fst_802_; lean_object* v_snd_803_; size_t v___x_804_; size_t v___x_805_; size_t v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; uint64_t v___x_810_; uint8_t v___x_811_; 
v___x_778_ = lean_byte_array_uget_uint64_le(v___y_776_, v___x_771_);
v___x_779_ = ((size_t)2ULL);
v___x_780_ = lean_usize_sub(v___x_768_, v___x_779_);
v___x_781_ = lean_usize_shift_left(v___x_780_, v___x_756_);
v___x_782_ = lean_byte_array_uget_uint64_le(v___y_776_, v___x_781_);
v___x_783_ = lean_sarray_size(v_a_752_);
v___x_784_ = lean_usize_shift_right(v___x_783_, v___x_756_);
v___x_785_ = lean_usize_sub(v___x_784_, v___x_768_);
v___x_786_ = lean_usize_add(v___x_785_, v___x_769_);
v___x_787_ = lean_usize_to_nat(v___x_786_);
v___x_788_ = lean_unsigned_to_nat(8u);
v___x_789_ = lean_nat_mul(v___x_787_, v___x_788_);
lean_dec(v___x_787_);
v___x_790_ = lean_unsigned_to_nat(1u);
v___x_791_ = lean_nat_add(v___x_789_, v___x_790_);
v___x_792_ = 0;
v___x_793_ = lean_byte_array_replicate(v___x_791_, v___x_792_);
lean_dec(v___x_791_);
v___x_794_ = lean_byte_array_shrink(v___x_793_, v___x_789_);
lean_dec(v___x_789_);
v___x_795_ = lean_usize_add(v___x_768_, v___x_769_);
v___x_796_ = lean_usize_to_nat(v___x_795_);
v___x_797_ = lean_nat_mul(v___x_796_, v___x_788_);
lean_dec(v___x_796_);
v___x_798_ = lean_nat_add(v___x_797_, v___x_790_);
v___x_799_ = lean_byte_array_replicate(v___x_798_, v___x_792_);
lean_dec(v___x_798_);
v___x_800_ = lean_byte_array_shrink(v___x_799_, v___x_797_);
lean_dec(v___x_797_);
v_p_801_ = l_Nat_Big_divNLoop___redArg(v___y_776_, v___x_768_, v___x_778_, v___x_782_, v___x_786_, v___x_794_, v___y_777_, v___x_800_);
lean_dec_ref(v___y_776_);
v_fst_802_ = lean_ctor_get(v_p_801_, 0);
lean_inc(v_fst_802_);
v_snd_803_ = lean_ctor_get(v_p_801_, 1);
lean_inc(v_snd_803_);
lean_dec_ref(v_p_801_);
v___x_804_ = lean_sarray_size(v_fst_802_);
v___x_805_ = lean_usize_shift_right(v___x_804_, v___x_756_);
v___x_806_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_802_, v___x_805_);
v___x_807_ = lean_usize_to_nat(v___x_806_);
v___x_808_ = lean_nat_mul(v___x_807_, v___x_788_);
lean_dec(v___x_807_);
v___x_809_ = lean_byte_array_shrink(v_fst_802_, v___x_808_);
lean_dec(v___x_808_);
v___x_810_ = 0ULL;
v___x_811_ = lean_uint64_dec_eq(v_s_774_, v___x_810_);
if (v___x_811_ == 0)
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; size_t v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_812_ = lean_usize_to_nat(v___x_768_);
v___x_813_ = lean_nat_mul(v___x_812_, v___x_788_);
lean_dec(v___x_812_);
v___x_814_ = lean_byte_array_shrink(v_snd_803_, v___x_813_);
v___x_815_ = ((size_t)0ULL);
v___x_816_ = lean_nat_add(v___x_813_, v___x_790_);
v___x_817_ = lean_byte_array_replicate(v___x_816_, v___x_792_);
lean_dec(v___x_816_);
v___x_818_ = lean_byte_array_shrink(v___x_817_, v___x_813_);
lean_dec(v___x_813_);
v___x_819_ = l_Nat_Big_shrLoop___redArg(v___x_814_, v___x_815_, v___x_768_, v_s_774_, v___x_815_, v___x_818_);
lean_dec_ref(v___x_814_);
v___y_758_ = v___x_788_;
v___y_759_ = v___x_809_;
v___y_760_ = v___x_819_;
goto v___jp_757_;
}
else
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_820_ = lean_usize_to_nat(v___x_768_);
v___x_821_ = lean_nat_mul(v___x_820_, v___x_788_);
lean_dec(v___x_820_);
v___x_822_ = lean_byte_array_shrink(v_snd_803_, v___x_821_);
lean_dec(v___x_821_);
v___y_758_ = v___x_788_;
v___y_759_ = v___x_809_;
v___y_760_ = v___x_822_;
goto v___jp_757_;
}
}
v___jp_823_:
{
size_t v___x_825_; size_t v___x_826_; uint64_t v___x_827_; uint8_t v___x_828_; 
v___x_825_ = lean_sarray_size(v_a_752_);
v___x_826_ = lean_usize_shift_right(v___x_825_, v___x_756_);
v___x_827_ = 0ULL;
v___x_828_ = lean_uint64_dec_eq(v_s_774_, v___x_827_);
if (v___x_828_ == 0)
{
size_t v___x_829_; size_t v___x_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; uint8_t v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; lean_object* v___x_839_; 
v___x_829_ = ((size_t)0ULL);
v___x_830_ = lean_usize_add(v___x_826_, v___x_769_);
v___x_831_ = lean_usize_to_nat(v___x_830_);
v___x_832_ = lean_unsigned_to_nat(8u);
v___x_833_ = lean_nat_mul(v___x_831_, v___x_832_);
lean_dec(v___x_831_);
v___x_834_ = lean_unsigned_to_nat(1u);
v___x_835_ = lean_nat_add(v___x_833_, v___x_834_);
v___x_836_ = 0;
v___x_837_ = lean_byte_array_replicate(v___x_835_, v___x_836_);
lean_dec(v___x_835_);
v___x_838_ = lean_byte_array_shrink(v___x_837_, v___x_833_);
lean_dec(v___x_833_);
v___x_839_ = l_Nat_Big_shlLoop___redArg(v_a_752_, v___x_826_, v___x_829_, v_s_774_, v___x_829_, v___x_827_, v___x_838_);
v___y_776_ = v___y_824_;
v___y_777_ = v___x_839_;
goto v___jp_775_;
}
else
{
size_t v___x_840_; size_t v___x_841_; lean_object* v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; uint8_t v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; 
v___x_840_ = ((size_t)0ULL);
v___x_841_ = lean_usize_add(v___x_826_, v___x_769_);
v___x_842_ = lean_usize_to_nat(v___x_841_);
v___x_843_ = lean_unsigned_to_nat(8u);
v___x_844_ = lean_nat_mul(v___x_842_, v___x_843_);
lean_dec(v___x_842_);
v___x_845_ = lean_unsigned_to_nat(1u);
v___x_846_ = lean_nat_add(v___x_844_, v___x_845_);
v___x_847_ = 0;
v___x_848_ = lean_byte_array_replicate(v___x_846_, v___x_847_);
lean_dec(v___x_846_);
v___x_849_ = lean_byte_array_shrink(v___x_848_, v___x_844_);
lean_dec(v___x_844_);
v___x_850_ = l_Nat_Big_copyLoop___redArg(v_a_752_, v___x_826_, v___x_840_, v___x_840_, v___x_849_);
v___y_776_ = v___y_824_;
v___y_777_ = v___x_850_;
goto v___jp_775_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth___redArg___boxed(lean_object* v_a_864_, lean_object* v_b_865_){
_start:
{
lean_object* v_res_866_; 
v_res_866_ = l_Nat_Big_knuth___redArg(v_a_864_, v_b_865_);
lean_dec_ref(v_a_864_);
return v_res_866_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth(lean_object* v_a_867_, lean_object* v_b_868_, lean_object* v_h_869_){
_start:
{
lean_object* v___x_870_; 
v___x_870_ = l_Nat_Big_knuth___redArg(v_a_867_, v_b_868_);
return v___x_870_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth___boxed(lean_object* v_a_871_, lean_object* v_b_872_, lean_object* v_h_873_){
_start:
{
lean_object* v_res_874_; 
v_res_874_ = l_Nat_Big_knuth(v_a_871_, v_b_872_, v_h_873_);
lean_dec_ref(v_a_871_);
return v_res_874_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModBasecase(lean_object* v_a_875_, lean_object* v_b_876_){
_start:
{
uint8_t v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; uint8_t v___x_886_; 
v___x_882_ = l_Nat_Big_cmp(v_a_875_, v_b_876_);
v___x_883_ = lean_box(v___x_882_);
v___x_884_ = lean_obj_tag_nat(v___x_883_);
lean_dec(v___x_883_);
v___x_885_ = lean_unsigned_to_nat(0u);
v___x_886_ = lean_nat_dec_eq(v___x_884_, v___x_885_);
if (v___x_886_ == 0)
{
size_t v___x_887_; size_t v___x_888_; size_t v___x_889_; size_t v___x_890_; uint8_t v___x_891_; 
v___x_887_ = lean_sarray_size(v_b_876_);
v___x_888_ = ((size_t)3ULL);
v___x_889_ = lean_usize_shift_right(v___x_887_, v___x_888_);
v___x_890_ = ((size_t)1ULL);
v___x_891_ = lean_usize_dec_eq(v___x_889_, v___x_890_);
if (v___x_891_ == 0)
{
lean_object* v___x_892_; lean_object* v___x_893_; uint8_t v___x_894_; 
v___x_892_ = lean_unsigned_to_nat(2u);
v___x_893_ = l_Nat_Big_BigNat_n(v_b_876_);
v___x_894_ = lean_nat_dec_le(v___x_892_, v___x_893_);
if (v___x_894_ == 0)
{
lean_dec(v___x_893_);
lean_dec_ref(v_b_876_);
goto v___jp_877_;
}
else
{
lean_object* v___x_895_; uint8_t v___x_896_; 
v___x_895_ = l_Nat_Big_BigNat_n(v_a_875_);
v___x_896_ = lean_nat_dec_le(v___x_893_, v___x_895_);
lean_dec(v___x_893_);
if (v___x_896_ == 0)
{
lean_dec(v___x_895_);
lean_dec_ref(v_b_876_);
goto v___jp_877_;
}
else
{
lean_object* v___x_897_; lean_object* v___x_898_; lean_object* v___x_899_; lean_object* v___x_900_; lean_object* v___y_902_; lean_object* v___x_910_; lean_object* v___x_911_; uint8_t v___x_912_; 
v___x_897_ = lean_unsigned_to_nat(1u);
v___x_898_ = lean_nat_add(v___x_895_, v___x_897_);
lean_dec(v___x_895_);
v___x_899_ = lean_unsigned_to_nat(8u);
v___x_900_ = lean_nat_mul(v___x_898_, v___x_899_);
lean_dec(v___x_898_);
v___x_910_ = l_System_Platform_numBits;
v___x_911_ = lean_unsigned_to_nat(64u);
v___x_912_ = lean_nat_dec_eq(v___x_910_, v___x_911_);
if (v___x_912_ == 0)
{
lean_object* v___x_913_; 
v___x_913_ = lean_unsigned_to_nat(268435456u);
v___y_902_ = v___x_913_;
goto v___jp_901_;
}
else
{
lean_object* v___x_914_; 
v___x_914_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_902_ = v___x_914_;
goto v___jp_901_;
}
v___jp_901_:
{
uint8_t v___x_903_; 
v___x_903_ = lean_nat_dec_le(v___x_900_, v___y_902_);
lean_dec(v___y_902_);
lean_dec(v___x_900_);
if (v___x_903_ == 0)
{
lean_object* v___x_904_; lean_object* v___x_905_; uint8_t v___x_906_; lean_object* v___x_907_; lean_object* v___x_908_; 
lean_dec_ref(v_b_876_);
lean_dec_ref(v_a_875_);
v___x_904_ = lean_box(0);
v___x_905_ = lean_bignum_panic_out_of_memory(v___x_904_);
v___x_906_ = 0;
v___x_907_ = lean_byte_array_replicate(v___x_885_, v___x_906_);
v___x_908_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_908_, 0, v___x_905_);
lean_ctor_set(v___x_908_, 1, v___x_907_);
return v___x_908_;
}
else
{
lean_object* v___x_909_; 
v___x_909_ = l_Nat_Big_knuth___redArg(v_a_875_, v_b_876_);
lean_dec_ref(v_a_875_);
return v___x_909_;
}
}
}
}
}
else
{
size_t v___x_915_; uint64_t v___x_916_; lean_object* v_p_917_; lean_object* v_fst_918_; lean_object* v_snd_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_928_; 
v___x_915_ = ((size_t)0ULL);
v___x_916_ = lean_byte_array_uget_uint64_le(v_b_876_, v___x_915_);
lean_dec_ref(v_b_876_);
v_p_917_ = l_Nat_Big_divModSmall(v_a_875_, v___x_916_);
lean_dec_ref(v_a_875_);
v_fst_918_ = lean_ctor_get(v_p_917_, 0);
v_snd_919_ = lean_ctor_get(v_p_917_, 1);
v_isSharedCheck_928_ = !lean_is_exclusive(v_p_917_);
if (v_isSharedCheck_928_ == 0)
{
v___x_921_ = v_p_917_;
v_isShared_922_ = v_isSharedCheck_928_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_snd_919_);
lean_inc(v_fst_918_);
lean_dec(v_p_917_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_928_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
uint64_t v___x_923_; lean_object* v___x_924_; lean_object* v___x_926_; 
v___x_923_ = lean_unbox_uint64(v_snd_919_);
lean_dec(v_snd_919_);
v___x_924_ = l_Nat_Big_ofUInt64(v___x_923_);
if (v_isShared_922_ == 0)
{
lean_ctor_set(v___x_921_, 1, v___x_924_);
v___x_926_ = v___x_921_;
goto v_reusejp_925_;
}
else
{
lean_object* v_reuseFailAlloc_927_; 
v_reuseFailAlloc_927_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_927_, 0, v_fst_918_);
lean_ctor_set(v_reuseFailAlloc_927_, 1, v___x_924_);
v___x_926_ = v_reuseFailAlloc_927_;
goto v_reusejp_925_;
}
v_reusejp_925_:
{
return v___x_926_;
}
}
}
}
else
{
uint8_t v___x_929_; lean_object* v___x_930_; lean_object* v___x_931_; 
lean_dec_ref(v_b_876_);
v___x_929_ = 0;
v___x_930_ = lean_byte_array_replicate(v___x_885_, v___x_929_);
v___x_931_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_931_, 0, v___x_930_);
lean_ctor_set(v___x_931_, 1, v_a_875_);
return v___x_931_;
}
v___jp_877_:
{
lean_object* v___x_878_; uint8_t v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; 
v___x_878_ = lean_unsigned_to_nat(0u);
v___x_879_ = 0;
v___x_880_ = lean_byte_array_replicate(v___x_878_, v___x_879_);
v___x_881_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_881_, 0, v___x_880_);
lean_ctor_set(v___x_881_, 1, v_a_875_);
return v___x_881_;
}
}
}
LEAN_EXPORT size_t l_Nat_Big_bitLen(lean_object* v_a_932_){
_start:
{
size_t v___x_933_; size_t v___x_934_; size_t v_n_935_; size_t v___x_936_; uint8_t v___x_937_; 
v___x_933_ = lean_sarray_size(v_a_932_);
v___x_934_ = ((size_t)3ULL);
v_n_935_ = lean_usize_shift_right(v___x_933_, v___x_934_);
v___x_936_ = ((size_t)0ULL);
v___x_937_ = lean_usize_dec_eq(v_n_935_, v___x_936_);
if (v___x_937_ == 0)
{
size_t v___x_938_; size_t v___x_939_; size_t v___x_940_; size_t v___x_941_; size_t v___x_942_; uint64_t v___x_943_; uint64_t v___x_944_; size_t v___x_945_; size_t v___x_946_; size_t v___x_947_; 
v___x_938_ = ((size_t)1ULL);
v___x_939_ = lean_usize_sub(v_n_935_, v___x_938_);
v___x_940_ = ((size_t)6ULL);
v___x_941_ = lean_usize_shift_left(v___x_939_, v___x_940_);
v___x_942_ = lean_usize_shift_left(v___x_939_, v___x_934_);
v___x_943_ = lean_byte_array_uget_uint64_le(v_a_932_, v___x_942_);
v___x_944_ = lean_uint64_log2(v___x_943_);
v___x_945_ = lean_uint64_to_usize(v___x_944_);
v___x_946_ = lean_usize_add(v___x_941_, v___x_945_);
v___x_947_ = lean_usize_add(v___x_946_, v___x_938_);
return v___x_947_;
}
else
{
return v___x_936_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_bitLen___boxed(lean_object* v_a_948_){
_start:
{
size_t v_res_949_; lean_object* v_r_950_; 
v_res_949_ = l_Nat_Big_bitLen(v_a_948_);
lean_dec_ref(v_a_948_);
v_r_950_ = lean_box_usize(v_res_949_);
return v_r_950_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow2(size_t v_k_951_){
_start:
{
uint64_t v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_952_ = 1ULL;
v___x_953_ = l_Nat_Big_ofUInt64(v___x_952_);
v___x_954_ = l_Nat_Big_shiftLeft(v___x_953_, v_k_951_);
lean_dec_ref(v___x_953_);
return v___x_954_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow2___boxed(lean_object* v_k_955_){
_start:
{
size_t v_k_boxed_956_; lean_object* v_res_957_; 
v_k_boxed_956_ = lean_unbox_usize(v_k_955_);
lean_dec(v_k_955_);
v_res_957_ = l_Nat_Big_pow2(v_k_boxed_956_);
return v_res_957_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_recip(lean_object* v_b_958_, size_t v_L_959_){
_start:
{
lean_object* v___y_961_; size_t v___y_962_; lean_object* v___y_1006_; size_t v___y_1023_; size_t v___x_1029_; size_t v___x_1030_; size_t v_n_1031_; size_t v___x_1032_; uint8_t v___x_1033_; 
v___x_1029_ = lean_sarray_size(v_b_958_);
v___x_1030_ = ((size_t)3ULL);
v_n_1031_ = lean_usize_shift_right(v___x_1029_, v___x_1030_);
v___x_1032_ = ((size_t)0ULL);
v___x_1033_ = lean_usize_dec_eq(v_n_1031_, v___x_1032_);
if (v___x_1033_ == 0)
{
size_t v___x_1034_; size_t v___x_1035_; size_t v___x_1036_; size_t v___x_1037_; size_t v___x_1038_; uint64_t v___x_1039_; uint64_t v___x_1040_; size_t v___x_1041_; size_t v___x_1042_; size_t v___x_1043_; 
v___x_1034_ = ((size_t)1ULL);
v___x_1035_ = lean_usize_sub(v_n_1031_, v___x_1034_);
v___x_1036_ = ((size_t)6ULL);
v___x_1037_ = lean_usize_shift_left(v___x_1035_, v___x_1036_);
v___x_1038_ = lean_usize_shift_left(v___x_1035_, v___x_1030_);
v___x_1039_ = lean_byte_array_uget_uint64_le(v_b_958_, v___x_1038_);
v___x_1040_ = lean_uint64_log2(v___x_1039_);
v___x_1041_ = lean_uint64_to_usize(v___x_1040_);
v___x_1042_ = lean_usize_add(v___x_1037_, v___x_1041_);
v___x_1043_ = lean_usize_add(v___x_1042_, v___x_1034_);
v___y_1023_ = v___x_1043_;
goto v___jp_1022_;
}
else
{
v___y_1023_ = v___x_1032_;
goto v___jp_1022_;
}
v___jp_960_:
{
size_t v___x_963_; uint8_t v___x_964_; 
v___x_963_ = ((size_t)2048ULL);
v___x_964_ = lean_usize_dec_lt(v_L_959_, v___x_963_);
if (v___x_964_ == 0)
{
size_t v___x_965_; size_t v___x_966_; size_t v_h_967_; lean_object* v_y_968_; size_t v___x_969_; uint64_t v___x_970_; lean_object* v___x_971_; lean_object* v_t_972_; lean_object* v_p_973_; size_t v___x_974_; size_t v___x_975_; size_t v_sh_976_; size_t v___x_977_; lean_object* v_base_978_; uint8_t v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; uint8_t v___x_983_; 
v___x_965_ = ((size_t)1ULL);
v___x_966_ = lean_usize_shift_right(v_L_959_, v___x_965_);
v_h_967_ = lean_usize_add(v___x_966_, v___x_965_);
lean_inc_ref(v___y_961_);
v_y_968_ = l_Nat_Big_recip(v___y_961_, v_h_967_);
v___x_969_ = lean_usize_add(v___y_962_, v_h_967_);
v___x_970_ = 1ULL;
v___x_971_ = l_Nat_Big_ofUInt64(v___x_970_);
v_t_972_ = l_Nat_Big_shiftLeft(v___x_971_, v___x_969_);
lean_dec_ref(v___x_971_);
v_p_973_ = l_Nat_Big_mul(v___y_961_, v_y_968_);
lean_dec_ref(v___y_961_);
v___x_974_ = lean_usize_shift_left(v_h_967_, v___x_965_);
v___x_975_ = lean_usize_add(v___y_962_, v___x_974_);
v_sh_976_ = lean_usize_sub(v___x_975_, v_L_959_);
v___x_977_ = lean_usize_sub(v_L_959_, v_h_967_);
v_base_978_ = l_Nat_Big_shiftLeft(v_y_968_, v___x_977_);
v___x_979_ = l_Nat_Big_cmp(v_p_973_, v_t_972_);
v___x_980_ = lean_box(v___x_979_);
v___x_981_ = lean_obj_tag_nat(v___x_980_);
lean_dec(v___x_980_);
v___x_982_ = lean_unsigned_to_nat(2u);
v___x_983_ = lean_nat_dec_eq(v___x_981_, v___x_982_);
if (v___x_983_ == 0)
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; 
v___x_984_ = l_Nat_Big_sub(v_t_972_, v_p_973_);
lean_dec_ref(v_p_973_);
lean_dec_ref(v_t_972_);
v___x_985_ = l_Nat_Big_mul(v_y_968_, v___x_984_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_y_968_);
v___x_986_ = l_Nat_Big_shiftRight(v___x_985_, v_sh_976_);
lean_dec_ref(v___x_985_);
v___x_987_ = l_Nat_Big_add(v_base_978_, v___x_986_);
lean_dec_ref(v___x_986_);
lean_dec_ref(v_base_978_);
return v___x_987_;
}
else
{
lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v_d_990_; uint8_t v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; uint8_t v___x_994_; 
v___x_988_ = l_Nat_Big_sub(v_p_973_, v_t_972_);
lean_dec_ref(v_t_972_);
lean_dec_ref(v_p_973_);
v___x_989_ = l_Nat_Big_mul(v_y_968_, v___x_988_);
lean_dec_ref(v___x_988_);
lean_dec_ref(v_y_968_);
v_d_990_ = l_Nat_Big_shiftRight(v___x_989_, v_sh_976_);
lean_dec_ref(v___x_989_);
v___x_991_ = l_Nat_Big_cmp(v_d_990_, v_base_978_);
v___x_992_ = lean_box(v___x_991_);
v___x_993_ = lean_obj_tag_nat(v___x_992_);
lean_dec(v___x_992_);
v___x_994_ = lean_nat_dec_eq(v___x_993_, v___x_982_);
if (v___x_994_ == 0)
{
lean_object* v___x_995_; 
v___x_995_ = l_Nat_Big_sub(v_base_978_, v_d_990_);
lean_dec_ref(v_d_990_);
lean_dec_ref(v_base_978_);
return v___x_995_;
}
else
{
lean_object* v___x_996_; uint8_t v___x_997_; lean_object* v___x_998_; 
lean_dec_ref(v_d_990_);
lean_dec_ref(v_base_978_);
v___x_996_ = lean_unsigned_to_nat(0u);
v___x_997_ = 0;
v___x_998_ = lean_byte_array_replicate(v___x_996_, v___x_997_);
return v___x_998_;
}
}
}
else
{
size_t v___x_999_; uint64_t v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v_fst_1004_; 
v___x_999_ = lean_usize_add(v___y_962_, v_L_959_);
v___x_1000_ = 1ULL;
v___x_1001_ = l_Nat_Big_ofUInt64(v___x_1000_);
v___x_1002_ = l_Nat_Big_shiftLeft(v___x_1001_, v___x_999_);
lean_dec_ref(v___x_1001_);
v___x_1003_ = l_Nat_Big_divModBasecase(v___x_1002_, v___y_961_);
v_fst_1004_ = lean_ctor_get(v___x_1003_, 0);
lean_inc(v_fst_1004_);
lean_dec_ref(v___x_1003_);
return v_fst_1004_;
}
}
v___jp_1005_:
{
size_t v___x_1007_; size_t v___x_1008_; size_t v_n_1009_; size_t v___x_1010_; uint8_t v___x_1011_; 
v___x_1007_ = lean_sarray_size(v___y_1006_);
v___x_1008_ = ((size_t)3ULL);
v_n_1009_ = lean_usize_shift_right(v___x_1007_, v___x_1008_);
v___x_1010_ = ((size_t)0ULL);
v___x_1011_ = lean_usize_dec_eq(v_n_1009_, v___x_1010_);
if (v___x_1011_ == 0)
{
size_t v___x_1012_; size_t v___x_1013_; size_t v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; uint64_t v___x_1017_; uint64_t v___x_1018_; size_t v___x_1019_; size_t v___x_1020_; size_t v___x_1021_; 
v___x_1012_ = ((size_t)1ULL);
v___x_1013_ = lean_usize_sub(v_n_1009_, v___x_1012_);
v___x_1014_ = ((size_t)6ULL);
v___x_1015_ = lean_usize_shift_left(v___x_1013_, v___x_1014_);
v___x_1016_ = lean_usize_shift_left(v___x_1013_, v___x_1008_);
v___x_1017_ = lean_byte_array_uget_uint64_le(v___y_1006_, v___x_1016_);
v___x_1018_ = lean_uint64_log2(v___x_1017_);
v___x_1019_ = lean_uint64_to_usize(v___x_1018_);
v___x_1020_ = lean_usize_add(v___x_1015_, v___x_1019_);
v___x_1021_ = lean_usize_add(v___x_1020_, v___x_1012_);
v___y_961_ = v___y_1006_;
v___y_962_ = v___x_1021_;
goto v___jp_960_;
}
else
{
v___y_961_ = v___y_1006_;
v___y_962_ = v___x_1010_;
goto v___jp_960_;
}
}
v___jp_1022_:
{
size_t v___x_1024_; size_t v___x_1025_; uint8_t v___x_1026_; 
v___x_1024_ = ((size_t)64ULL);
v___x_1025_ = lean_usize_add(v_L_959_, v___x_1024_);
v___x_1026_ = lean_usize_dec_lt(v___x_1025_, v___y_1023_);
if (v___x_1026_ == 0)
{
v___y_1006_ = v_b_958_;
goto v___jp_1005_;
}
else
{
size_t v___x_1027_; lean_object* v___x_1028_; 
v___x_1027_ = lean_usize_sub(v___y_1023_, v___x_1025_);
v___x_1028_ = l_Nat_Big_shiftRight(v_b_958_, v___x_1027_);
lean_dec_ref(v_b_958_);
v___y_1006_ = v___x_1028_;
goto v___jp_1005_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_recip___boxed(lean_object* v_b_1044_, lean_object* v_L_1045_){
_start:
{
size_t v_L_boxed_1046_; lean_object* v_res_1047_; 
v_L_boxed_1046_ = lean_unbox_usize(v_L_1045_);
lean_dec(v_L_1045_);
v_res_1047_ = l_Nat_Big_recip(v_b_1044_, v_L_boxed_1046_);
return v_res_1047_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_newtonDown(lean_object* v_a_1048_, lean_object* v_b_1049_, lean_object* v_fuel_1050_, lean_object* v_q_1051_, lean_object* v_qb_1052_){
_start:
{
uint64_t v___x_1053_; lean_object* v___x_1054_; lean_object* v_q_1055_; lean_object* v_qb_1056_; uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; uint8_t v___x_1061_; 
v___x_1053_ = 1ULL;
v___x_1054_ = l_Nat_Big_ofUInt64(v___x_1053_);
v_q_1055_ = l_Nat_Big_sub(v_q_1051_, v___x_1054_);
lean_dec_ref(v___x_1054_);
lean_dec_ref(v_q_1051_);
v_qb_1056_ = l_Nat_Big_sub(v_qb_1052_, v_b_1049_);
lean_dec_ref(v_qb_1052_);
v___x_1057_ = l_Nat_Big_cmp(v_qb_1056_, v_a_1048_);
v___x_1058_ = lean_box(v___x_1057_);
v___x_1059_ = lean_obj_tag_nat(v___x_1058_);
lean_dec(v___x_1058_);
v___x_1060_ = lean_unsigned_to_nat(2u);
v___x_1061_ = lean_nat_dec_eq(v___x_1059_, v___x_1060_);
if (v___x_1061_ == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec(v_fuel_1050_);
lean_dec_ref(v_b_1049_);
v___x_1062_ = l_Nat_Big_sub(v_a_1048_, v_qb_1056_);
lean_dec_ref(v_qb_1056_);
lean_dec_ref(v_a_1048_);
v___x_1063_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1063_, 0, v_q_1055_);
lean_ctor_set(v___x_1063_, 1, v___x_1062_);
return v___x_1063_;
}
else
{
lean_object* v_zero_1064_; uint8_t v_isZero_1065_; 
v_zero_1064_ = lean_unsigned_to_nat(0u);
v_isZero_1065_ = lean_nat_dec_eq(v_fuel_1050_, v_zero_1064_);
if (v_isZero_1065_ == 1)
{
lean_object* v___x_1066_; 
lean_dec_ref(v_qb_1056_);
lean_dec_ref(v_q_1055_);
lean_dec(v_fuel_1050_);
v___x_1066_ = l_Nat_Big_divModBasecase(v_a_1048_, v_b_1049_);
return v___x_1066_;
}
else
{
lean_object* v_one_1067_; lean_object* v_n_1068_; 
v_one_1067_ = lean_unsigned_to_nat(1u);
v_n_1068_ = lean_nat_sub(v_fuel_1050_, v_one_1067_);
lean_dec(v_fuel_1050_);
v_fuel_1050_ = v_n_1068_;
v_q_1051_ = v_q_1055_;
v_qb_1052_ = v_qb_1056_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_newtonUp(lean_object* v_a_1070_, lean_object* v_b_1071_, lean_object* v_fuel_1072_, lean_object* v_q_1073_, lean_object* v_r_1074_){
_start:
{
uint8_t v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v___x_1075_ = l_Nat_Big_cmp(v_r_1074_, v_b_1071_);
v___x_1076_ = lean_box(v___x_1075_);
v___x_1077_ = lean_obj_tag_nat(v___x_1076_);
lean_dec(v___x_1076_);
v___x_1078_ = lean_unsigned_to_nat(0u);
v___x_1079_ = lean_nat_dec_eq(v___x_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
uint8_t v_isZero_1080_; 
v_isZero_1080_ = lean_nat_dec_eq(v_fuel_1072_, v___x_1078_);
if (v_isZero_1080_ == 1)
{
lean_object* v___x_1081_; 
lean_dec_ref(v_r_1074_);
lean_dec_ref(v_q_1073_);
lean_dec(v_fuel_1072_);
v___x_1081_ = l_Nat_Big_divModBasecase(v_a_1070_, v_b_1071_);
return v___x_1081_;
}
else
{
lean_object* v_one_1082_; lean_object* v_n_1083_; uint64_t v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_one_1082_ = lean_unsigned_to_nat(1u);
v_n_1083_ = lean_nat_sub(v_fuel_1072_, v_one_1082_);
lean_dec(v_fuel_1072_);
v___x_1084_ = 1ULL;
v___x_1085_ = l_Nat_Big_ofUInt64(v___x_1084_);
v___x_1086_ = l_Nat_Big_add(v_q_1073_, v___x_1085_);
lean_dec_ref(v___x_1085_);
lean_dec_ref(v_q_1073_);
v___x_1087_ = l_Nat_Big_sub(v_r_1074_, v_b_1071_);
lean_dec_ref(v_r_1074_);
v_fuel_1072_ = v_n_1083_;
v_q_1073_ = v___x_1086_;
v_r_1074_ = v___x_1087_;
goto _start;
}
}
else
{
lean_object* v___x_1089_; 
lean_dec(v_fuel_1072_);
lean_dec_ref(v_b_1071_);
lean_dec_ref(v_a_1070_);
v___x_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1089_, 0, v_q_1073_);
lean_ctor_set(v___x_1089_, 1, v_r_1074_);
return v___x_1089_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_newtonFinish(lean_object* v_a_1090_, lean_object* v_b_1091_, lean_object* v_q_1092_){
_start:
{
lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; uint8_t v___x_1099_; 
v___x_1093_ = l_Nat_Big_BigNat_n(v_q_1092_);
v___x_1094_ = l_Nat_Big_BigNat_n(v_b_1091_);
v___x_1095_ = lean_nat_add(v___x_1093_, v___x_1094_);
lean_dec(v___x_1094_);
lean_dec(v___x_1093_);
v___x_1096_ = l_Nat_Big_BigNat_n(v_a_1090_);
v___x_1097_ = lean_unsigned_to_nat(2u);
v___x_1098_ = lean_nat_add(v___x_1096_, v___x_1097_);
lean_dec(v___x_1096_);
v___x_1099_ = lean_nat_dec_le(v___x_1095_, v___x_1098_);
lean_dec(v___x_1098_);
lean_dec(v___x_1095_);
if (v___x_1099_ == 0)
{
lean_object* v___x_1100_; 
lean_dec_ref(v_q_1092_);
v___x_1100_ = l_Nat_Big_divModBasecase(v_a_1090_, v_b_1091_);
return v___x_1100_;
}
else
{
lean_object* v_qb_1101_; uint8_t v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; uint8_t v___x_1105_; 
v_qb_1101_ = l_Nat_Big_mul(v_q_1092_, v_b_1091_);
v___x_1102_ = l_Nat_Big_cmp(v_qb_1101_, v_a_1090_);
v___x_1103_ = lean_box(v___x_1102_);
v___x_1104_ = lean_obj_tag_nat(v___x_1103_);
lean_dec(v___x_1103_);
v___x_1105_ = lean_nat_dec_eq(v___x_1104_, v___x_1097_);
if (v___x_1105_ == 0)
{
lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; 
v___x_1106_ = lean_unsigned_to_nat(64u);
v___x_1107_ = l_Nat_Big_sub(v_a_1090_, v_qb_1101_);
lean_dec_ref(v_qb_1101_);
v___x_1108_ = l_Nat_Big_newtonUp(v_a_1090_, v_b_1091_, v___x_1106_, v_q_1092_, v___x_1107_);
return v___x_1108_;
}
else
{
lean_object* v___x_1109_; lean_object* v___x_1110_; 
v___x_1109_ = lean_unsigned_to_nat(64u);
v___x_1110_ = l_Nat_Big_newtonDown(v_a_1090_, v_b_1091_, v___x_1109_, v_q_1092_, v_qb_1101_);
return v___x_1110_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModNewton(lean_object* v_a_1111_, lean_object* v_b_1112_){
_start:
{
size_t v___y_1114_; size_t v___y_1115_; lean_object* v___y_1116_; size_t v___y_1117_; size_t v___y_1142_; size_t v___y_1143_; size_t v___y_1154_; size_t v___x_1170_; size_t v___x_1171_; size_t v_n_1172_; size_t v___x_1173_; uint8_t v___x_1174_; 
v___x_1170_ = lean_sarray_size(v_b_1112_);
v___x_1171_ = ((size_t)3ULL);
v_n_1172_ = lean_usize_shift_right(v___x_1170_, v___x_1171_);
v___x_1173_ = ((size_t)0ULL);
v___x_1174_ = lean_usize_dec_eq(v_n_1172_, v___x_1173_);
if (v___x_1174_ == 0)
{
size_t v___x_1175_; size_t v___x_1176_; size_t v___x_1177_; size_t v___x_1178_; size_t v___x_1179_; uint64_t v___x_1180_; uint64_t v___x_1181_; size_t v___x_1182_; size_t v___x_1183_; size_t v___x_1184_; 
v___x_1175_ = ((size_t)1ULL);
v___x_1176_ = lean_usize_sub(v_n_1172_, v___x_1175_);
v___x_1177_ = ((size_t)6ULL);
v___x_1178_ = lean_usize_shift_left(v___x_1176_, v___x_1177_);
v___x_1179_ = lean_usize_shift_left(v___x_1176_, v___x_1171_);
v___x_1180_ = lean_byte_array_uget_uint64_le(v_b_1112_, v___x_1179_);
v___x_1181_ = lean_uint64_log2(v___x_1180_);
v___x_1182_ = lean_uint64_to_usize(v___x_1181_);
v___x_1183_ = lean_usize_add(v___x_1178_, v___x_1182_);
v___x_1184_ = lean_usize_add(v___x_1183_, v___x_1175_);
v___y_1154_ = v___x_1184_;
goto v___jp_1153_;
}
else
{
v___y_1154_ = v___x_1173_;
goto v___jp_1153_;
}
v___jp_1113_:
{
lean_object* v___x_1118_; lean_object* v___x_1119_; size_t v___x_1120_; size_t v___x_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; uint8_t v___x_1129_; 
v___x_1118_ = l_Nat_Big_shiftRight(v_a_1111_, v___y_1117_);
v___x_1119_ = l_Nat_Big_mul(v___x_1118_, v___y_1116_);
lean_dec_ref(v___y_1116_);
lean_dec_ref(v___x_1118_);
v___x_1120_ = lean_usize_add(v___y_1114_, v___y_1115_);
v___x_1121_ = lean_usize_sub(v___x_1120_, v___y_1117_);
v___x_1122_ = l_Nat_Big_shiftRight(v___x_1119_, v___x_1121_);
lean_dec_ref(v___x_1119_);
v___x_1123_ = l_Nat_Big_BigNat_n(v___x_1122_);
v___x_1124_ = l_Nat_Big_BigNat_n(v_b_1112_);
v___x_1125_ = lean_nat_add(v___x_1123_, v___x_1124_);
lean_dec(v___x_1124_);
lean_dec(v___x_1123_);
v___x_1126_ = l_Nat_Big_BigNat_n(v_a_1111_);
v___x_1127_ = lean_unsigned_to_nat(2u);
v___x_1128_ = lean_nat_add(v___x_1126_, v___x_1127_);
lean_dec(v___x_1126_);
v___x_1129_ = lean_nat_dec_le(v___x_1125_, v___x_1128_);
lean_dec(v___x_1128_);
lean_dec(v___x_1125_);
if (v___x_1129_ == 0)
{
lean_object* v___x_1130_; 
lean_dec_ref(v___x_1122_);
v___x_1130_ = l_Nat_Big_divModBasecase(v_a_1111_, v_b_1112_);
return v___x_1130_;
}
else
{
lean_object* v_qb_1131_; uint8_t v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; uint8_t v___x_1135_; 
v_qb_1131_ = l_Nat_Big_mul(v___x_1122_, v_b_1112_);
v___x_1132_ = l_Nat_Big_cmp(v_qb_1131_, v_a_1111_);
v___x_1133_ = lean_box(v___x_1132_);
v___x_1134_ = lean_obj_tag_nat(v___x_1133_);
lean_dec(v___x_1133_);
v___x_1135_ = lean_nat_dec_eq(v___x_1134_, v___x_1127_);
if (v___x_1135_ == 0)
{
lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1136_ = lean_unsigned_to_nat(64u);
v___x_1137_ = l_Nat_Big_sub(v_a_1111_, v_qb_1131_);
lean_dec_ref(v_qb_1131_);
v___x_1138_ = l_Nat_Big_newtonUp(v_a_1111_, v_b_1112_, v___x_1136_, v___x_1122_, v___x_1137_);
return v___x_1138_;
}
else
{
lean_object* v___x_1139_; lean_object* v___x_1140_; 
v___x_1139_ = lean_unsigned_to_nat(64u);
v___x_1140_ = l_Nat_Big_newtonDown(v_a_1111_, v_b_1112_, v___x_1139_, v___x_1122_, v_qb_1131_);
return v___x_1140_;
}
}
}
v___jp_1141_:
{
size_t v___x_1144_; size_t v___x_1145_; size_t v_L_1146_; lean_object* v_x_1147_; size_t v___x_1148_; size_t v___x_1149_; uint8_t v___x_1150_; 
v___x_1144_ = lean_usize_sub(v___y_1143_, v___y_1142_);
v___x_1145_ = ((size_t)1ULL);
v_L_1146_ = lean_usize_add(v___x_1144_, v___x_1145_);
lean_inc_ref(v_b_1112_);
v_x_1147_ = l_Nat_Big_recip(v_b_1112_, v_L_1146_);
v___x_1148_ = ((size_t)64ULL);
v___x_1149_ = lean_usize_add(v_L_1146_, v___x_1148_);
v___x_1150_ = lean_usize_dec_lt(v___x_1149_, v___y_1143_);
if (v___x_1150_ == 0)
{
size_t v___x_1151_; 
v___x_1151_ = ((size_t)0ULL);
v___y_1114_ = v___y_1142_;
v___y_1115_ = v_L_1146_;
v___y_1116_ = v_x_1147_;
v___y_1117_ = v___x_1151_;
goto v___jp_1113_;
}
else
{
size_t v___x_1152_; 
v___x_1152_ = lean_usize_sub(v___y_1143_, v___x_1149_);
v___y_1114_ = v___y_1142_;
v___y_1115_ = v_L_1146_;
v___y_1116_ = v_x_1147_;
v___y_1117_ = v___x_1152_;
goto v___jp_1113_;
}
}
v___jp_1153_:
{
size_t v___x_1155_; size_t v___x_1156_; size_t v_n_1157_; size_t v___x_1158_; uint8_t v___x_1159_; 
v___x_1155_ = lean_sarray_size(v_a_1111_);
v___x_1156_ = ((size_t)3ULL);
v_n_1157_ = lean_usize_shift_right(v___x_1155_, v___x_1156_);
v___x_1158_ = ((size_t)0ULL);
v___x_1159_ = lean_usize_dec_eq(v_n_1157_, v___x_1158_);
if (v___x_1159_ == 0)
{
size_t v___x_1160_; size_t v___x_1161_; size_t v___x_1162_; size_t v___x_1163_; size_t v___x_1164_; uint64_t v___x_1165_; uint64_t v___x_1166_; size_t v___x_1167_; size_t v___x_1168_; size_t v___x_1169_; 
v___x_1160_ = ((size_t)1ULL);
v___x_1161_ = lean_usize_sub(v_n_1157_, v___x_1160_);
v___x_1162_ = ((size_t)6ULL);
v___x_1163_ = lean_usize_shift_left(v___x_1161_, v___x_1162_);
v___x_1164_ = lean_usize_shift_left(v___x_1161_, v___x_1156_);
v___x_1165_ = lean_byte_array_uget_uint64_le(v_a_1111_, v___x_1164_);
v___x_1166_ = lean_uint64_log2(v___x_1165_);
v___x_1167_ = lean_uint64_to_usize(v___x_1166_);
v___x_1168_ = lean_usize_add(v___x_1163_, v___x_1167_);
v___x_1169_ = lean_usize_add(v___x_1168_, v___x_1160_);
v___y_1142_ = v___y_1154_;
v___y_1143_ = v___x_1169_;
goto v___jp_1141_;
}
else
{
v___y_1142_ = v___y_1154_;
v___y_1143_ = v___x_1158_;
goto v___jp_1141_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divMod(lean_object* v_a_1185_, lean_object* v_b_1186_){
_start:
{
size_t v___y_1188_; size_t v___y_1189_; size_t v___y_1198_; size_t v___x_1214_; size_t v___x_1215_; size_t v_n_1216_; size_t v___x_1217_; uint8_t v___x_1218_; 
v___x_1214_ = lean_sarray_size(v_b_1186_);
v___x_1215_ = ((size_t)3ULL);
v_n_1216_ = lean_usize_shift_right(v___x_1214_, v___x_1215_);
v___x_1217_ = ((size_t)0ULL);
v___x_1218_ = lean_usize_dec_eq(v_n_1216_, v___x_1217_);
if (v___x_1218_ == 0)
{
size_t v___x_1219_; size_t v___x_1220_; size_t v___x_1221_; size_t v___x_1222_; size_t v___x_1223_; uint64_t v___x_1224_; uint64_t v___x_1225_; size_t v___x_1226_; size_t v___x_1227_; size_t v___x_1228_; 
v___x_1219_ = ((size_t)1ULL);
v___x_1220_ = lean_usize_sub(v_n_1216_, v___x_1219_);
v___x_1221_ = ((size_t)6ULL);
v___x_1222_ = lean_usize_shift_left(v___x_1220_, v___x_1221_);
v___x_1223_ = lean_usize_shift_left(v___x_1220_, v___x_1215_);
v___x_1224_ = lean_byte_array_uget_uint64_le(v_b_1186_, v___x_1223_);
v___x_1225_ = lean_uint64_log2(v___x_1224_);
v___x_1226_ = lean_uint64_to_usize(v___x_1225_);
v___x_1227_ = lean_usize_add(v___x_1222_, v___x_1226_);
v___x_1228_ = lean_usize_add(v___x_1227_, v___x_1219_);
v___y_1198_ = v___x_1228_;
goto v___jp_1197_;
}
else
{
v___y_1198_ = v___x_1217_;
goto v___jp_1197_;
}
v___jp_1187_:
{
size_t v___x_1190_; uint8_t v___x_1191_; 
v___x_1190_ = ((size_t)24576ULL);
v___x_1191_ = lean_usize_dec_le(v___x_1190_, v___y_1188_);
if (v___x_1191_ == 0)
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Nat_Big_divModBasecase(v_a_1185_, v_b_1186_);
return v___x_1192_;
}
else
{
size_t v___x_1193_; uint8_t v___x_1194_; 
v___x_1193_ = lean_usize_add(v___y_1188_, v___x_1190_);
v___x_1194_ = lean_usize_dec_le(v___x_1193_, v___y_1189_);
if (v___x_1194_ == 0)
{
lean_object* v___x_1195_; 
v___x_1195_ = l_Nat_Big_divModBasecase(v_a_1185_, v_b_1186_);
return v___x_1195_;
}
else
{
lean_object* v___x_1196_; 
v___x_1196_ = l_Nat_Big_divModNewton(v_a_1185_, v_b_1186_);
return v___x_1196_;
}
}
}
v___jp_1197_:
{
size_t v___x_1199_; size_t v___x_1200_; size_t v_n_1201_; size_t v___x_1202_; uint8_t v___x_1203_; 
v___x_1199_ = lean_sarray_size(v_a_1185_);
v___x_1200_ = ((size_t)3ULL);
v_n_1201_ = lean_usize_shift_right(v___x_1199_, v___x_1200_);
v___x_1202_ = ((size_t)0ULL);
v___x_1203_ = lean_usize_dec_eq(v_n_1201_, v___x_1202_);
if (v___x_1203_ == 0)
{
size_t v___x_1204_; size_t v___x_1205_; size_t v___x_1206_; size_t v___x_1207_; size_t v___x_1208_; uint64_t v___x_1209_; uint64_t v___x_1210_; size_t v___x_1211_; size_t v___x_1212_; size_t v___x_1213_; 
v___x_1204_ = ((size_t)1ULL);
v___x_1205_ = lean_usize_sub(v_n_1201_, v___x_1204_);
v___x_1206_ = ((size_t)6ULL);
v___x_1207_ = lean_usize_shift_left(v___x_1205_, v___x_1206_);
v___x_1208_ = lean_usize_shift_left(v___x_1205_, v___x_1200_);
v___x_1209_ = lean_byte_array_uget_uint64_le(v_a_1185_, v___x_1208_);
v___x_1210_ = lean_uint64_log2(v___x_1209_);
v___x_1211_ = lean_uint64_to_usize(v___x_1210_);
v___x_1212_ = lean_usize_add(v___x_1207_, v___x_1211_);
v___x_1213_ = lean_usize_add(v___x_1212_, v___x_1204_);
v___y_1188_ = v___y_1198_;
v___y_1189_ = v___x_1213_;
goto v___jp_1187_;
}
else
{
v___y_1188_ = v___y_1198_;
v___y_1189_ = v___x_1202_;
goto v___jp_1187_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_gcdLoop(lean_object* v_x_1229_, lean_object* v_x_1230_, lean_object* v_x_1231_){
_start:
{
lean_object* v_zero_1232_; uint8_t v_isZero_1233_; 
v_zero_1232_ = lean_unsigned_to_nat(0u);
v_isZero_1233_ = lean_nat_dec_eq(v_x_1229_, v_zero_1232_);
if (v_isZero_1233_ == 1)
{
lean_dec_ref(v_x_1231_);
lean_dec(v_x_1229_);
return v_x_1230_;
}
else
{
size_t v___x_1234_; size_t v___x_1235_; size_t v___x_1236_; size_t v___x_1237_; uint8_t v___x_1238_; 
v___x_1234_ = lean_sarray_size(v_x_1231_);
v___x_1235_ = ((size_t)3ULL);
v___x_1236_ = lean_usize_shift_right(v___x_1234_, v___x_1235_);
v___x_1237_ = ((size_t)0ULL);
v___x_1238_ = lean_usize_dec_eq(v___x_1236_, v___x_1237_);
if (v___x_1238_ == 0)
{
lean_object* v___x_1239_; lean_object* v_snd_1240_; lean_object* v_one_1241_; lean_object* v_n_1242_; 
lean_inc_ref(v_x_1231_);
v___x_1239_ = l_Nat_Big_divMod(v_x_1230_, v_x_1231_);
v_snd_1240_ = lean_ctor_get(v___x_1239_, 1);
lean_inc(v_snd_1240_);
lean_dec_ref(v___x_1239_);
v_one_1241_ = lean_unsigned_to_nat(1u);
v_n_1242_ = lean_nat_sub(v_x_1229_, v_one_1241_);
lean_dec(v_x_1229_);
v_x_1229_ = v_n_1242_;
v_x_1230_ = v_x_1231_;
v_x_1231_ = v_snd_1240_;
goto _start;
}
else
{
lean_dec_ref(v_x_1231_);
lean_dec(v_x_1229_);
return v_x_1230_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_gcd(lean_object* v_a_1244_, lean_object* v_b_1245_){
_start:
{
lean_object* v___x_1246_; lean_object* v___x_1247_; lean_object* v___x_1248_; lean_object* v___x_1249_; lean_object* v___x_1250_; lean_object* v___x_1251_; lean_object* v___x_1252_; lean_object* v___x_1253_; 
v___x_1246_ = lean_unsigned_to_nat(128u);
v___x_1247_ = l_Nat_Big_BigNat_n(v_a_1244_);
v___x_1248_ = l_Nat_Big_BigNat_n(v_b_1245_);
v___x_1249_ = lean_nat_add(v___x_1247_, v___x_1248_);
lean_dec(v___x_1248_);
lean_dec(v___x_1247_);
v___x_1250_ = lean_nat_mul(v___x_1246_, v___x_1249_);
lean_dec(v___x_1249_);
v___x_1251_ = lean_unsigned_to_nat(2u);
v___x_1252_ = lean_nat_add(v___x_1250_, v___x_1251_);
lean_dec(v___x_1250_);
v___x_1253_ = l_Nat_Big_gcdLoop(v___x_1252_, v_a_1244_, v_b_1245_);
return v___x_1253_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powModLoop(lean_object* v_e_1254_, lean_object* v_m_1255_, size_t v_nbits_1256_, size_t v_i_1257_, lean_object* v_base_1258_, lean_object* v_acc_1259_){
_start:
{
lean_object* v___y_1261_; uint64_t v___y_1271_; uint8_t v___x_1282_; 
v___x_1282_ = lean_usize_dec_lt(v_i_1257_, v_nbits_1256_);
if (v___x_1282_ == 0)
{
lean_dec_ref(v_base_1258_);
lean_dec_ref(v_m_1255_);
return v_acc_1259_;
}
else
{
size_t v___x_1283_; size_t v___x_1284_; size_t v___x_1285_; size_t v___x_1286_; size_t v___x_1287_; uint8_t v___x_1288_; 
v___x_1283_ = ((size_t)6ULL);
v___x_1284_ = lean_usize_shift_right(v_i_1257_, v___x_1283_);
v___x_1285_ = lean_sarray_size(v_e_1254_);
v___x_1286_ = ((size_t)3ULL);
v___x_1287_ = lean_usize_shift_right(v___x_1285_, v___x_1286_);
v___x_1288_ = lean_usize_dec_lt(v___x_1284_, v___x_1287_);
if (v___x_1288_ == 0)
{
uint64_t v___x_1289_; 
v___x_1289_ = 0ULL;
v___y_1271_ = v___x_1289_;
goto v___jp_1270_;
}
else
{
size_t v___x_1290_; uint64_t v___x_1291_; 
v___x_1290_ = lean_usize_shift_left(v___x_1284_, v___x_1286_);
v___x_1291_ = lean_byte_array_uget_uint64_le(v_e_1254_, v___x_1290_);
v___y_1271_ = v___x_1291_;
goto v___jp_1270_;
}
}
v___jp_1260_:
{
size_t v___x_1262_; size_t v___x_1263_; uint8_t v___x_1264_; 
v___x_1262_ = ((size_t)1ULL);
v___x_1263_ = lean_usize_add(v_i_1257_, v___x_1262_);
v___x_1264_ = lean_usize_dec_lt(v___x_1263_, v_nbits_1256_);
if (v___x_1264_ == 0)
{
v_i_1257_ = v___x_1263_;
v_acc_1259_ = v___y_1261_;
goto _start;
}
else
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v_snd_1268_; 
v___x_1266_ = l_Nat_Big_mul(v_base_1258_, v_base_1258_);
lean_dec_ref(v_base_1258_);
lean_inc_ref(v_m_1255_);
v___x_1267_ = l_Nat_Big_divMod(v___x_1266_, v_m_1255_);
v_snd_1268_ = lean_ctor_get(v___x_1267_, 1);
lean_inc(v_snd_1268_);
lean_dec_ref(v___x_1267_);
v_i_1257_ = v___x_1263_;
v_base_1258_ = v_snd_1268_;
v_acc_1259_ = v___y_1261_;
goto _start;
}
}
v___jp_1270_:
{
size_t v___x_1272_; size_t v___x_1273_; uint64_t v___x_1274_; uint64_t v___x_1275_; uint64_t v___x_1276_; uint64_t v_bit_1277_; uint8_t v___x_1278_; 
v___x_1272_ = ((size_t)63ULL);
v___x_1273_ = lean_usize_land(v_i_1257_, v___x_1272_);
v___x_1274_ = lean_usize_to_uint64(v___x_1273_);
v___x_1275_ = lean_uint64_shift_right(v___y_1271_, v___x_1274_);
v___x_1276_ = 1ULL;
v_bit_1277_ = lean_uint64_land(v___x_1275_, v___x_1276_);
v___x_1278_ = lean_uint64_dec_eq(v_bit_1277_, v___x_1276_);
if (v___x_1278_ == 0)
{
v___y_1261_ = v_acc_1259_;
goto v___jp_1260_;
}
else
{
lean_object* v___x_1279_; lean_object* v___x_1280_; lean_object* v_snd_1281_; 
v___x_1279_ = l_Nat_Big_mul(v_acc_1259_, v_base_1258_);
lean_dec_ref(v_acc_1259_);
lean_inc_ref(v_m_1255_);
v___x_1280_ = l_Nat_Big_divMod(v___x_1279_, v_m_1255_);
v_snd_1281_ = lean_ctor_get(v___x_1280_, 1);
lean_inc(v_snd_1281_);
lean_dec_ref(v___x_1280_);
v___y_1261_ = v_snd_1281_;
goto v___jp_1260_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powModLoop___boxed(lean_object* v_e_1292_, lean_object* v_m_1293_, lean_object* v_nbits_1294_, lean_object* v_i_1295_, lean_object* v_base_1296_, lean_object* v_acc_1297_){
_start:
{
size_t v_nbits_boxed_1298_; size_t v_i_boxed_1299_; lean_object* v_res_1300_; 
v_nbits_boxed_1298_ = lean_unbox_usize(v_nbits_1294_);
lean_dec(v_nbits_1294_);
v_i_boxed_1299_ = lean_unbox_usize(v_i_1295_);
lean_dec(v_i_1295_);
v_res_1300_ = l_Nat_Big_powModLoop(v_e_1292_, v_m_1293_, v_nbits_boxed_1298_, v_i_boxed_1299_, v_base_1296_, v_acc_1297_);
lean_dec_ref(v_e_1292_);
return v_res_1300_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powMod(lean_object* v_a_1301_, lean_object* v_e_1302_, lean_object* v_m_1303_){
_start:
{
size_t v___x_1304_; size_t v___x_1305_; size_t v___x_1306_; size_t v___x_1307_; uint8_t v___x_1308_; 
v___x_1304_ = lean_sarray_size(v_e_1302_);
v___x_1305_ = ((size_t)3ULL);
v___x_1306_ = lean_usize_shift_right(v___x_1304_, v___x_1305_);
v___x_1307_ = ((size_t)0ULL);
v___x_1308_ = lean_usize_dec_eq(v___x_1306_, v___x_1307_);
if (v___x_1308_ == 0)
{
lean_object* v___x_1309_; lean_object* v_snd_1310_; size_t v___x_1311_; size_t v___x_1312_; size_t v___x_1313_; uint64_t v___x_1314_; lean_object* v___x_1315_; lean_object* v___x_1316_; 
lean_inc_ref(v_m_1303_);
v___x_1309_ = l_Nat_Big_divMod(v_a_1301_, v_m_1303_);
v_snd_1310_ = lean_ctor_get(v___x_1309_, 1);
lean_inc(v_snd_1310_);
lean_dec_ref(v___x_1309_);
v___x_1311_ = l_Nat_Big_log2(v_e_1302_);
v___x_1312_ = ((size_t)1ULL);
v___x_1313_ = lean_usize_add(v___x_1311_, v___x_1312_);
v___x_1314_ = 1ULL;
v___x_1315_ = l_Nat_Big_ofUInt64(v___x_1314_);
v___x_1316_ = l_Nat_Big_powModLoop(v_e_1302_, v_m_1303_, v___x_1313_, v___x_1307_, v_snd_1310_, v___x_1315_);
return v___x_1316_;
}
else
{
uint64_t v___x_1317_; lean_object* v___x_1318_; 
lean_dec_ref(v_m_1303_);
lean_dec_ref(v_a_1301_);
v___x_1317_ = 1ULL;
v___x_1318_ = l_Nat_Big_ofUInt64(v___x_1317_);
return v___x_1318_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powMod___boxed(lean_object* v_a_1319_, lean_object* v_e_1320_, lean_object* v_m_1321_){
_start:
{
lean_object* v_res_1322_; 
v_res_1322_ = l_Nat_Big_powMod(v_a_1319_, v_e_1320_, v_m_1321_);
lean_dec_ref(v_e_1320_);
return v_res_1322_;
}
}
static lean_object* _init_l_Nat_Big_decimalBasecaseDigits(void){
_start:
{
lean_object* v___x_1323_; 
v___x_1323_ = lean_unsigned_to_nat(64u);
return v___x_1323_;
}
}
static lean_object* _init_l_Nat_Big_decimalSplitDigits(void){
_start:
{
lean_object* v___x_1324_; 
v___x_1324_ = lean_unsigned_to_nat(160u);
return v___x_1324_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_decimalPows(lean_object* v_n_1325_, lean_object* v_x_1326_, lean_object* v_x_1327_){
_start:
{
lean_object* v_zero_1328_; uint8_t v_isZero_1329_; 
v_zero_1328_ = lean_unsigned_to_nat(0u);
v_isZero_1329_ = lean_nat_dec_eq(v_x_1326_, v_zero_1328_);
if (v_isZero_1329_ == 1)
{
lean_dec(v_x_1326_);
return v_x_1327_;
}
else
{
lean_object* v___x_1330_; lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v_p_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; uint8_t v___x_1338_; 
v___x_1330_ = l_Nat_Big_BigNat_instInhabited;
v___x_1331_ = lean_array_get_size(v_x_1327_);
v___x_1332_ = lean_unsigned_to_nat(1u);
v___x_1333_ = lean_nat_sub(v___x_1331_, v___x_1332_);
v_p_1334_ = lean_array_get_borrowed(v___x_1330_, v_x_1327_, v___x_1333_);
lean_dec(v___x_1333_);
v___x_1335_ = lean_unsigned_to_nat(2u);
v___x_1336_ = l_Nat_Big_BigNat_n(v_p_1334_);
v___x_1337_ = lean_nat_mul(v___x_1335_, v___x_1336_);
lean_dec(v___x_1336_);
v___x_1338_ = lean_nat_dec_le(v___x_1337_, v_n_1325_);
if (v___x_1338_ == 0)
{
lean_dec(v___x_1337_);
lean_dec(v_x_1326_);
return v_x_1327_;
}
else
{
lean_object* v_n_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___y_1344_; lean_object* v___x_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; 
v_n_1339_ = lean_nat_sub(v_x_1326_, v___x_1332_);
lean_dec(v_x_1326_);
v___x_1340_ = lean_nat_add(v___x_1337_, v___x_1332_);
lean_dec(v___x_1337_);
v___x_1341_ = lean_unsigned_to_nat(8u);
v___x_1342_ = lean_nat_mul(v___x_1340_, v___x_1341_);
lean_dec(v___x_1340_);
v___x_1349_ = l_System_Platform_numBits;
v___x_1350_ = lean_unsigned_to_nat(64u);
v___x_1351_ = lean_nat_dec_eq(v___x_1349_, v___x_1350_);
if (v___x_1351_ == 0)
{
lean_object* v___x_1352_; 
v___x_1352_ = lean_unsigned_to_nat(268435456u);
v___y_1344_ = v___x_1352_;
goto v___jp_1343_;
}
else
{
lean_object* v___x_1353_; 
v___x_1353_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1344_ = v___x_1353_;
goto v___jp_1343_;
}
v___jp_1343_:
{
uint8_t v___x_1345_; 
v___x_1345_ = lean_nat_dec_le(v___x_1342_, v___y_1344_);
lean_dec(v___y_1344_);
lean_dec(v___x_1342_);
if (v___x_1345_ == 0)
{
lean_dec(v_n_1339_);
return v_x_1327_;
}
else
{
lean_object* v___x_1346_; lean_object* v___x_1347_; 
v___x_1346_ = l_Nat_Big_mul(v_p_1334_, v_p_1334_);
v___x_1347_ = lean_array_push(v_x_1327_, v___x_1346_);
v_x_1326_ = v_n_1339_;
v_x_1327_ = v___x_1347_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_decimalPows___boxed(lean_object* v_n_1354_, lean_object* v_x_1355_, lean_object* v_x_1356_){
_start:
{
lean_object* v_res_1357_; 
v_res_1357_ = l_Nat_Big_decimalPows(v_n_1354_, v_x_1355_, v_x_1356_);
lean_dec(v_n_1354_);
return v_res_1357_;
}
}
static lean_object* _init_l_Nat_Big_chunksPadded___boxed__const__1(void){
_start:
{
uint32_t v___x_1358_; lean_object* v___x_1359_; 
v___x_1358_ = 0;
v___x_1359_ = lean_box_uint32(v___x_1358_);
return v___x_1359_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_chunksPadded(lean_object* v_a_1360_, lean_object* v_len_1361_, lean_object* v_acc_1362_){
_start:
{
lean_object* v___x_1363_; lean_object* v_target_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; lean_object* v___x_1367_; lean_object* v_acc_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; 
v___x_1363_ = lean_array_get_size(v_acc_1362_);
v_target_1364_ = lean_nat_add(v___x_1363_, v_len_1361_);
v___x_1365_ = lean_unsigned_to_nat(2u);
v___x_1366_ = l_Nat_Big_BigNat_n(v_a_1360_);
v___x_1367_ = lean_nat_mul(v___x_1365_, v___x_1366_);
lean_dec(v___x_1366_);
v_acc_1368_ = l_Nat_Big_chunksLoop(v___x_1367_, v_a_1360_, v_acc_1362_);
v___x_1369_ = lean_array_get_size(v_acc_1368_);
v___x_1370_ = lean_nat_sub(v_target_1364_, v___x_1369_);
lean_dec(v_target_1364_);
v___x_1371_ = l_Nat_Big_chunksPadded___boxed__const__1;
v___x_1372_ = lean_mk_array(v___x_1370_, v___x_1371_);
v___x_1373_ = l_Array_append___redArg(v_acc_1368_, v___x_1372_);
lean_dec_ref(v___x_1372_);
return v___x_1373_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_chunksPadded___boxed(lean_object* v_a_1374_, lean_object* v_len_1375_, lean_object* v_acc_1376_){
_start:
{
lean_object* v_res_1377_; 
v_res_1377_ = l_Nat_Big_chunksPadded(v_a_1374_, v_len_1375_, v_acc_1376_);
lean_dec(v_len_1375_);
return v_res_1377_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_chunksRec(lean_object* v_pows_1378_, lean_object* v_x_1379_, lean_object* v_x_1380_, lean_object* v_x_1381_, lean_object* v_x_1382_){
_start:
{
lean_object* v_zero_1383_; uint8_t v_isZero_1384_; 
v_zero_1383_ = lean_unsigned_to_nat(0u);
v_isZero_1384_ = lean_nat_dec_eq(v_x_1379_, v_zero_1383_);
if (v_isZero_1384_ == 1)
{
lean_object* v___x_1385_; 
lean_dec(v_x_1379_);
v___x_1385_ = l_Nat_Big_chunksPadded(v_x_1380_, v_x_1381_, v_x_1382_);
lean_dec(v_x_1381_);
return v___x_1385_;
}
else
{
lean_object* v_one_1386_; lean_object* v_n_1387_; lean_object* v___x_1388_; uint8_t v___x_1389_; 
v_one_1386_ = lean_unsigned_to_nat(1u);
v_n_1387_ = lean_nat_sub(v_x_1379_, v_one_1386_);
lean_dec(v_x_1379_);
v___x_1388_ = lean_array_get_size(v_pows_1378_);
v___x_1389_ = lean_nat_dec_lt(v_n_1387_, v___x_1388_);
if (v___x_1389_ == 0)
{
lean_object* v___x_1390_; 
lean_dec(v_n_1387_);
v___x_1390_ = l_Nat_Big_chunksPadded(v_x_1380_, v_x_1381_, v_x_1382_);
lean_dec(v_x_1381_);
return v___x_1390_;
}
else
{
lean_object* v___x_1391_; lean_object* v___x_1392_; uint8_t v___x_1393_; 
v___x_1391_ = lean_unsigned_to_nat(64u);
v___x_1392_ = l_Nat_Big_BigNat_n(v_x_1380_);
v___x_1393_ = lean_nat_dec_le(v___x_1391_, v___x_1392_);
if (v___x_1393_ == 0)
{
lean_object* v___x_1394_; 
lean_dec(v___x_1392_);
lean_dec(v_n_1387_);
v___x_1394_ = l_Nat_Big_chunksPadded(v_x_1380_, v_x_1381_, v_x_1382_);
lean_dec(v_x_1381_);
return v___x_1394_;
}
else
{
lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___y_1400_; lean_object* v___x_1418_; uint8_t v___x_1419_; 
v___x_1395_ = lean_unsigned_to_nat(3u);
v___x_1396_ = lean_nat_add(v___x_1392_, v___x_1395_);
lean_dec(v___x_1392_);
v___x_1397_ = lean_unsigned_to_nat(8u);
v___x_1398_ = lean_nat_mul(v___x_1396_, v___x_1397_);
lean_dec(v___x_1396_);
v___x_1418_ = l_System_Platform_numBits;
v___x_1419_ = lean_nat_dec_eq(v___x_1418_, v___x_1391_);
if (v___x_1419_ == 0)
{
lean_object* v___x_1420_; 
v___x_1420_ = lean_unsigned_to_nat(268435456u);
v___y_1400_ = v___x_1420_;
goto v___jp_1399_;
}
else
{
lean_object* v___x_1421_; 
v___x_1421_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1400_ = v___x_1421_;
goto v___jp_1399_;
}
v___jp_1399_:
{
uint8_t v___x_1401_; 
v___x_1401_ = lean_nat_dec_le(v___x_1398_, v___y_1400_);
lean_dec(v___y_1400_);
lean_dec(v___x_1398_);
if (v___x_1401_ == 0)
{
lean_object* v___x_1402_; 
lean_dec(v_n_1387_);
v___x_1402_ = l_Nat_Big_chunksPadded(v_x_1380_, v_x_1381_, v_x_1382_);
lean_dec(v_x_1381_);
return v___x_1402_;
}
else
{
lean_object* v___x_1403_; lean_object* v_p_1404_; lean_object* v_fst_1405_; lean_object* v_snd_1406_; size_t v___x_1407_; size_t v___x_1408_; size_t v___x_1409_; size_t v___x_1410_; uint8_t v___x_1411_; 
v___x_1403_ = lean_array_fget_borrowed(v_pows_1378_, v_n_1387_);
lean_inc(v___x_1403_);
v_p_1404_ = l_Nat_Big_divMod(v_x_1380_, v___x_1403_);
v_fst_1405_ = lean_ctor_get(v_p_1404_, 0);
lean_inc(v_fst_1405_);
v_snd_1406_ = lean_ctor_get(v_p_1404_, 1);
lean_inc(v_snd_1406_);
lean_dec_ref(v_p_1404_);
v___x_1407_ = lean_sarray_size(v_fst_1405_);
v___x_1408_ = ((size_t)3ULL);
v___x_1409_ = lean_usize_shift_right(v___x_1407_, v___x_1408_);
v___x_1410_ = ((size_t)0ULL);
v___x_1411_ = lean_usize_dec_eq(v___x_1409_, v___x_1410_);
if (v___x_1411_ == 0)
{
lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1412_ = lean_unsigned_to_nat(2u);
v___x_1413_ = lean_nat_pow(v___x_1412_, v_n_1387_);
v___x_1414_ = lean_nat_sub(v_x_1381_, v___x_1413_);
lean_dec(v_x_1381_);
lean_inc(v_n_1387_);
v___x_1415_ = l_Nat_Big_chunksRec(v_pows_1378_, v_n_1387_, v_snd_1406_, v___x_1413_, v_x_1382_);
v_x_1379_ = v_n_1387_;
v_x_1380_ = v_fst_1405_;
v_x_1381_ = v___x_1414_;
v_x_1382_ = v___x_1415_;
goto _start;
}
else
{
lean_dec(v_fst_1405_);
v_x_1379_ = v_n_1387_;
v_x_1380_ = v_snd_1406_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_chunksRec___boxed(lean_object* v_pows_1422_, lean_object* v_x_1423_, lean_object* v_x_1424_, lean_object* v_x_1425_, lean_object* v_x_1426_){
_start:
{
lean_object* v_res_1427_; 
v_res_1427_ = l_Nat_Big_chunksRec(v_pows_1422_, v_x_1423_, v_x_1424_, v_x_1425_, v_x_1426_);
lean_dec_ref(v_pows_1422_);
return v_res_1427_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_toDecimal(lean_object* v_a_1428_){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; uint8_t v___x_1431_; 
v___x_1429_ = l_Nat_Big_BigNat_n(v_a_1428_);
v___x_1430_ = lean_unsigned_to_nat(160u);
v___x_1431_ = lean_nat_dec_lt(v___x_1429_, v___x_1430_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; uint64_t v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v_pows_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1432_ = lean_unsigned_to_nat(64u);
v___x_1433_ = 1000000000ULL;
v___x_1434_ = l_Nat_Big_ofUInt64(v___x_1433_);
v___x_1435_ = lean_unsigned_to_nat(1u);
v___x_1436_ = lean_mk_empty_array_with_capacity(v___x_1435_);
v___x_1437_ = lean_array_push(v___x_1436_, v___x_1434_);
v_pows_1438_ = l_Nat_Big_decimalPows(v___x_1429_, v___x_1432_, v___x_1437_);
lean_dec(v___x_1429_);
v___x_1439_ = lean_array_get_size(v_pows_1438_);
v___x_1440_ = lean_unsigned_to_nat(0u);
v___x_1441_ = lean_mk_empty_array_with_capacity(v___x_1440_);
v___x_1442_ = l_Nat_Big_chunksRec(v_pows_1438_, v___x_1439_, v_a_1428_, v___x_1440_, v___x_1441_);
lean_dec_ref(v_pows_1438_);
v___x_1443_ = l_Nat_Big_renderDecimal(v___x_1442_);
return v___x_1443_;
}
else
{
lean_object* v___x_1444_; lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; 
v___x_1444_ = lean_unsigned_to_nat(2u);
v___x_1445_ = lean_nat_mul(v___x_1444_, v___x_1429_);
lean_dec(v___x_1429_);
v___x_1446_ = lean_unsigned_to_nat(0u);
v___x_1447_ = lean_mk_empty_array_with_capacity(v___x_1446_);
v___x_1448_ = l_Nat_Big_chunksLoop(v___x_1445_, v_a_1428_, v___x_1447_);
v___x_1449_ = l_Nat_Big_renderDecimal(v___x_1448_);
return v___x_1449_;
}
}
}
static lean_object* _init_l_Nat_Big_parseBasecaseDigits(void){
_start:
{
lean_object* v___x_1450_; 
v___x_1450_ = lean_unsigned_to_nat(1024u);
return v___x_1450_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_parsePows(lean_object* v_len_1451_, lean_object* v_x_1452_, lean_object* v_x_1453_){
_start:
{
lean_object* v_zero_1454_; uint8_t v_isZero_1455_; 
v_zero_1454_ = lean_unsigned_to_nat(0u);
v_isZero_1455_ = lean_nat_dec_eq(v_x_1452_, v_zero_1454_);
if (v_isZero_1455_ == 1)
{
lean_dec(v_x_1452_);
return v_x_1453_;
}
else
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v___x_1456_ = lean_unsigned_to_nat(9u);
v___x_1457_ = lean_array_get_size(v_x_1453_);
v___x_1458_ = lean_nat_shiftl(v___x_1456_, v___x_1457_);
v___x_1459_ = lean_nat_dec_lt(v___x_1458_, v_len_1451_);
lean_dec(v___x_1458_);
if (v___x_1459_ == 0)
{
lean_dec(v_x_1452_);
return v_x_1453_;
}
else
{
lean_object* v___x_1460_; lean_object* v_one_1461_; lean_object* v_n_1462_; lean_object* v___x_1463_; lean_object* v_p_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; lean_object* v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___y_1472_; lean_object* v___x_1477_; lean_object* v___x_1478_; uint8_t v___x_1479_; 
v___x_1460_ = l_Nat_Big_BigNat_instInhabited;
v_one_1461_ = lean_unsigned_to_nat(1u);
v_n_1462_ = lean_nat_sub(v_x_1452_, v_one_1461_);
lean_dec(v_x_1452_);
v___x_1463_ = lean_nat_sub(v___x_1457_, v_one_1461_);
v_p_1464_ = lean_array_get_borrowed(v___x_1460_, v_x_1453_, v___x_1463_);
lean_dec(v___x_1463_);
v___x_1465_ = lean_unsigned_to_nat(2u);
v___x_1466_ = l_Nat_Big_BigNat_n(v_p_1464_);
v___x_1467_ = lean_nat_mul(v___x_1465_, v___x_1466_);
lean_dec(v___x_1466_);
v___x_1468_ = lean_nat_add(v___x_1467_, v_one_1461_);
lean_dec(v___x_1467_);
v___x_1469_ = lean_unsigned_to_nat(8u);
v___x_1470_ = lean_nat_mul(v___x_1468_, v___x_1469_);
lean_dec(v___x_1468_);
v___x_1477_ = l_System_Platform_numBits;
v___x_1478_ = lean_unsigned_to_nat(64u);
v___x_1479_ = lean_nat_dec_eq(v___x_1477_, v___x_1478_);
if (v___x_1479_ == 0)
{
lean_object* v___x_1480_; 
v___x_1480_ = lean_unsigned_to_nat(268435456u);
v___y_1472_ = v___x_1480_;
goto v___jp_1471_;
}
else
{
lean_object* v___x_1481_; 
v___x_1481_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1472_ = v___x_1481_;
goto v___jp_1471_;
}
v___jp_1471_:
{
uint8_t v___x_1473_; 
v___x_1473_ = lean_nat_dec_le(v___x_1470_, v___y_1472_);
lean_dec(v___y_1472_);
lean_dec(v___x_1470_);
if (v___x_1473_ == 0)
{
lean_dec(v_n_1462_);
return v_x_1453_;
}
else
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = l_Nat_Big_mul(v_p_1464_, v_p_1464_);
v___x_1475_ = lean_array_push(v_x_1453_, v___x_1474_);
v_x_1452_ = v_n_1462_;
v_x_1453_ = v___x_1475_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_parsePows___boxed(lean_object* v_len_1482_, lean_object* v_x_1483_, lean_object* v_x_1484_){
_start:
{
lean_object* v_res_1485_; 
v_res_1485_ = l_Nat_Big_parsePows(v_len_1482_, v_x_1483_, v_x_1484_);
lean_dec(v_len_1482_);
return v_res_1485_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsRec(lean_object* v_pows_1486_, lean_object* v_b_1487_, lean_object* v_x_1488_, lean_object* v_x_1489_, lean_object* v_x_1490_){
_start:
{
lean_object* v_zero_1491_; uint8_t v_isZero_1492_; 
v_zero_1491_ = lean_unsigned_to_nat(0u);
v_isZero_1492_ = lean_nat_dec_eq(v_x_1488_, v_zero_1491_);
if (v_isZero_1492_ == 1)
{
lean_object* v___x_1493_; 
lean_dec(v_x_1488_);
v___x_1493_ = l_Nat_Big_ofDigits(v_b_1487_, v_x_1489_, v_x_1490_);
return v___x_1493_;
}
else
{
lean_object* v_one_1494_; lean_object* v_n_1495_; lean_object* v___x_1496_; uint8_t v___x_1497_; 
v_one_1494_ = lean_unsigned_to_nat(1u);
v_n_1495_ = lean_nat_sub(v_x_1488_, v_one_1494_);
lean_dec(v_x_1488_);
v___x_1496_ = lean_array_get_size(v_pows_1486_);
v___x_1497_ = lean_nat_dec_lt(v_n_1495_, v___x_1496_);
if (v___x_1497_ == 0)
{
lean_object* v___x_1498_; 
lean_dec(v_n_1495_);
v___x_1498_ = l_Nat_Big_ofDigits(v_b_1487_, v_x_1489_, v_x_1490_);
return v___x_1498_;
}
else
{
lean_object* v___x_1499_; uint8_t v___x_1500_; 
v___x_1499_ = lean_unsigned_to_nat(1024u);
v___x_1500_ = lean_nat_dec_lt(v___x_1499_, v_x_1490_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; 
lean_dec(v_n_1495_);
v___x_1501_ = l_Nat_Big_ofDigits(v_b_1487_, v_x_1489_, v_x_1490_);
return v___x_1501_;
}
else
{
lean_object* v___x_1502_; lean_object* v_l_1503_; uint8_t v___x_1504_; 
v___x_1502_ = lean_unsigned_to_nat(9u);
v_l_1503_ = lean_nat_shiftl(v___x_1502_, v_n_1495_);
v___x_1504_ = lean_nat_dec_lt(v_l_1503_, v_x_1490_);
if (v___x_1504_ == 0)
{
lean_dec(v_l_1503_);
v_x_1488_ = v_n_1495_;
goto _start;
}
else
{
lean_object* v___x_1506_; lean_object* v_hi_1507_; lean_object* v___x_1508_; lean_object* v_lw_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___y_1521_; lean_object* v___x_1526_; lean_object* v___x_1527_; uint8_t v___x_1528_; 
v___x_1506_ = lean_nat_sub(v_x_1490_, v_l_1503_);
lean_inc(v_x_1489_);
lean_inc_n(v_n_1495_, 2);
v_hi_1507_ = l_Nat_Big_ofDigitsRec(v_pows_1486_, v_b_1487_, v_n_1495_, v_x_1489_, v___x_1506_);
v___x_1508_ = lean_nat_add(v_x_1489_, v___x_1506_);
lean_dec(v___x_1506_);
v_lw_1509_ = l_Nat_Big_ofDigitsRec(v_pows_1486_, v_b_1487_, v_n_1495_, v___x_1508_, v_l_1503_);
lean_dec(v_l_1503_);
v___x_1510_ = l_Nat_Big_BigNat_n(v_hi_1507_);
v___x_1511_ = lean_array_fget_borrowed(v_pows_1486_, v_n_1495_);
lean_dec(v_n_1495_);
v___x_1512_ = l_Nat_Big_BigNat_n(v___x_1511_);
v___x_1513_ = lean_nat_add(v___x_1510_, v___x_1512_);
lean_dec(v___x_1512_);
lean_dec(v___x_1510_);
v___x_1514_ = l_Nat_Big_BigNat_n(v_lw_1509_);
v___x_1515_ = lean_nat_add(v___x_1513_, v___x_1514_);
lean_dec(v___x_1514_);
lean_dec(v___x_1513_);
v___x_1516_ = lean_unsigned_to_nat(2u);
v___x_1517_ = lean_nat_add(v___x_1515_, v___x_1516_);
lean_dec(v___x_1515_);
v___x_1518_ = lean_unsigned_to_nat(8u);
v___x_1519_ = lean_nat_mul(v___x_1517_, v___x_1518_);
lean_dec(v___x_1517_);
v___x_1526_ = l_System_Platform_numBits;
v___x_1527_ = lean_unsigned_to_nat(64u);
v___x_1528_ = lean_nat_dec_eq(v___x_1526_, v___x_1527_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; 
v___x_1529_ = lean_unsigned_to_nat(268435456u);
v___y_1521_ = v___x_1529_;
goto v___jp_1520_;
}
else
{
lean_object* v___x_1530_; 
v___x_1530_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_1521_ = v___x_1530_;
goto v___jp_1520_;
}
v___jp_1520_:
{
uint8_t v___x_1522_; 
v___x_1522_ = lean_nat_dec_le(v___x_1519_, v___y_1521_);
lean_dec(v___y_1521_);
lean_dec(v___x_1519_);
if (v___x_1522_ == 0)
{
lean_object* v___x_1523_; 
lean_dec_ref(v_lw_1509_);
lean_dec_ref(v_hi_1507_);
v___x_1523_ = l_Nat_Big_ofDigits(v_b_1487_, v_x_1489_, v_x_1490_);
return v___x_1523_;
}
else
{
lean_object* v___x_1524_; lean_object* v___x_1525_; 
lean_dec(v_x_1489_);
v___x_1524_ = l_Nat_Big_mul(v_hi_1507_, v___x_1511_);
lean_dec_ref(v_hi_1507_);
v___x_1525_ = l_Nat_Big_add(v___x_1524_, v_lw_1509_);
lean_dec_ref(v_lw_1509_);
lean_dec_ref(v___x_1524_);
return v___x_1525_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsRec___boxed(lean_object* v_pows_1531_, lean_object* v_b_1532_, lean_object* v_x_1533_, lean_object* v_x_1534_, lean_object* v_x_1535_){
_start:
{
lean_object* v_res_1536_; 
v_res_1536_ = l_Nat_Big_ofDigitsRec(v_pows_1531_, v_b_1532_, v_x_1533_, v_x_1534_, v_x_1535_);
lean_dec(v_x_1535_);
lean_dec_ref(v_b_1532_);
lean_dec_ref(v_pows_1531_);
return v_res_1536_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsDC(lean_object* v_b_1537_, lean_object* v_lo_1538_, lean_object* v_len_1539_){
_start:
{
lean_object* v___x_1540_; uint8_t v___x_1541_; 
v___x_1540_ = lean_unsigned_to_nat(1024u);
v___x_1541_ = lean_nat_dec_le(v_len_1539_, v___x_1540_);
if (v___x_1541_ == 0)
{
lean_object* v___x_1542_; uint64_t v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; lean_object* v_pows_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1542_ = lean_unsigned_to_nat(64u);
v___x_1543_ = 1000000000ULL;
v___x_1544_ = l_Nat_Big_ofUInt64(v___x_1543_);
v___x_1545_ = lean_unsigned_to_nat(1u);
v___x_1546_ = lean_mk_empty_array_with_capacity(v___x_1545_);
v___x_1547_ = lean_array_push(v___x_1546_, v___x_1544_);
v_pows_1548_ = l_Nat_Big_parsePows(v_len_1539_, v___x_1542_, v___x_1547_);
v___x_1549_ = lean_array_get_size(v_pows_1548_);
v___x_1550_ = l_Nat_Big_ofDigitsRec(v_pows_1548_, v_b_1537_, v___x_1549_, v_lo_1538_, v_len_1539_);
lean_dec_ref(v_pows_1548_);
return v___x_1550_;
}
else
{
lean_object* v___x_1551_; 
v___x_1551_ = l_Nat_Big_ofDigits(v_b_1537_, v_lo_1538_, v_len_1539_);
return v___x_1551_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_ofDigitsDC___boxed(lean_object* v_b_1552_, lean_object* v_lo_1553_, lean_object* v_len_1554_){
_start:
{
lean_object* v_res_1555_; 
v_res_1555_ = l_Nat_Big_ofDigitsDC(v_b_1552_, v_lo_1553_, v_len_1554_);
lean_dec(v_len_1554_);
lean_dec_ref(v_b_1552_);
return v_res_1555_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Big_Mul(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Nat_Big_Div(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Big_Mul(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Nat_Big_decimalBasecaseDigits = _init_l_Nat_Big_decimalBasecaseDigits();
lean_mark_persistent(l_Nat_Big_decimalBasecaseDigits);
l_Nat_Big_decimalSplitDigits = _init_l_Nat_Big_decimalSplitDigits();
lean_mark_persistent(l_Nat_Big_decimalSplitDigits);
l_Nat_Big_chunksPadded___boxed__const__1 = _init_l_Nat_Big_chunksPadded___boxed__const__1();
lean_mark_persistent(l_Nat_Big_chunksPadded___boxed__const__1);
l_Nat_Big_parseBasecaseDigits = _init_l_Nat_Big_parseBasecaseDigits();
lean_mark_persistent(l_Nat_Big_parseBasecaseDigits);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Nat_Big_Div(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Big_Mul(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Nat_Big_Div(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Big_Mul(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Big_Div(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Nat_Big_Div(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Nat_Big_Div(builtin);
}
#ifdef __cplusplus
}
#endif
