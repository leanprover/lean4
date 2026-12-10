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
uint64_t lean_uint32_to_uint64(uint32_t);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_shift_left(size_t, size_t);
uint32_t lean_byte_array_uget_uint32_le(lean_object*, size_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint32_t lean_uint64_to_uint32(uint64_t);
lean_object* lean_byte_array_uset_uint32_le(lean_object*, size_t, uint32_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
lean_object* l_Nat_Big_shlLoop___redArg(lean_object*, size_t, size_t, uint32_t, size_t, uint32_t, lean_object*);
lean_object* l_Nat_Big_copyLoop___redArg(lean_object*, size_t, size_t, size_t, lean_object*);
lean_object* l_Nat_Big_ofUInt64(uint64_t);
lean_object* l_Nat_Big_shiftLeft(lean_object*, size_t);
uint64_t lean_uint64_sub(uint64_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
uint8_t lean_uint64_dec_le(uint64_t, uint64_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
uint32_t lean_uint32_log2(uint32_t);
size_t lean_uint32_to_usize(uint32_t);
lean_object* l_Nat_Big_BigNat_n(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t l_Nat_Big_cmp(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_bignum_panic_out_of_memory(lean_object*);
size_t l_Nat_Big_BigNat_topNonzero___redArg(lean_object*, size_t);
uint32_t lean_uint32_sub(uint32_t, uint32_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_div(uint64_t, uint64_t);
uint64_t lean_uint64_mod(uint64_t, uint64_t);
lean_object* l_Nat_Big_shrLoop___redArg(lean_object*, size_t, size_t, uint32_t, size_t, lean_object*);
extern lean_object* l_System_Platform_numBits;
lean_object* l_Nat_Big_divModSmall(lean_object*, uint32_t);
lean_object* l_Nat_Big_mul(lean_object*, lean_object*);
lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Nat_Big_add(lean_object*, lean_object*);
lean_object* l_Nat_Big_shiftRight(lean_object*, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint32_t lean_usize_to_uint32(size_t);
uint32_t lean_uint32_shift_right(uint32_t, uint32_t);
uint32_t lean_uint32_land(uint32_t, uint32_t);
size_t l_Nat_Big_log2(lean_object*);
LEAN_EXPORT uint64_t l_Nat_Big_BASE;
LEAN_EXPORT uint64_t l_Nat_Big_recheck(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* l_Nat_Big_recheck___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor(lean_object*, size_t, lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend(lean_object*, size_t, lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg(lean_object*, size_t, uint32_t);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem(lean_object*, size_t, lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg(lean_object*, lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore(lean_object*, lean_object*, lean_object*, uint32_t, lean_object*, lean_object*);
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
static uint64_t _init_l_Nat_Big_BASE(void){
_start:
{
uint64_t v___x_1_; 
v___x_1_ = 4294967296ULL;
return v___x_1_;
}
}
LEAN_EXPORT uint64_t l_Nat_Big_recheck(uint64_t v_qh_2_, uint64_t v_rh_3_, uint64_t v_vtop_4_, uint64_t v_vsec_5_, uint64_t v_unext_6_){
_start:
{
uint64_t v___x_7_; uint8_t v___x_14_; 
v___x_7_ = 4294967296ULL;
v___x_14_ = lean_uint64_dec_le(v___x_7_, v_qh_2_);
if (v___x_14_ == 0)
{
uint64_t v___x_15_; uint64_t v___x_16_; uint64_t v___x_17_; uint64_t v___x_18_; uint8_t v___x_19_; 
v___x_15_ = 32ULL;
v___x_16_ = lean_uint64_shift_left(v_rh_3_, v___x_15_);
v___x_17_ = lean_uint64_add(v___x_16_, v_unext_6_);
v___x_18_ = lean_uint64_mul(v_qh_2_, v_vsec_5_);
v___x_19_ = lean_uint64_dec_lt(v___x_17_, v___x_18_);
if (v___x_19_ == 0)
{
return v_qh_2_;
}
else
{
goto v___jp_8_;
}
}
else
{
goto v___jp_8_;
}
v___jp_8_:
{
uint64_t v___x_9_; uint64_t v_qh_x27_10_; uint64_t v_rh_x27_11_; uint8_t v___x_12_; 
v___x_9_ = 1ULL;
v_qh_x27_10_ = lean_uint64_sub(v_qh_2_, v___x_9_);
v_rh_x27_11_ = lean_uint64_add(v_rh_3_, v_vtop_4_);
v___x_12_ = lean_uint64_dec_lt(v_rh_x27_11_, v___x_7_);
if (v___x_12_ == 0)
{
return v_qh_x27_10_;
}
else
{
v_qh_2_ = v_qh_x27_10_;
v_rh_3_ = v_rh_x27_11_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_recheck___boxed(lean_object* v_qh_20_, lean_object* v_rh_21_, lean_object* v_vtop_22_, lean_object* v_vsec_23_, lean_object* v_unext_24_){
_start:
{
uint64_t v_qh_boxed_25_; uint64_t v_rh_boxed_26_; uint64_t v_vtop_boxed_27_; uint64_t v_vsec_boxed_28_; uint64_t v_unext_boxed_29_; uint64_t v_res_30_; lean_object* v_r_31_; 
v_qh_boxed_25_ = lean_unbox_uint64(v_qh_20_);
lean_dec_ref(v_qh_20_);
v_rh_boxed_26_ = lean_unbox_uint64(v_rh_21_);
lean_dec_ref(v_rh_21_);
v_vtop_boxed_27_ = lean_unbox_uint64(v_vtop_22_);
lean_dec_ref(v_vtop_22_);
v_vsec_boxed_28_ = lean_unbox_uint64(v_vsec_23_);
lean_dec_ref(v_vsec_23_);
v_unext_boxed_29_ = lean_unbox_uint64(v_unext_24_);
lean_dec_ref(v_unext_24_);
v_res_30_ = l_Nat_Big_recheck(v_qh_boxed_25_, v_rh_boxed_26_, v_vtop_boxed_27_, v_vsec_boxed_28_, v_unext_boxed_29_);
v_r_31_ = lean_box_uint64(v_res_30_);
return v_r_31_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___redArg(uint64_t v_q_32_, lean_object* v_v_33_, size_t v_n_34_, size_t v_i_35_, uint64_t v_k_36_, lean_object* v_ms_37_){
_start:
{
uint8_t v___x_38_; 
v___x_38_ = lean_usize_dec_lt(v_i_35_, v_n_34_);
if (v___x_38_ == 0)
{
uint32_t v___x_39_; size_t v___x_40_; size_t v___x_41_; lean_object* v___x_42_; 
v___x_39_ = lean_uint64_to_uint32(v_k_36_);
v___x_40_ = ((size_t)2ULL);
v___x_41_ = lean_usize_shift_left(v_n_34_, v___x_40_);
v___x_42_ = lean_byte_array_uset_uint32_le(v_ms_37_, v___x_41_, v___x_39_);
return v___x_42_;
}
else
{
size_t v___x_43_; size_t v___x_44_; uint32_t v___x_45_; uint64_t v___x_46_; uint64_t v___x_47_; uint64_t v_t_48_; size_t v___x_49_; size_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint32_t v___x_53_; lean_object* v___x_54_; 
v___x_43_ = ((size_t)2ULL);
v___x_44_ = lean_usize_shift_left(v_i_35_, v___x_43_);
v___x_45_ = lean_byte_array_uget_uint32_le(v_v_33_, v___x_44_);
v___x_46_ = lean_uint32_to_uint64(v___x_45_);
v___x_47_ = lean_uint64_mul(v_q_32_, v___x_46_);
v_t_48_ = lean_uint64_add(v___x_47_, v_k_36_);
v___x_49_ = ((size_t)1ULL);
v___x_50_ = lean_usize_add(v_i_35_, v___x_49_);
v___x_51_ = 32ULL;
v___x_52_ = lean_uint64_shift_right(v_t_48_, v___x_51_);
v___x_53_ = lean_uint64_to_uint32(v_t_48_);
v___x_54_ = lean_byte_array_uset_uint32_le(v_ms_37_, v___x_44_, v___x_53_);
v_i_35_ = v___x_50_;
v_k_36_ = v___x_52_;
v_ms_37_ = v___x_54_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___redArg___boxed(lean_object* v_q_56_, lean_object* v_v_57_, lean_object* v_n_58_, lean_object* v_i_59_, lean_object* v_k_60_, lean_object* v_ms_61_){
_start:
{
uint64_t v_q_boxed_62_; size_t v_n_boxed_63_; size_t v_i_boxed_64_; uint64_t v_k_boxed_65_; lean_object* v_res_66_; 
v_q_boxed_62_ = lean_unbox_uint64(v_q_56_);
lean_dec_ref(v_q_56_);
v_n_boxed_63_ = lean_unbox_usize(v_n_58_);
lean_dec(v_n_58_);
v_i_boxed_64_ = lean_unbox_usize(v_i_59_);
lean_dec(v_i_59_);
v_k_boxed_65_ = lean_unbox_uint64(v_k_60_);
lean_dec_ref(v_k_60_);
v_res_66_ = l_Nat_Big_mul1Loop___redArg(v_q_boxed_62_, v_v_57_, v_n_boxed_63_, v_i_boxed_64_, v_k_boxed_65_, v_ms_61_);
lean_dec_ref(v_v_57_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop(uint64_t v_q_67_, lean_object* v_v_68_, size_t v_n_69_, lean_object* v_hn_70_, size_t v_i_71_, uint64_t v_k_72_, lean_object* v_ms_73_, lean_object* v_hms_74_, lean_object* v___hi_75_){
_start:
{
lean_object* v___x_76_; 
v___x_76_ = l_Nat_Big_mul1Loop___redArg(v_q_67_, v_v_68_, v_n_69_, v_i_71_, v_k_72_, v_ms_73_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul1Loop___boxed(lean_object* v_q_77_, lean_object* v_v_78_, lean_object* v_n_79_, lean_object* v_hn_80_, lean_object* v_i_81_, lean_object* v_k_82_, lean_object* v_ms_83_, lean_object* v_hms_84_, lean_object* v___hi_85_){
_start:
{
uint64_t v_q_boxed_86_; size_t v_n_boxed_87_; size_t v_i_boxed_88_; uint64_t v_k_boxed_89_; lean_object* v_res_90_; 
v_q_boxed_86_ = lean_unbox_uint64(v_q_77_);
lean_dec_ref(v_q_77_);
v_n_boxed_87_ = lean_unbox_usize(v_n_79_);
lean_dec(v_n_79_);
v_i_boxed_88_ = lean_unbox_usize(v_i_81_);
lean_dec(v_i_81_);
v_k_boxed_89_ = lean_unbox_uint64(v_k_82_);
lean_dec_ref(v_k_82_);
v_res_90_ = l_Nat_Big_mul1Loop(v_q_boxed_86_, v_v_78_, v_n_boxed_87_, v_hn_80_, v_i_boxed_88_, v_k_boxed_89_, v_ms_83_, v_hms_84_, v___hi_85_);
lean_dec_ref(v_v_78_);
return v_res_90_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___redArg(lean_object* v_b_91_, size_t v_len_92_, size_t v_off_93_, size_t v_i_94_, uint64_t v_k_95_, lean_object* v_u_96_){
_start:
{
uint8_t v___x_97_; 
v___x_97_ = lean_usize_dec_lt(v_i_94_, v_len_92_);
if (v___x_97_ == 0)
{
return v_u_96_;
}
else
{
size_t v___x_98_; size_t v___x_99_; size_t v___x_100_; uint32_t v___x_101_; uint64_t v___x_102_; size_t v___x_103_; uint32_t v___x_104_; uint64_t v___x_105_; uint64_t v___x_106_; uint64_t v_t_107_; size_t v___x_108_; size_t v___x_109_; uint64_t v___x_110_; uint64_t v___x_111_; uint32_t v___x_112_; lean_object* v___x_113_; 
v___x_98_ = lean_usize_add(v_off_93_, v_i_94_);
v___x_99_ = ((size_t)2ULL);
v___x_100_ = lean_usize_shift_left(v___x_98_, v___x_99_);
v___x_101_ = lean_byte_array_uget_uint32_le(v_u_96_, v___x_100_);
v___x_102_ = lean_uint32_to_uint64(v___x_101_);
v___x_103_ = lean_usize_shift_left(v_i_94_, v___x_99_);
v___x_104_ = lean_byte_array_uget_uint32_le(v_b_91_, v___x_103_);
v___x_105_ = lean_uint32_to_uint64(v___x_104_);
v___x_106_ = lean_uint64_sub(v___x_102_, v___x_105_);
v_t_107_ = lean_uint64_sub(v___x_106_, v_k_95_);
v___x_108_ = ((size_t)1ULL);
v___x_109_ = lean_usize_add(v_i_94_, v___x_108_);
v___x_110_ = 63ULL;
v___x_111_ = lean_uint64_shift_right(v_t_107_, v___x_110_);
v___x_112_ = lean_uint64_to_uint32(v_t_107_);
v___x_113_ = lean_byte_array_uset_uint32_le(v_u_96_, v___x_100_, v___x_112_);
v_i_94_ = v___x_109_;
v_k_95_ = v___x_111_;
v_u_96_ = v___x_113_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___redArg___boxed(lean_object* v_b_115_, lean_object* v_len_116_, lean_object* v_off_117_, lean_object* v_i_118_, lean_object* v_k_119_, lean_object* v_u_120_){
_start:
{
size_t v_len_boxed_121_; size_t v_off_boxed_122_; size_t v_i_boxed_123_; uint64_t v_k_boxed_124_; lean_object* v_res_125_; 
v_len_boxed_121_ = lean_unbox_usize(v_len_116_);
lean_dec(v_len_116_);
v_off_boxed_122_ = lean_unbox_usize(v_off_117_);
lean_dec(v_off_117_);
v_i_boxed_123_ = lean_unbox_usize(v_i_118_);
lean_dec(v_i_118_);
v_k_boxed_124_ = lean_unbox_uint64(v_k_119_);
lean_dec_ref(v_k_119_);
v_res_125_ = l_Nat_Big_subInPlace___redArg(v_b_115_, v_len_boxed_121_, v_off_boxed_122_, v_i_boxed_123_, v_k_boxed_124_, v_u_120_);
lean_dec_ref(v_b_115_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace(lean_object* v_b_126_, size_t v_len_127_, size_t v_off_128_, lean_object* v_hb_129_, size_t v_i_130_, uint64_t v_k_131_, lean_object* v_u_132_, lean_object* v_hu_133_, lean_object* v___hi_134_){
_start:
{
lean_object* v___x_135_; 
v___x_135_ = l_Nat_Big_subInPlace___redArg(v_b_126_, v_len_127_, v_off_128_, v_i_130_, v_k_131_, v_u_132_);
return v___x_135_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_subInPlace___boxed(lean_object* v_b_136_, lean_object* v_len_137_, lean_object* v_off_138_, lean_object* v_hb_139_, lean_object* v_i_140_, lean_object* v_k_141_, lean_object* v_u_142_, lean_object* v_hu_143_, lean_object* v___hi_144_){
_start:
{
size_t v_len_boxed_145_; size_t v_off_boxed_146_; size_t v_i_boxed_147_; uint64_t v_k_boxed_148_; lean_object* v_res_149_; 
v_len_boxed_145_ = lean_unbox_usize(v_len_137_);
lean_dec(v_len_137_);
v_off_boxed_146_ = lean_unbox_usize(v_off_138_);
lean_dec(v_off_138_);
v_i_boxed_147_ = lean_unbox_usize(v_i_140_);
lean_dec(v_i_140_);
v_k_boxed_148_ = lean_unbox_uint64(v_k_141_);
lean_dec_ref(v_k_141_);
v_res_149_ = l_Nat_Big_subInPlace(v_b_136_, v_len_boxed_145_, v_off_boxed_146_, v_hb_139_, v_i_boxed_147_, v_k_boxed_148_, v_u_142_, v_hu_143_, v___hi_144_);
lean_dec_ref(v_b_136_);
return v_res_149_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___redArg(lean_object* v_v_150_, size_t v_len_151_, size_t v_off_152_, size_t v_i_153_, uint64_t v_k_154_, lean_object* v_u_155_){
_start:
{
uint32_t v___y_157_; uint8_t v___x_173_; 
v___x_173_ = lean_usize_dec_lt(v_i_153_, v_len_151_);
if (v___x_173_ == 0)
{
return v_u_155_;
}
else
{
size_t v___x_174_; size_t v___x_175_; size_t v___x_176_; uint8_t v___x_177_; 
v___x_174_ = lean_sarray_size(v_v_150_);
v___x_175_ = ((size_t)2ULL);
v___x_176_ = lean_usize_shift_right(v___x_174_, v___x_175_);
v___x_177_ = lean_usize_dec_lt(v_i_153_, v___x_176_);
if (v___x_177_ == 0)
{
uint32_t v___x_178_; 
v___x_178_ = 0;
v___y_157_ = v___x_178_;
goto v___jp_156_;
}
else
{
size_t v___x_179_; uint32_t v___x_180_; 
v___x_179_ = lean_usize_shift_left(v_i_153_, v___x_175_);
v___x_180_ = lean_byte_array_uget_uint32_le(v_v_150_, v___x_179_);
v___y_157_ = v___x_180_;
goto v___jp_156_;
}
}
v___jp_156_:
{
uint64_t v___x_158_; size_t v___x_159_; size_t v___x_160_; size_t v___x_161_; uint32_t v___x_162_; uint64_t v___x_163_; uint64_t v___x_164_; uint64_t v_t_165_; size_t v___x_166_; size_t v___x_167_; uint64_t v___x_168_; uint64_t v___x_169_; uint32_t v___x_170_; lean_object* v___x_171_; 
v___x_158_ = lean_uint32_to_uint64(v___y_157_);
v___x_159_ = lean_usize_add(v_off_152_, v_i_153_);
v___x_160_ = ((size_t)2ULL);
v___x_161_ = lean_usize_shift_left(v___x_159_, v___x_160_);
v___x_162_ = lean_byte_array_uget_uint32_le(v_u_155_, v___x_161_);
v___x_163_ = lean_uint32_to_uint64(v___x_162_);
v___x_164_ = lean_uint64_add(v___x_158_, v___x_163_);
v_t_165_ = lean_uint64_add(v___x_164_, v_k_154_);
v___x_166_ = ((size_t)1ULL);
v___x_167_ = lean_usize_add(v_i_153_, v___x_166_);
v___x_168_ = 32ULL;
v___x_169_ = lean_uint64_shift_right(v_t_165_, v___x_168_);
v___x_170_ = lean_uint64_to_uint32(v_t_165_);
v___x_171_ = lean_byte_array_uset_uint32_le(v_u_155_, v___x_161_, v___x_170_);
v_i_153_ = v___x_167_;
v_k_154_ = v___x_169_;
v_u_155_ = v___x_171_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___redArg___boxed(lean_object* v_v_181_, lean_object* v_len_182_, lean_object* v_off_183_, lean_object* v_i_184_, lean_object* v_k_185_, lean_object* v_u_186_){
_start:
{
size_t v_len_boxed_187_; size_t v_off_boxed_188_; size_t v_i_boxed_189_; uint64_t v_k_boxed_190_; lean_object* v_res_191_; 
v_len_boxed_187_ = lean_unbox_usize(v_len_182_);
lean_dec(v_len_182_);
v_off_boxed_188_ = lean_unbox_usize(v_off_183_);
lean_dec(v_off_183_);
v_i_boxed_189_ = lean_unbox_usize(v_i_184_);
lean_dec(v_i_184_);
v_k_boxed_190_ = lean_unbox_uint64(v_k_185_);
lean_dec_ref(v_k_185_);
v_res_191_ = l_Nat_Big_addInPlace___redArg(v_v_181_, v_len_boxed_187_, v_off_boxed_188_, v_i_boxed_189_, v_k_boxed_190_, v_u_186_);
lean_dec_ref(v_v_181_);
return v_res_191_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace(lean_object* v_v_192_, size_t v_len_193_, size_t v_off_194_, size_t v_i_195_, uint64_t v_k_196_, lean_object* v_u_197_, lean_object* v_hu_198_, lean_object* v___hi_199_){
_start:
{
lean_object* v___x_200_; 
v___x_200_ = l_Nat_Big_addInPlace___redArg(v_v_192_, v_len_193_, v_off_194_, v_i_195_, v_k_196_, v_u_197_);
return v___x_200_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_addInPlace___boxed(lean_object* v_v_201_, lean_object* v_len_202_, lean_object* v_off_203_, lean_object* v_i_204_, lean_object* v_k_205_, lean_object* v_u_206_, lean_object* v_hu_207_, lean_object* v___hi_208_){
_start:
{
size_t v_len_boxed_209_; size_t v_off_boxed_210_; size_t v_i_boxed_211_; uint64_t v_k_boxed_212_; lean_object* v_res_213_; 
v_len_boxed_209_ = lean_unbox_usize(v_len_202_);
lean_dec(v_len_202_);
v_off_boxed_210_ = lean_unbox_usize(v_off_203_);
lean_dec(v_off_203_);
v_i_boxed_211_ = lean_unbox_usize(v_i_204_);
lean_dec(v_i_204_);
v_k_boxed_212_ = lean_unbox_uint64(v_k_205_);
lean_dec_ref(v_k_205_);
v_res_213_ = l_Nat_Big_addInPlace(v_v_201_, v_len_boxed_209_, v_off_boxed_210_, v_i_boxed_211_, v_k_boxed_212_, v_u_206_, v_hu_207_, v___hi_208_);
lean_dec_ref(v_v_201_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___redArg(lean_object* v_v_214_, size_t v_n_215_, uint64_t v_vtop_216_, uint64_t v_vsec_217_, size_t v_j1_218_, lean_object* v_q_219_, lean_object* v_u_220_, lean_object* v_ms_221_){
_start:
{
size_t v___x_222_; uint8_t v___x_223_; 
v___x_222_ = ((size_t)0ULL);
v___x_223_ = lean_usize_dec_eq(v_j1_218_, v___x_222_);
if (v___x_223_ == 0)
{
size_t v___x_224_; size_t v_j_225_; size_t v___x_226_; size_t v___x_227_; size_t v___x_228_; uint32_t v___x_229_; uint64_t v___x_230_; uint64_t v___x_231_; uint64_t v___x_232_; size_t v___x_233_; size_t v___x_234_; uint32_t v___x_235_; uint64_t v___x_236_; uint64_t v_temp_237_; uint64_t v___x_238_; uint64_t v___x_239_; size_t v___x_240_; size_t v___x_241_; uint32_t v___x_242_; uint64_t v___x_243_; uint64_t v_qh_244_; uint64_t v___x_245_; lean_object* v_ms1_246_; size_t v___x_247_; lean_object* v_u1_248_; uint32_t v___x_249_; uint32_t v___x_250_; uint8_t v___x_251_; 
v___x_224_ = ((size_t)1ULL);
v_j_225_ = lean_usize_sub(v_j1_218_, v___x_224_);
v___x_226_ = lean_usize_add(v_j_225_, v_n_215_);
v___x_227_ = ((size_t)2ULL);
v___x_228_ = lean_usize_shift_left(v___x_226_, v___x_227_);
v___x_229_ = lean_byte_array_uget_uint32_le(v_u_220_, v___x_228_);
v___x_230_ = lean_uint32_to_uint64(v___x_229_);
v___x_231_ = 32ULL;
v___x_232_ = lean_uint64_shift_left(v___x_230_, v___x_231_);
v___x_233_ = lean_usize_sub(v___x_226_, v___x_224_);
v___x_234_ = lean_usize_shift_left(v___x_233_, v___x_227_);
v___x_235_ = lean_byte_array_uget_uint32_le(v_u_220_, v___x_234_);
v___x_236_ = lean_uint32_to_uint64(v___x_235_);
v_temp_237_ = lean_uint64_lor(v___x_232_, v___x_236_);
v___x_238_ = lean_uint64_div(v_temp_237_, v_vtop_216_);
v___x_239_ = lean_uint64_mod(v_temp_237_, v_vtop_216_);
v___x_240_ = lean_usize_sub(v___x_226_, v___x_227_);
v___x_241_ = lean_usize_shift_left(v___x_240_, v___x_227_);
v___x_242_ = lean_byte_array_uget_uint32_le(v_u_220_, v___x_241_);
v___x_243_ = lean_uint32_to_uint64(v___x_242_);
v_qh_244_ = l_Nat_Big_recheck(v___x_238_, v___x_239_, v_vtop_216_, v_vsec_217_, v___x_243_);
v___x_245_ = 0ULL;
v_ms1_246_ = l_Nat_Big_mul1Loop___redArg(v_qh_244_, v_v_214_, v_n_215_, v___x_222_, v___x_245_, v_ms_221_);
v___x_247_ = lean_usize_add(v_n_215_, v___x_224_);
v_u1_248_ = l_Nat_Big_subInPlace___redArg(v_ms1_246_, v___x_247_, v_j_225_, v___x_222_, v___x_245_, v_u_220_);
v___x_249_ = lean_byte_array_uget_uint32_le(v_u1_248_, v___x_228_);
v___x_250_ = 0;
v___x_251_ = lean_uint32_dec_eq(v___x_249_, v___x_250_);
if (v___x_251_ == 0)
{
uint32_t v___x_252_; uint32_t v___x_253_; uint32_t v___x_254_; size_t v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; 
v___x_252_ = lean_uint64_to_uint32(v_qh_244_);
v___x_253_ = 1;
v___x_254_ = lean_uint32_sub(v___x_252_, v___x_253_);
v___x_255_ = lean_usize_shift_left(v_j_225_, v___x_227_);
v___x_256_ = lean_byte_array_uset_uint32_le(v_q_219_, v___x_255_, v___x_254_);
v___x_257_ = l_Nat_Big_addInPlace___redArg(v_v_214_, v___x_247_, v_j_225_, v___x_222_, v___x_245_, v_u1_248_);
v_j1_218_ = v_j_225_;
v_q_219_ = v___x_256_;
v_u_220_ = v___x_257_;
v_ms_221_ = v_ms1_246_;
goto _start;
}
else
{
uint32_t v___x_259_; size_t v___x_260_; lean_object* v___x_261_; 
v___x_259_ = lean_uint64_to_uint32(v_qh_244_);
v___x_260_ = lean_usize_shift_left(v_j_225_, v___x_227_);
v___x_261_ = lean_byte_array_uset_uint32_le(v_q_219_, v___x_260_, v___x_259_);
v_j1_218_ = v_j_225_;
v_q_219_ = v___x_261_;
v_u_220_ = v_u1_248_;
v_ms_221_ = v_ms1_246_;
goto _start;
}
}
else
{
lean_object* v___x_263_; 
lean_dec_ref(v_ms_221_);
v___x_263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_263_, 0, v_q_219_);
lean_ctor_set(v___x_263_, 1, v_u_220_);
return v___x_263_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___redArg___boxed(lean_object* v_v_264_, lean_object* v_n_265_, lean_object* v_vtop_266_, lean_object* v_vsec_267_, lean_object* v_j1_268_, lean_object* v_q_269_, lean_object* v_u_270_, lean_object* v_ms_271_){
_start:
{
size_t v_n_boxed_272_; uint64_t v_vtop_boxed_273_; uint64_t v_vsec_boxed_274_; size_t v_j1_boxed_275_; lean_object* v_res_276_; 
v_n_boxed_272_ = lean_unbox_usize(v_n_265_);
lean_dec(v_n_265_);
v_vtop_boxed_273_ = lean_unbox_uint64(v_vtop_266_);
lean_dec_ref(v_vtop_266_);
v_vsec_boxed_274_ = lean_unbox_uint64(v_vsec_267_);
lean_dec_ref(v_vsec_267_);
v_j1_boxed_275_ = lean_unbox_usize(v_j1_268_);
lean_dec(v_j1_268_);
v_res_276_ = l_Nat_Big_divNLoop___redArg(v_v_264_, v_n_boxed_272_, v_vtop_boxed_273_, v_vsec_boxed_274_, v_j1_boxed_275_, v_q_269_, v_u_270_, v_ms_271_);
lean_dec_ref(v_v_264_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop(lean_object* v_v_277_, size_t v_n_278_, lean_object* v_hn2_279_, lean_object* v_hnv_280_, uint64_t v_vtop_281_, uint64_t v_vsec_282_, size_t v_j1_283_, lean_object* v_q_284_, lean_object* v_u_285_, lean_object* v_ms_286_, lean_object* v_hq_287_, lean_object* v_hu_288_, lean_object* v_hms_289_){
_start:
{
lean_object* v___x_290_; 
v___x_290_ = l_Nat_Big_divNLoop___redArg(v_v_277_, v_n_278_, v_vtop_281_, v_vsec_282_, v_j1_283_, v_q_284_, v_u_285_, v_ms_286_);
return v___x_290_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divNLoop___boxed(lean_object* v_v_291_, lean_object* v_n_292_, lean_object* v_hn2_293_, lean_object* v_hnv_294_, lean_object* v_vtop_295_, lean_object* v_vsec_296_, lean_object* v_j1_297_, lean_object* v_q_298_, lean_object* v_u_299_, lean_object* v_ms_300_, lean_object* v_hq_301_, lean_object* v_hu_302_, lean_object* v_hms_303_){
_start:
{
size_t v_n_boxed_304_; uint64_t v_vtop_boxed_305_; uint64_t v_vsec_boxed_306_; size_t v_j1_boxed_307_; lean_object* v_res_308_; 
v_n_boxed_304_ = lean_unbox_usize(v_n_292_);
lean_dec(v_n_292_);
v_vtop_boxed_305_ = lean_unbox_uint64(v_vtop_295_);
lean_dec_ref(v_vtop_295_);
v_vsec_boxed_306_ = lean_unbox_uint64(v_vsec_296_);
lean_dec_ref(v_vsec_296_);
v_j1_boxed_307_ = lean_unbox_usize(v_j1_297_);
lean_dec(v_j1_297_);
v_res_308_ = l_Nat_Big_divNLoop(v_v_291_, v_n_boxed_304_, v_hn2_293_, v_hnv_294_, v_vtop_boxed_305_, v_vsec_boxed_306_, v_j1_boxed_307_, v_q_298_, v_u_299_, v_ms_300_, v_hq_301_, v_hu_302_, v_hms_303_);
lean_dec_ref(v_v_291_);
return v_res_308_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg(lean_object* v_b_309_, size_t v_lb_310_, uint32_t v_s_311_){
_start:
{
uint32_t v___x_312_; uint8_t v___x_313_; 
v___x_312_ = 0;
v___x_313_ = lean_uint32_dec_eq(v_s_311_, v___x_312_);
if (v___x_313_ == 0)
{
size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; uint8_t v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; 
v___x_314_ = ((size_t)0ULL);
v___x_315_ = ((size_t)1ULL);
v___x_316_ = lean_usize_add(v_lb_310_, v___x_315_);
v___x_317_ = lean_usize_to_nat(v___x_316_);
v___x_318_ = lean_unsigned_to_nat(4u);
v___x_319_ = lean_nat_mul(v___x_317_, v___x_318_);
lean_dec(v___x_317_);
v___x_320_ = lean_unsigned_to_nat(1u);
v___x_321_ = lean_nat_add(v___x_319_, v___x_320_);
v___x_322_ = 0;
v___x_323_ = lean_byte_array_replicate(v___x_321_, v___x_322_);
lean_dec(v___x_321_);
v___x_324_ = lean_byte_array_shrink(v___x_323_, v___x_319_);
lean_dec(v___x_319_);
v___x_325_ = l_Nat_Big_shlLoop___redArg(v_b_309_, v_lb_310_, v___x_314_, v_s_311_, v___x_314_, v___x_312_, v___x_324_);
return v___x_325_;
}
else
{
lean_inc_ref(v_b_309_);
return v_b_309_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___redArg___boxed(lean_object* v_b_326_, lean_object* v_lb_327_, lean_object* v_s_328_){
_start:
{
size_t v_lb_boxed_329_; uint32_t v_s_boxed_330_; lean_object* v_res_331_; 
v_lb_boxed_329_ = lean_unbox_usize(v_lb_327_);
lean_dec(v_lb_327_);
v_s_boxed_330_ = lean_unbox_uint32(v_s_328_);
lean_dec(v_s_328_);
v_res_331_ = l_Nat_Big_shiftDivisor___redArg(v_b_326_, v_lb_boxed_329_, v_s_boxed_330_);
lean_dec_ref(v_b_326_);
return v_res_331_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor(lean_object* v_b_332_, size_t v_lb_333_, lean_object* v_hlb_334_, uint32_t v_s_335_, lean_object* v_h_336_){
_start:
{
uint32_t v___x_337_; uint8_t v___x_338_; 
v___x_337_ = 0;
v___x_338_ = lean_uint32_dec_eq(v_s_335_, v___x_337_);
if (v___x_338_ == 0)
{
size_t v___x_339_; size_t v___x_340_; size_t v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___x_346_; uint8_t v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; 
v___x_339_ = ((size_t)0ULL);
v___x_340_ = ((size_t)1ULL);
v___x_341_ = lean_usize_add(v_lb_333_, v___x_340_);
v___x_342_ = lean_usize_to_nat(v___x_341_);
v___x_343_ = lean_unsigned_to_nat(4u);
v___x_344_ = lean_nat_mul(v___x_342_, v___x_343_);
lean_dec(v___x_342_);
v___x_345_ = lean_unsigned_to_nat(1u);
v___x_346_ = lean_nat_add(v___x_344_, v___x_345_);
v___x_347_ = 0;
v___x_348_ = lean_byte_array_replicate(v___x_346_, v___x_347_);
lean_dec(v___x_346_);
v___x_349_ = lean_byte_array_shrink(v___x_348_, v___x_344_);
lean_dec(v___x_344_);
v___x_350_ = l_Nat_Big_shlLoop___redArg(v_b_332_, v_lb_333_, v___x_339_, v_s_335_, v___x_339_, v___x_337_, v___x_349_);
return v___x_350_;
}
else
{
lean_inc_ref(v_b_332_);
return v_b_332_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDivisor___boxed(lean_object* v_b_351_, lean_object* v_lb_352_, lean_object* v_hlb_353_, lean_object* v_s_354_, lean_object* v_h_355_){
_start:
{
size_t v_lb_boxed_356_; uint32_t v_s_boxed_357_; lean_object* v_res_358_; 
v_lb_boxed_356_ = lean_unbox_usize(v_lb_352_);
lean_dec(v_lb_352_);
v_s_boxed_357_ = lean_unbox_uint32(v_s_354_);
lean_dec(v_s_354_);
v_res_358_ = l_Nat_Big_shiftDivisor(v_b_351_, v_lb_boxed_356_, v_hlb_353_, v_s_boxed_357_, v_h_355_);
lean_dec_ref(v_b_351_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg(lean_object* v_a_359_, size_t v_la_360_, uint32_t v_s_361_){
_start:
{
uint32_t v___x_362_; uint8_t v___x_363_; 
v___x_362_ = 0;
v___x_363_ = lean_uint32_dec_eq(v_s_361_, v___x_362_);
if (v___x_363_ == 0)
{
size_t v___x_364_; size_t v___x_365_; size_t v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_364_ = ((size_t)0ULL);
v___x_365_ = ((size_t)1ULL);
v___x_366_ = lean_usize_add(v_la_360_, v___x_365_);
v___x_367_ = lean_usize_to_nat(v___x_366_);
v___x_368_ = lean_unsigned_to_nat(4u);
v___x_369_ = lean_nat_mul(v___x_367_, v___x_368_);
lean_dec(v___x_367_);
v___x_370_ = lean_unsigned_to_nat(1u);
v___x_371_ = lean_nat_add(v___x_369_, v___x_370_);
v___x_372_ = 0;
v___x_373_ = lean_byte_array_replicate(v___x_371_, v___x_372_);
lean_dec(v___x_371_);
v___x_374_ = lean_byte_array_shrink(v___x_373_, v___x_369_);
lean_dec(v___x_369_);
v___x_375_ = l_Nat_Big_shlLoop___redArg(v_a_359_, v_la_360_, v___x_364_, v_s_361_, v___x_364_, v___x_362_, v___x_374_);
return v___x_375_;
}
else
{
size_t v___x_376_; size_t v___x_377_; size_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; uint8_t v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; 
v___x_376_ = ((size_t)0ULL);
v___x_377_ = ((size_t)1ULL);
v___x_378_ = lean_usize_add(v_la_360_, v___x_377_);
v___x_379_ = lean_usize_to_nat(v___x_378_);
v___x_380_ = lean_unsigned_to_nat(4u);
v___x_381_ = lean_nat_mul(v___x_379_, v___x_380_);
lean_dec(v___x_379_);
v___x_382_ = lean_unsigned_to_nat(1u);
v___x_383_ = lean_nat_add(v___x_381_, v___x_382_);
v___x_384_ = 0;
v___x_385_ = lean_byte_array_replicate(v___x_383_, v___x_384_);
lean_dec(v___x_383_);
v___x_386_ = lean_byte_array_shrink(v___x_385_, v___x_381_);
lean_dec(v___x_381_);
v___x_387_ = l_Nat_Big_copyLoop___redArg(v_a_359_, v_la_360_, v___x_376_, v___x_376_, v___x_386_);
return v___x_387_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___redArg___boxed(lean_object* v_a_388_, lean_object* v_la_389_, lean_object* v_s_390_){
_start:
{
size_t v_la_boxed_391_; uint32_t v_s_boxed_392_; lean_object* v_res_393_; 
v_la_boxed_391_ = lean_unbox_usize(v_la_389_);
lean_dec(v_la_389_);
v_s_boxed_392_ = lean_unbox_uint32(v_s_390_);
lean_dec(v_s_390_);
v_res_393_ = l_Nat_Big_shiftDividend___redArg(v_a_388_, v_la_boxed_391_, v_s_boxed_392_);
lean_dec_ref(v_a_388_);
return v_res_393_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend(lean_object* v_a_394_, size_t v_la_395_, lean_object* v_hla_396_, uint32_t v_s_397_, lean_object* v_h_398_){
_start:
{
uint32_t v___x_399_; uint8_t v___x_400_; 
v___x_399_ = 0;
v___x_400_ = lean_uint32_dec_eq(v_s_397_, v___x_399_);
if (v___x_400_ == 0)
{
size_t v___x_401_; size_t v___x_402_; size_t v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint8_t v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; 
v___x_401_ = ((size_t)0ULL);
v___x_402_ = ((size_t)1ULL);
v___x_403_ = lean_usize_add(v_la_395_, v___x_402_);
v___x_404_ = lean_usize_to_nat(v___x_403_);
v___x_405_ = lean_unsigned_to_nat(4u);
v___x_406_ = lean_nat_mul(v___x_404_, v___x_405_);
lean_dec(v___x_404_);
v___x_407_ = lean_unsigned_to_nat(1u);
v___x_408_ = lean_nat_add(v___x_406_, v___x_407_);
v___x_409_ = 0;
v___x_410_ = lean_byte_array_replicate(v___x_408_, v___x_409_);
lean_dec(v___x_408_);
v___x_411_ = lean_byte_array_shrink(v___x_410_, v___x_406_);
lean_dec(v___x_406_);
v___x_412_ = l_Nat_Big_shlLoop___redArg(v_a_394_, v_la_395_, v___x_401_, v_s_397_, v___x_401_, v___x_399_, v___x_411_);
return v___x_412_;
}
else
{
size_t v___x_413_; size_t v___x_414_; size_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; uint8_t v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_413_ = ((size_t)0ULL);
v___x_414_ = ((size_t)1ULL);
v___x_415_ = lean_usize_add(v_la_395_, v___x_414_);
v___x_416_ = lean_usize_to_nat(v___x_415_);
v___x_417_ = lean_unsigned_to_nat(4u);
v___x_418_ = lean_nat_mul(v___x_416_, v___x_417_);
lean_dec(v___x_416_);
v___x_419_ = lean_unsigned_to_nat(1u);
v___x_420_ = lean_nat_add(v___x_418_, v___x_419_);
v___x_421_ = 0;
v___x_422_ = lean_byte_array_replicate(v___x_420_, v___x_421_);
lean_dec(v___x_420_);
v___x_423_ = lean_byte_array_shrink(v___x_422_, v___x_418_);
lean_dec(v___x_418_);
v___x_424_ = l_Nat_Big_copyLoop___redArg(v_a_394_, v_la_395_, v___x_413_, v___x_413_, v___x_423_);
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDividend___boxed(lean_object* v_a_425_, lean_object* v_la_426_, lean_object* v_hla_427_, lean_object* v_s_428_, lean_object* v_h_429_){
_start:
{
size_t v_la_boxed_430_; uint32_t v_s_boxed_431_; lean_object* v_res_432_; 
v_la_boxed_430_ = lean_unbox_usize(v_la_426_);
lean_dec(v_la_426_);
v_s_boxed_431_ = lean_unbox_uint32(v_s_428_);
lean_dec(v_s_428_);
v_res_432_ = l_Nat_Big_shiftDividend(v_a_425_, v_la_boxed_430_, v_hla_427_, v_s_boxed_431_, v_h_429_);
lean_dec_ref(v_a_425_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg(lean_object* v_u_433_, size_t v_lb_434_, uint32_t v_s_435_){
_start:
{
uint32_t v___x_436_; uint8_t v___x_437_; 
v___x_436_ = 0;
v___x_437_ = lean_uint32_dec_eq(v_s_435_, v___x_436_);
if (v___x_437_ == 0)
{
lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; size_t v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; uint8_t v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; 
v___x_438_ = lean_usize_to_nat(v_lb_434_);
v___x_439_ = lean_unsigned_to_nat(4u);
v___x_440_ = lean_nat_mul(v___x_438_, v___x_439_);
lean_dec(v___x_438_);
v___x_441_ = lean_byte_array_shrink(v_u_433_, v___x_440_);
v___x_442_ = ((size_t)0ULL);
v___x_443_ = lean_unsigned_to_nat(1u);
v___x_444_ = lean_nat_add(v___x_440_, v___x_443_);
v___x_445_ = 0;
v___x_446_ = lean_byte_array_replicate(v___x_444_, v___x_445_);
lean_dec(v___x_444_);
v___x_447_ = lean_byte_array_shrink(v___x_446_, v___x_440_);
lean_dec(v___x_440_);
v___x_448_ = l_Nat_Big_shrLoop___redArg(v___x_441_, v___x_442_, v_lb_434_, v_s_435_, v___x_442_, v___x_447_);
lean_dec_ref(v___x_441_);
return v___x_448_;
}
else
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = lean_usize_to_nat(v_lb_434_);
v___x_450_ = lean_unsigned_to_nat(4u);
v___x_451_ = lean_nat_mul(v___x_449_, v___x_450_);
lean_dec(v___x_449_);
v___x_452_ = lean_byte_array_shrink(v_u_433_, v___x_451_);
lean_dec(v___x_451_);
return v___x_452_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___redArg___boxed(lean_object* v_u_453_, lean_object* v_lb_454_, lean_object* v_s_455_){
_start:
{
size_t v_lb_boxed_456_; uint32_t v_s_boxed_457_; lean_object* v_res_458_; 
v_lb_boxed_456_ = lean_unbox_usize(v_lb_454_);
lean_dec(v_lb_454_);
v_s_boxed_457_ = lean_unbox_uint32(v_s_455_);
lean_dec(v_s_455_);
v_res_458_ = l_Nat_Big_knuthRem___redArg(v_u_453_, v_lb_boxed_456_, v_s_boxed_457_);
return v_res_458_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem(lean_object* v_u_459_, size_t v_lb_460_, lean_object* v_hlb_461_, uint32_t v_s_462_, lean_object* v_h_463_){
_start:
{
uint32_t v___x_464_; uint8_t v___x_465_; 
v___x_464_ = 0;
v___x_465_ = lean_uint32_dec_eq(v_s_462_, v___x_464_);
if (v___x_465_ == 0)
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; size_t v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; uint8_t v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
v___x_466_ = lean_usize_to_nat(v_lb_460_);
v___x_467_ = lean_unsigned_to_nat(4u);
v___x_468_ = lean_nat_mul(v___x_466_, v___x_467_);
lean_dec(v___x_466_);
v___x_469_ = lean_byte_array_shrink(v_u_459_, v___x_468_);
v___x_470_ = ((size_t)0ULL);
v___x_471_ = lean_unsigned_to_nat(1u);
v___x_472_ = lean_nat_add(v___x_468_, v___x_471_);
v___x_473_ = 0;
v___x_474_ = lean_byte_array_replicate(v___x_472_, v___x_473_);
lean_dec(v___x_472_);
v___x_475_ = lean_byte_array_shrink(v___x_474_, v___x_468_);
lean_dec(v___x_468_);
v___x_476_ = l_Nat_Big_shrLoop___redArg(v___x_469_, v___x_470_, v_lb_460_, v_s_462_, v___x_470_, v___x_475_);
lean_dec_ref(v___x_469_);
return v___x_476_;
}
else
{
lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; lean_object* v___x_480_; 
v___x_477_ = lean_usize_to_nat(v_lb_460_);
v___x_478_ = lean_unsigned_to_nat(4u);
v___x_479_ = lean_nat_mul(v___x_477_, v___x_478_);
lean_dec(v___x_477_);
v___x_480_ = lean_byte_array_shrink(v_u_459_, v___x_479_);
lean_dec(v___x_479_);
return v___x_480_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthRem___boxed(lean_object* v_u_481_, lean_object* v_lb_482_, lean_object* v_hlb_483_, lean_object* v_s_484_, lean_object* v_h_485_){
_start:
{
size_t v_lb_boxed_486_; uint32_t v_s_boxed_487_; lean_object* v_res_488_; 
v_lb_boxed_486_ = lean_unbox_usize(v_lb_482_);
lean_dec(v_lb_482_);
v_s_boxed_487_ = lean_unbox_uint32(v_s_484_);
lean_dec(v_s_484_);
v_res_488_ = l_Nat_Big_knuthRem(v_u_481_, v_lb_boxed_486_, v_hlb_483_, v_s_boxed_487_, v_h_485_);
return v_res_488_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg(lean_object* v_a_489_, lean_object* v_b_490_, uint32_t v_s_491_, lean_object* v_v_492_, lean_object* v_u_493_){
_start:
{
size_t v___x_494_; size_t v___x_495_; size_t v___x_496_; size_t v___x_497_; size_t v___x_498_; size_t v___x_499_; uint32_t v___x_500_; uint64_t v___x_501_; size_t v___x_502_; size_t v___x_503_; uint32_t v___x_504_; uint64_t v___x_505_; size_t v___x_506_; size_t v___x_507_; size_t v___x_508_; size_t v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; size_t v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v_p_524_; lean_object* v_fst_525_; lean_object* v_snd_526_; lean_object* v___x_528_; uint8_t v_isShared_529_; uint8_t v_isSharedCheck_560_; 
v___x_494_ = lean_sarray_size(v_b_490_);
v___x_495_ = ((size_t)2ULL);
v___x_496_ = lean_usize_shift_right(v___x_494_, v___x_495_);
v___x_497_ = ((size_t)1ULL);
v___x_498_ = lean_usize_sub(v___x_496_, v___x_497_);
v___x_499_ = lean_usize_shift_left(v___x_498_, v___x_495_);
v___x_500_ = lean_byte_array_uget_uint32_le(v_v_492_, v___x_499_);
v___x_501_ = lean_uint32_to_uint64(v___x_500_);
v___x_502_ = lean_usize_sub(v___x_496_, v___x_495_);
v___x_503_ = lean_usize_shift_left(v___x_502_, v___x_495_);
v___x_504_ = lean_byte_array_uget_uint32_le(v_v_492_, v___x_503_);
v___x_505_ = lean_uint32_to_uint64(v___x_504_);
v___x_506_ = lean_sarray_size(v_a_489_);
v___x_507_ = lean_usize_shift_right(v___x_506_, v___x_495_);
v___x_508_ = lean_usize_sub(v___x_507_, v___x_496_);
v___x_509_ = lean_usize_add(v___x_508_, v___x_497_);
v___x_510_ = lean_usize_to_nat(v___x_509_);
v___x_511_ = lean_unsigned_to_nat(4u);
v___x_512_ = lean_nat_mul(v___x_510_, v___x_511_);
lean_dec(v___x_510_);
v___x_513_ = lean_unsigned_to_nat(1u);
v___x_514_ = lean_nat_add(v___x_512_, v___x_513_);
v___x_515_ = 0;
v___x_516_ = lean_byte_array_replicate(v___x_514_, v___x_515_);
lean_dec(v___x_514_);
v___x_517_ = lean_byte_array_shrink(v___x_516_, v___x_512_);
lean_dec(v___x_512_);
v___x_518_ = lean_usize_add(v___x_496_, v___x_497_);
v___x_519_ = lean_usize_to_nat(v___x_518_);
v___x_520_ = lean_nat_mul(v___x_519_, v___x_511_);
lean_dec(v___x_519_);
v___x_521_ = lean_nat_add(v___x_520_, v___x_513_);
v___x_522_ = lean_byte_array_replicate(v___x_521_, v___x_515_);
lean_dec(v___x_521_);
v___x_523_ = lean_byte_array_shrink(v___x_522_, v___x_520_);
lean_dec(v___x_520_);
v_p_524_ = l_Nat_Big_divNLoop___redArg(v_v_492_, v___x_496_, v___x_501_, v___x_505_, v___x_509_, v___x_517_, v_u_493_, v___x_523_);
v_fst_525_ = lean_ctor_get(v_p_524_, 0);
v_snd_526_ = lean_ctor_get(v_p_524_, 1);
v_isSharedCheck_560_ = !lean_is_exclusive(v_p_524_);
if (v_isSharedCheck_560_ == 0)
{
v___x_528_ = v_p_524_;
v_isShared_529_ = v_isSharedCheck_560_;
goto v_resetjp_527_;
}
else
{
lean_inc(v_snd_526_);
lean_inc(v_fst_525_);
lean_dec(v_p_524_);
v___x_528_ = lean_box(0);
v_isShared_529_ = v_isSharedCheck_560_;
goto v_resetjp_527_;
}
v_resetjp_527_:
{
size_t v___x_530_; size_t v___x_531_; size_t v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___y_537_; uint32_t v___x_547_; uint8_t v___x_548_; 
v___x_530_ = lean_sarray_size(v_fst_525_);
v___x_531_ = lean_usize_shift_right(v___x_530_, v___x_495_);
v___x_532_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_525_, v___x_531_);
v___x_533_ = lean_usize_to_nat(v___x_532_);
v___x_534_ = lean_nat_mul(v___x_533_, v___x_511_);
lean_dec(v___x_533_);
v___x_535_ = lean_byte_array_shrink(v_fst_525_, v___x_534_);
lean_dec(v___x_534_);
v___x_547_ = 0;
v___x_548_ = lean_uint32_dec_eq(v_s_491_, v___x_547_);
if (v___x_548_ == 0)
{
lean_object* v___x_549_; lean_object* v___x_550_; lean_object* v___x_551_; size_t v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; 
v___x_549_ = lean_usize_to_nat(v___x_496_);
v___x_550_ = lean_nat_mul(v___x_549_, v___x_511_);
lean_dec(v___x_549_);
v___x_551_ = lean_byte_array_shrink(v_snd_526_, v___x_550_);
v___x_552_ = ((size_t)0ULL);
v___x_553_ = lean_nat_add(v___x_550_, v___x_513_);
v___x_554_ = lean_byte_array_replicate(v___x_553_, v___x_515_);
lean_dec(v___x_553_);
v___x_555_ = lean_byte_array_shrink(v___x_554_, v___x_550_);
lean_dec(v___x_550_);
v___x_556_ = l_Nat_Big_shrLoop___redArg(v___x_551_, v___x_552_, v___x_496_, v_s_491_, v___x_552_, v___x_555_);
lean_dec_ref(v___x_551_);
v___y_537_ = v___x_556_;
goto v___jp_536_;
}
else
{
lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; 
v___x_557_ = lean_usize_to_nat(v___x_496_);
v___x_558_ = lean_nat_mul(v___x_557_, v___x_511_);
lean_dec(v___x_557_);
v___x_559_ = lean_byte_array_shrink(v_snd_526_, v___x_558_);
lean_dec(v___x_558_);
v___y_537_ = v___x_559_;
goto v___jp_536_;
}
v___jp_536_:
{
size_t v___x_538_; size_t v___x_539_; size_t v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_538_ = lean_sarray_size(v___y_537_);
v___x_539_ = lean_usize_shift_right(v___x_538_, v___x_495_);
v___x_540_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_537_, v___x_539_);
v___x_541_ = lean_usize_to_nat(v___x_540_);
v___x_542_ = lean_nat_mul(v___x_541_, v___x_511_);
lean_dec(v___x_541_);
v___x_543_ = lean_byte_array_shrink(v___y_537_, v___x_542_);
lean_dec(v___x_542_);
if (v_isShared_529_ == 0)
{
lean_ctor_set(v___x_528_, 1, v___x_543_);
lean_ctor_set(v___x_528_, 0, v___x_535_);
v___x_545_ = v___x_528_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_546_; 
v_reuseFailAlloc_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_546_, 0, v___x_535_);
lean_ctor_set(v_reuseFailAlloc_546_, 1, v___x_543_);
v___x_545_ = v_reuseFailAlloc_546_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
return v___x_545_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___redArg___boxed(lean_object* v_a_561_, lean_object* v_b_562_, lean_object* v_s_563_, lean_object* v_v_564_, lean_object* v_u_565_){
_start:
{
uint32_t v_s_boxed_566_; lean_object* v_res_567_; 
v_s_boxed_566_ = lean_unbox_uint32(v_s_563_);
lean_dec(v_s_563_);
v_res_567_ = l_Nat_Big_knuthCore___redArg(v_a_561_, v_b_562_, v_s_boxed_566_, v_v_564_, v_u_565_);
lean_dec_ref(v_v_564_);
lean_dec_ref(v_b_562_);
lean_dec_ref(v_a_561_);
return v_res_567_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore(lean_object* v_a_568_, lean_object* v_b_569_, lean_object* v_h_570_, uint32_t v_s_571_, lean_object* v_v_572_, lean_object* v_u_573_){
_start:
{
size_t v___x_574_; size_t v___x_575_; size_t v___x_576_; size_t v___x_577_; size_t v___x_578_; size_t v___x_579_; uint32_t v___x_580_; uint64_t v___x_581_; size_t v___x_582_; size_t v___x_583_; uint32_t v___x_584_; uint64_t v___x_585_; size_t v___x_586_; size_t v___x_587_; size_t v___x_588_; size_t v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; uint8_t v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; size_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v_p_604_; lean_object* v_fst_605_; lean_object* v_snd_606_; lean_object* v___x_608_; uint8_t v_isShared_609_; uint8_t v_isSharedCheck_640_; 
v___x_574_ = lean_sarray_size(v_b_569_);
v___x_575_ = ((size_t)2ULL);
v___x_576_ = lean_usize_shift_right(v___x_574_, v___x_575_);
v___x_577_ = ((size_t)1ULL);
v___x_578_ = lean_usize_sub(v___x_576_, v___x_577_);
v___x_579_ = lean_usize_shift_left(v___x_578_, v___x_575_);
v___x_580_ = lean_byte_array_uget_uint32_le(v_v_572_, v___x_579_);
v___x_581_ = lean_uint32_to_uint64(v___x_580_);
v___x_582_ = lean_usize_sub(v___x_576_, v___x_575_);
v___x_583_ = lean_usize_shift_left(v___x_582_, v___x_575_);
v___x_584_ = lean_byte_array_uget_uint32_le(v_v_572_, v___x_583_);
v___x_585_ = lean_uint32_to_uint64(v___x_584_);
v___x_586_ = lean_sarray_size(v_a_568_);
v___x_587_ = lean_usize_shift_right(v___x_586_, v___x_575_);
v___x_588_ = lean_usize_sub(v___x_587_, v___x_576_);
v___x_589_ = lean_usize_add(v___x_588_, v___x_577_);
v___x_590_ = lean_usize_to_nat(v___x_589_);
v___x_591_ = lean_unsigned_to_nat(4u);
v___x_592_ = lean_nat_mul(v___x_590_, v___x_591_);
lean_dec(v___x_590_);
v___x_593_ = lean_unsigned_to_nat(1u);
v___x_594_ = lean_nat_add(v___x_592_, v___x_593_);
v___x_595_ = 0;
v___x_596_ = lean_byte_array_replicate(v___x_594_, v___x_595_);
lean_dec(v___x_594_);
v___x_597_ = lean_byte_array_shrink(v___x_596_, v___x_592_);
lean_dec(v___x_592_);
v___x_598_ = lean_usize_add(v___x_576_, v___x_577_);
v___x_599_ = lean_usize_to_nat(v___x_598_);
v___x_600_ = lean_nat_mul(v___x_599_, v___x_591_);
lean_dec(v___x_599_);
v___x_601_ = lean_nat_add(v___x_600_, v___x_593_);
v___x_602_ = lean_byte_array_replicate(v___x_601_, v___x_595_);
lean_dec(v___x_601_);
v___x_603_ = lean_byte_array_shrink(v___x_602_, v___x_600_);
lean_dec(v___x_600_);
v_p_604_ = l_Nat_Big_divNLoop___redArg(v_v_572_, v___x_576_, v___x_581_, v___x_585_, v___x_589_, v___x_597_, v_u_573_, v___x_603_);
v_fst_605_ = lean_ctor_get(v_p_604_, 0);
v_snd_606_ = lean_ctor_get(v_p_604_, 1);
v_isSharedCheck_640_ = !lean_is_exclusive(v_p_604_);
if (v_isSharedCheck_640_ == 0)
{
v___x_608_ = v_p_604_;
v_isShared_609_ = v_isSharedCheck_640_;
goto v_resetjp_607_;
}
else
{
lean_inc(v_snd_606_);
lean_inc(v_fst_605_);
lean_dec(v_p_604_);
v___x_608_ = lean_box(0);
v_isShared_609_ = v_isSharedCheck_640_;
goto v_resetjp_607_;
}
v_resetjp_607_:
{
size_t v___x_610_; size_t v___x_611_; size_t v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___y_617_; uint32_t v___x_627_; uint8_t v___x_628_; 
v___x_610_ = lean_sarray_size(v_fst_605_);
v___x_611_ = lean_usize_shift_right(v___x_610_, v___x_575_);
v___x_612_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_605_, v___x_611_);
v___x_613_ = lean_usize_to_nat(v___x_612_);
v___x_614_ = lean_nat_mul(v___x_613_, v___x_591_);
lean_dec(v___x_613_);
v___x_615_ = lean_byte_array_shrink(v_fst_605_, v___x_614_);
lean_dec(v___x_614_);
v___x_627_ = 0;
v___x_628_ = lean_uint32_dec_eq(v_s_571_, v___x_627_);
if (v___x_628_ == 0)
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; size_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_629_ = lean_usize_to_nat(v___x_576_);
v___x_630_ = lean_nat_mul(v___x_629_, v___x_591_);
lean_dec(v___x_629_);
v___x_631_ = lean_byte_array_shrink(v_snd_606_, v___x_630_);
v___x_632_ = ((size_t)0ULL);
v___x_633_ = lean_nat_add(v___x_630_, v___x_593_);
v___x_634_ = lean_byte_array_replicate(v___x_633_, v___x_595_);
lean_dec(v___x_633_);
v___x_635_ = lean_byte_array_shrink(v___x_634_, v___x_630_);
lean_dec(v___x_630_);
v___x_636_ = l_Nat_Big_shrLoop___redArg(v___x_631_, v___x_632_, v___x_576_, v_s_571_, v___x_632_, v___x_635_);
lean_dec_ref(v___x_631_);
v___y_617_ = v___x_636_;
goto v___jp_616_;
}
else
{
lean_object* v___x_637_; lean_object* v___x_638_; lean_object* v___x_639_; 
v___x_637_ = lean_usize_to_nat(v___x_576_);
v___x_638_ = lean_nat_mul(v___x_637_, v___x_591_);
lean_dec(v___x_637_);
v___x_639_ = lean_byte_array_shrink(v_snd_606_, v___x_638_);
lean_dec(v___x_638_);
v___y_617_ = v___x_639_;
goto v___jp_616_;
}
v___jp_616_:
{
size_t v___x_618_; size_t v___x_619_; size_t v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_625_; 
v___x_618_ = lean_sarray_size(v___y_617_);
v___x_619_ = lean_usize_shift_right(v___x_618_, v___x_575_);
v___x_620_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_617_, v___x_619_);
v___x_621_ = lean_usize_to_nat(v___x_620_);
v___x_622_ = lean_nat_mul(v___x_621_, v___x_591_);
lean_dec(v___x_621_);
v___x_623_ = lean_byte_array_shrink(v___y_617_, v___x_622_);
lean_dec(v___x_622_);
if (v_isShared_609_ == 0)
{
lean_ctor_set(v___x_608_, 1, v___x_623_);
lean_ctor_set(v___x_608_, 0, v___x_615_);
v___x_625_ = v___x_608_;
goto v_reusejp_624_;
}
else
{
lean_object* v_reuseFailAlloc_626_; 
v_reuseFailAlloc_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_626_, 0, v___x_615_);
lean_ctor_set(v_reuseFailAlloc_626_, 1, v___x_623_);
v___x_625_ = v_reuseFailAlloc_626_;
goto v_reusejp_624_;
}
v_reusejp_624_:
{
return v___x_625_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuthCore___boxed(lean_object* v_a_641_, lean_object* v_b_642_, lean_object* v_h_643_, lean_object* v_s_644_, lean_object* v_v_645_, lean_object* v_u_646_){
_start:
{
uint32_t v_s_boxed_647_; lean_object* v_res_648_; 
v_s_boxed_647_ = lean_unbox_uint32(v_s_644_);
lean_dec(v_s_644_);
v_res_648_ = l_Nat_Big_knuthCore(v_a_641_, v_b_642_, v_h_643_, v_s_boxed_647_, v_v_645_, v_u_646_);
lean_dec_ref(v_v_645_);
lean_dec_ref(v_b_642_);
lean_dec_ref(v_a_641_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth___redArg(lean_object* v_a_649_, lean_object* v_b_650_){
_start:
{
uint32_t v___x_651_; size_t v___x_652_; size_t v___x_653_; lean_object* v___y_655_; lean_object* v___y_656_; lean_object* v___y_657_; size_t v___x_665_; size_t v___x_666_; size_t v___x_667_; size_t v___x_668_; uint32_t v___x_669_; uint32_t v___x_670_; uint32_t v_s_671_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_722_; uint32_t v___x_749_; uint8_t v___x_750_; 
v___x_651_ = 31;
v___x_652_ = lean_sarray_size(v_b_650_);
v___x_653_ = ((size_t)2ULL);
v___x_665_ = lean_usize_shift_right(v___x_652_, v___x_653_);
v___x_666_ = ((size_t)1ULL);
v___x_667_ = lean_usize_sub(v___x_665_, v___x_666_);
v___x_668_ = lean_usize_shift_left(v___x_667_, v___x_653_);
v___x_669_ = lean_byte_array_uget_uint32_le(v_b_650_, v___x_668_);
v___x_670_ = lean_uint32_log2(v___x_669_);
v_s_671_ = lean_uint32_sub(v___x_651_, v___x_670_);
v___x_749_ = 0;
v___x_750_ = lean_uint32_dec_eq(v_s_671_, v___x_749_);
if (v___x_750_ == 0)
{
size_t v___x_751_; size_t v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; uint8_t v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v___x_751_ = ((size_t)0ULL);
v___x_752_ = lean_usize_add(v___x_665_, v___x_666_);
v___x_753_ = lean_usize_to_nat(v___x_752_);
v___x_754_ = lean_unsigned_to_nat(4u);
v___x_755_ = lean_nat_mul(v___x_753_, v___x_754_);
lean_dec(v___x_753_);
v___x_756_ = lean_unsigned_to_nat(1u);
v___x_757_ = lean_nat_add(v___x_755_, v___x_756_);
v___x_758_ = 0;
v___x_759_ = lean_byte_array_replicate(v___x_757_, v___x_758_);
lean_dec(v___x_757_);
v___x_760_ = lean_byte_array_shrink(v___x_759_, v___x_755_);
lean_dec(v___x_755_);
v___x_761_ = l_Nat_Big_shlLoop___redArg(v_b_650_, v___x_665_, v___x_751_, v_s_671_, v___x_751_, v___x_749_, v___x_760_);
lean_dec_ref(v_b_650_);
v___y_722_ = v___x_761_;
goto v___jp_721_;
}
else
{
v___y_722_ = v_b_650_;
goto v___jp_721_;
}
v___jp_654_:
{
size_t v___x_658_; size_t v___x_659_; size_t v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; 
v___x_658_ = lean_sarray_size(v___y_657_);
v___x_659_ = lean_usize_shift_right(v___x_658_, v___x_653_);
v___x_660_ = l_Nat_Big_BigNat_topNonzero___redArg(v___y_657_, v___x_659_);
v___x_661_ = lean_usize_to_nat(v___x_660_);
v___x_662_ = lean_nat_mul(v___x_661_, v___y_655_);
lean_dec(v___x_661_);
v___x_663_ = lean_byte_array_shrink(v___y_657_, v___x_662_);
lean_dec(v___x_662_);
v___x_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_664_, 0, v___y_656_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
return v___x_664_;
}
v___jp_672_:
{
uint32_t v___x_675_; uint64_t v___x_676_; size_t v___x_677_; size_t v___x_678_; uint32_t v___x_679_; uint64_t v___x_680_; size_t v___x_681_; size_t v___x_682_; size_t v___x_683_; size_t v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; uint8_t v___x_690_; lean_object* v___x_691_; lean_object* v___x_692_; size_t v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; lean_object* v_p_699_; lean_object* v_fst_700_; lean_object* v_snd_701_; size_t v___x_702_; size_t v___x_703_; size_t v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; uint32_t v___x_708_; uint8_t v___x_709_; 
v___x_675_ = lean_byte_array_uget_uint32_le(v___y_673_, v___x_668_);
v___x_676_ = lean_uint32_to_uint64(v___x_675_);
v___x_677_ = lean_usize_sub(v___x_665_, v___x_653_);
v___x_678_ = lean_usize_shift_left(v___x_677_, v___x_653_);
v___x_679_ = lean_byte_array_uget_uint32_le(v___y_673_, v___x_678_);
v___x_680_ = lean_uint32_to_uint64(v___x_679_);
v___x_681_ = lean_sarray_size(v_a_649_);
v___x_682_ = lean_usize_shift_right(v___x_681_, v___x_653_);
v___x_683_ = lean_usize_sub(v___x_682_, v___x_665_);
v___x_684_ = lean_usize_add(v___x_683_, v___x_666_);
v___x_685_ = lean_usize_to_nat(v___x_684_);
v___x_686_ = lean_unsigned_to_nat(4u);
v___x_687_ = lean_nat_mul(v___x_685_, v___x_686_);
lean_dec(v___x_685_);
v___x_688_ = lean_unsigned_to_nat(1u);
v___x_689_ = lean_nat_add(v___x_687_, v___x_688_);
v___x_690_ = 0;
v___x_691_ = lean_byte_array_replicate(v___x_689_, v___x_690_);
lean_dec(v___x_689_);
v___x_692_ = lean_byte_array_shrink(v___x_691_, v___x_687_);
lean_dec(v___x_687_);
v___x_693_ = lean_usize_add(v___x_665_, v___x_666_);
v___x_694_ = lean_usize_to_nat(v___x_693_);
v___x_695_ = lean_nat_mul(v___x_694_, v___x_686_);
lean_dec(v___x_694_);
v___x_696_ = lean_nat_add(v___x_695_, v___x_688_);
v___x_697_ = lean_byte_array_replicate(v___x_696_, v___x_690_);
lean_dec(v___x_696_);
v___x_698_ = lean_byte_array_shrink(v___x_697_, v___x_695_);
lean_dec(v___x_695_);
v_p_699_ = l_Nat_Big_divNLoop___redArg(v___y_673_, v___x_665_, v___x_676_, v___x_680_, v___x_684_, v___x_692_, v___y_674_, v___x_698_);
lean_dec_ref(v___y_673_);
v_fst_700_ = lean_ctor_get(v_p_699_, 0);
lean_inc(v_fst_700_);
v_snd_701_ = lean_ctor_get(v_p_699_, 1);
lean_inc(v_snd_701_);
lean_dec_ref(v_p_699_);
v___x_702_ = lean_sarray_size(v_fst_700_);
v___x_703_ = lean_usize_shift_right(v___x_702_, v___x_653_);
v___x_704_ = l_Nat_Big_BigNat_topNonzero___redArg(v_fst_700_, v___x_703_);
v___x_705_ = lean_usize_to_nat(v___x_704_);
v___x_706_ = lean_nat_mul(v___x_705_, v___x_686_);
lean_dec(v___x_705_);
v___x_707_ = lean_byte_array_shrink(v_fst_700_, v___x_706_);
lean_dec(v___x_706_);
v___x_708_ = 0;
v___x_709_ = lean_uint32_dec_eq(v_s_671_, v___x_708_);
if (v___x_709_ == 0)
{
lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; size_t v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; lean_object* v___x_717_; 
v___x_710_ = lean_usize_to_nat(v___x_665_);
v___x_711_ = lean_nat_mul(v___x_710_, v___x_686_);
lean_dec(v___x_710_);
v___x_712_ = lean_byte_array_shrink(v_snd_701_, v___x_711_);
v___x_713_ = ((size_t)0ULL);
v___x_714_ = lean_nat_add(v___x_711_, v___x_688_);
v___x_715_ = lean_byte_array_replicate(v___x_714_, v___x_690_);
lean_dec(v___x_714_);
v___x_716_ = lean_byte_array_shrink(v___x_715_, v___x_711_);
lean_dec(v___x_711_);
v___x_717_ = l_Nat_Big_shrLoop___redArg(v___x_712_, v___x_713_, v___x_665_, v_s_671_, v___x_713_, v___x_716_);
lean_dec_ref(v___x_712_);
v___y_655_ = v___x_686_;
v___y_656_ = v___x_707_;
v___y_657_ = v___x_717_;
goto v___jp_654_;
}
else
{
lean_object* v___x_718_; lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_718_ = lean_usize_to_nat(v___x_665_);
v___x_719_ = lean_nat_mul(v___x_718_, v___x_686_);
lean_dec(v___x_718_);
v___x_720_ = lean_byte_array_shrink(v_snd_701_, v___x_719_);
lean_dec(v___x_719_);
v___y_655_ = v___x_686_;
v___y_656_ = v___x_707_;
v___y_657_ = v___x_720_;
goto v___jp_654_;
}
}
v___jp_721_:
{
size_t v___x_723_; size_t v___x_724_; uint32_t v___x_725_; uint8_t v___x_726_; 
v___x_723_ = lean_sarray_size(v_a_649_);
v___x_724_ = lean_usize_shift_right(v___x_723_, v___x_653_);
v___x_725_ = 0;
v___x_726_ = lean_uint32_dec_eq(v_s_671_, v___x_725_);
if (v___x_726_ == 0)
{
size_t v___x_727_; size_t v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; lean_object* v___x_732_; lean_object* v___x_733_; uint8_t v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; lean_object* v___x_737_; 
v___x_727_ = ((size_t)0ULL);
v___x_728_ = lean_usize_add(v___x_724_, v___x_666_);
v___x_729_ = lean_usize_to_nat(v___x_728_);
v___x_730_ = lean_unsigned_to_nat(4u);
v___x_731_ = lean_nat_mul(v___x_729_, v___x_730_);
lean_dec(v___x_729_);
v___x_732_ = lean_unsigned_to_nat(1u);
v___x_733_ = lean_nat_add(v___x_731_, v___x_732_);
v___x_734_ = 0;
v___x_735_ = lean_byte_array_replicate(v___x_733_, v___x_734_);
lean_dec(v___x_733_);
v___x_736_ = lean_byte_array_shrink(v___x_735_, v___x_731_);
lean_dec(v___x_731_);
v___x_737_ = l_Nat_Big_shlLoop___redArg(v_a_649_, v___x_724_, v___x_727_, v_s_671_, v___x_727_, v___x_725_, v___x_736_);
v___y_673_ = v___y_722_;
v___y_674_ = v___x_737_;
goto v___jp_672_;
}
else
{
size_t v___x_738_; size_t v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; uint8_t v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_738_ = ((size_t)0ULL);
v___x_739_ = lean_usize_add(v___x_724_, v___x_666_);
v___x_740_ = lean_usize_to_nat(v___x_739_);
v___x_741_ = lean_unsigned_to_nat(4u);
v___x_742_ = lean_nat_mul(v___x_740_, v___x_741_);
lean_dec(v___x_740_);
v___x_743_ = lean_unsigned_to_nat(1u);
v___x_744_ = lean_nat_add(v___x_742_, v___x_743_);
v___x_745_ = 0;
v___x_746_ = lean_byte_array_replicate(v___x_744_, v___x_745_);
lean_dec(v___x_744_);
v___x_747_ = lean_byte_array_shrink(v___x_746_, v___x_742_);
lean_dec(v___x_742_);
v___x_748_ = l_Nat_Big_copyLoop___redArg(v_a_649_, v___x_724_, v___x_738_, v___x_738_, v___x_747_);
v___y_673_ = v___y_722_;
v___y_674_ = v___x_748_;
goto v___jp_672_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth___redArg___boxed(lean_object* v_a_762_, lean_object* v_b_763_){
_start:
{
lean_object* v_res_764_; 
v_res_764_ = l_Nat_Big_knuth___redArg(v_a_762_, v_b_763_);
lean_dec_ref(v_a_762_);
return v_res_764_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth(lean_object* v_a_765_, lean_object* v_b_766_, lean_object* v_h_767_){
_start:
{
lean_object* v___x_768_; 
v___x_768_ = l_Nat_Big_knuth___redArg(v_a_765_, v_b_766_);
return v___x_768_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_knuth___boxed(lean_object* v_a_769_, lean_object* v_b_770_, lean_object* v_h_771_){
_start:
{
lean_object* v_res_772_; 
v_res_772_ = l_Nat_Big_knuth(v_a_769_, v_b_770_, v_h_771_);
lean_dec_ref(v_a_769_);
return v_res_772_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModBasecase(lean_object* v_a_773_, lean_object* v_b_774_){
_start:
{
uint8_t v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_780_ = l_Nat_Big_cmp(v_a_773_, v_b_774_);
v___x_781_ = lean_box(v___x_780_);
v___x_782_ = lean_obj_tag_nat(v___x_781_);
lean_dec(v___x_781_);
v___x_783_ = lean_unsigned_to_nat(0u);
v___x_784_ = lean_nat_dec_eq(v___x_782_, v___x_783_);
if (v___x_784_ == 0)
{
size_t v___x_785_; size_t v___x_786_; size_t v___x_787_; size_t v___x_788_; uint8_t v___x_789_; 
v___x_785_ = lean_sarray_size(v_b_774_);
v___x_786_ = ((size_t)2ULL);
v___x_787_ = lean_usize_shift_right(v___x_785_, v___x_786_);
v___x_788_ = ((size_t)1ULL);
v___x_789_ = lean_usize_dec_eq(v___x_787_, v___x_788_);
if (v___x_789_ == 0)
{
lean_object* v___x_790_; lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_790_ = lean_unsigned_to_nat(2u);
v___x_791_ = l_Nat_Big_BigNat_n(v_b_774_);
v___x_792_ = lean_nat_dec_le(v___x_790_, v___x_791_);
if (v___x_792_ == 0)
{
lean_dec(v___x_791_);
lean_dec_ref(v_b_774_);
goto v___jp_775_;
}
else
{
lean_object* v___x_793_; uint8_t v___x_794_; 
v___x_793_ = l_Nat_Big_BigNat_n(v_a_773_);
v___x_794_ = lean_nat_dec_le(v___x_791_, v___x_793_);
lean_dec(v___x_791_);
if (v___x_794_ == 0)
{
lean_dec(v___x_793_);
lean_dec_ref(v_b_774_);
goto v___jp_775_;
}
else
{
lean_object* v___x_795_; lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___y_800_; lean_object* v___x_808_; lean_object* v___x_809_; uint8_t v___x_810_; 
v___x_795_ = lean_unsigned_to_nat(1u);
v___x_796_ = lean_nat_add(v___x_793_, v___x_795_);
lean_dec(v___x_793_);
v___x_797_ = lean_unsigned_to_nat(4u);
v___x_798_ = lean_nat_mul(v___x_796_, v___x_797_);
lean_dec(v___x_796_);
v___x_808_ = l_System_Platform_numBits;
v___x_809_ = lean_unsigned_to_nat(64u);
v___x_810_ = lean_nat_dec_eq(v___x_808_, v___x_809_);
if (v___x_810_ == 0)
{
lean_object* v___x_811_; 
v___x_811_ = lean_unsigned_to_nat(268435456u);
v___y_800_ = v___x_811_;
goto v___jp_799_;
}
else
{
lean_object* v___x_812_; 
v___x_812_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_800_ = v___x_812_;
goto v___jp_799_;
}
v___jp_799_:
{
uint8_t v___x_801_; 
v___x_801_ = lean_nat_dec_le(v___x_798_, v___y_800_);
lean_dec(v___y_800_);
lean_dec(v___x_798_);
if (v___x_801_ == 0)
{
lean_object* v___x_802_; lean_object* v___x_803_; uint8_t v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
lean_dec_ref(v_b_774_);
lean_dec_ref(v_a_773_);
v___x_802_ = lean_box(0);
v___x_803_ = lean_bignum_panic_out_of_memory(v___x_802_);
v___x_804_ = 0;
v___x_805_ = lean_byte_array_replicate(v___x_783_, v___x_804_);
v___x_806_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_806_, 0, v___x_803_);
lean_ctor_set(v___x_806_, 1, v___x_805_);
return v___x_806_;
}
else
{
lean_object* v___x_807_; 
v___x_807_ = l_Nat_Big_knuth___redArg(v_a_773_, v_b_774_);
lean_dec_ref(v_a_773_);
return v___x_807_;
}
}
}
}
}
else
{
size_t v___x_813_; uint32_t v___x_814_; lean_object* v_p_815_; lean_object* v_fst_816_; lean_object* v_snd_817_; lean_object* v___x_819_; uint8_t v_isShared_820_; uint8_t v_isSharedCheck_827_; 
v___x_813_ = ((size_t)0ULL);
v___x_814_ = lean_byte_array_uget_uint32_le(v_b_774_, v___x_813_);
lean_dec_ref(v_b_774_);
v_p_815_ = l_Nat_Big_divModSmall(v_a_773_, v___x_814_);
lean_dec_ref(v_a_773_);
v_fst_816_ = lean_ctor_get(v_p_815_, 0);
v_snd_817_ = lean_ctor_get(v_p_815_, 1);
v_isSharedCheck_827_ = !lean_is_exclusive(v_p_815_);
if (v_isSharedCheck_827_ == 0)
{
v___x_819_ = v_p_815_;
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
else
{
lean_inc(v_snd_817_);
lean_inc(v_fst_816_);
lean_dec(v_p_815_);
v___x_819_ = lean_box(0);
v_isShared_820_ = v_isSharedCheck_827_;
goto v_resetjp_818_;
}
v_resetjp_818_:
{
uint32_t v___x_821_; uint64_t v___x_822_; lean_object* v___x_823_; lean_object* v___x_825_; 
v___x_821_ = lean_unbox_uint32(v_snd_817_);
lean_dec(v_snd_817_);
v___x_822_ = lean_uint32_to_uint64(v___x_821_);
v___x_823_ = l_Nat_Big_ofUInt64(v___x_822_);
if (v_isShared_820_ == 0)
{
lean_ctor_set(v___x_819_, 1, v___x_823_);
v___x_825_ = v___x_819_;
goto v_reusejp_824_;
}
else
{
lean_object* v_reuseFailAlloc_826_; 
v_reuseFailAlloc_826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_826_, 0, v_fst_816_);
lean_ctor_set(v_reuseFailAlloc_826_, 1, v___x_823_);
v___x_825_ = v_reuseFailAlloc_826_;
goto v_reusejp_824_;
}
v_reusejp_824_:
{
return v___x_825_;
}
}
}
}
else
{
uint8_t v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
lean_dec_ref(v_b_774_);
v___x_828_ = 0;
v___x_829_ = lean_byte_array_replicate(v___x_783_, v___x_828_);
v___x_830_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_830_, 0, v___x_829_);
lean_ctor_set(v___x_830_, 1, v_a_773_);
return v___x_830_;
}
v___jp_775_:
{
lean_object* v___x_776_; uint8_t v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
v___x_776_ = lean_unsigned_to_nat(0u);
v___x_777_ = 0;
v___x_778_ = lean_byte_array_replicate(v___x_776_, v___x_777_);
v___x_779_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_778_);
lean_ctor_set(v___x_779_, 1, v_a_773_);
return v___x_779_;
}
}
}
LEAN_EXPORT size_t l_Nat_Big_bitLen(lean_object* v_a_831_){
_start:
{
size_t v___x_832_; size_t v___x_833_; size_t v_n_834_; size_t v___x_835_; uint8_t v___x_836_; 
v___x_832_ = lean_sarray_size(v_a_831_);
v___x_833_ = ((size_t)2ULL);
v_n_834_ = lean_usize_shift_right(v___x_832_, v___x_833_);
v___x_835_ = ((size_t)0ULL);
v___x_836_ = lean_usize_dec_eq(v_n_834_, v___x_835_);
if (v___x_836_ == 0)
{
size_t v___x_837_; size_t v___x_838_; size_t v___x_839_; size_t v___x_840_; size_t v___x_841_; uint32_t v___x_842_; uint32_t v___x_843_; size_t v___x_844_; size_t v___x_845_; size_t v___x_846_; 
v___x_837_ = ((size_t)1ULL);
v___x_838_ = lean_usize_sub(v_n_834_, v___x_837_);
v___x_839_ = ((size_t)5ULL);
v___x_840_ = lean_usize_shift_left(v___x_838_, v___x_839_);
v___x_841_ = lean_usize_shift_left(v___x_838_, v___x_833_);
v___x_842_ = lean_byte_array_uget_uint32_le(v_a_831_, v___x_841_);
v___x_843_ = lean_uint32_log2(v___x_842_);
v___x_844_ = lean_uint32_to_usize(v___x_843_);
v___x_845_ = lean_usize_add(v___x_840_, v___x_844_);
v___x_846_ = lean_usize_add(v___x_845_, v___x_837_);
return v___x_846_;
}
else
{
return v___x_835_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_bitLen___boxed(lean_object* v_a_847_){
_start:
{
size_t v_res_848_; lean_object* v_r_849_; 
v_res_848_ = l_Nat_Big_bitLen(v_a_847_);
lean_dec_ref(v_a_847_);
v_r_849_ = lean_box_usize(v_res_848_);
return v_r_849_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow2(size_t v_k_850_){
_start:
{
uint64_t v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v___x_851_ = 1ULL;
v___x_852_ = l_Nat_Big_ofUInt64(v___x_851_);
v___x_853_ = l_Nat_Big_shiftLeft(v___x_852_, v_k_850_);
lean_dec_ref(v___x_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow2___boxed(lean_object* v_k_854_){
_start:
{
size_t v_k_boxed_855_; lean_object* v_res_856_; 
v_k_boxed_855_ = lean_unbox_usize(v_k_854_);
lean_dec(v_k_854_);
v_res_856_ = l_Nat_Big_pow2(v_k_boxed_855_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_recip(lean_object* v_b_857_, size_t v_L_858_){
_start:
{
lean_object* v___y_860_; size_t v___y_861_; lean_object* v___y_905_; size_t v___y_922_; size_t v___x_928_; size_t v___x_929_; size_t v_n_930_; size_t v___x_931_; uint8_t v___x_932_; 
v___x_928_ = lean_sarray_size(v_b_857_);
v___x_929_ = ((size_t)2ULL);
v_n_930_ = lean_usize_shift_right(v___x_928_, v___x_929_);
v___x_931_ = ((size_t)0ULL);
v___x_932_ = lean_usize_dec_eq(v_n_930_, v___x_931_);
if (v___x_932_ == 0)
{
size_t v___x_933_; size_t v___x_934_; size_t v___x_935_; size_t v___x_936_; size_t v___x_937_; uint32_t v___x_938_; uint32_t v___x_939_; size_t v___x_940_; size_t v___x_941_; size_t v___x_942_; 
v___x_933_ = ((size_t)1ULL);
v___x_934_ = lean_usize_sub(v_n_930_, v___x_933_);
v___x_935_ = ((size_t)5ULL);
v___x_936_ = lean_usize_shift_left(v___x_934_, v___x_935_);
v___x_937_ = lean_usize_shift_left(v___x_934_, v___x_929_);
v___x_938_ = lean_byte_array_uget_uint32_le(v_b_857_, v___x_937_);
v___x_939_ = lean_uint32_log2(v___x_938_);
v___x_940_ = lean_uint32_to_usize(v___x_939_);
v___x_941_ = lean_usize_add(v___x_936_, v___x_940_);
v___x_942_ = lean_usize_add(v___x_941_, v___x_933_);
v___y_922_ = v___x_942_;
goto v___jp_921_;
}
else
{
v___y_922_ = v___x_931_;
goto v___jp_921_;
}
v___jp_859_:
{
size_t v___x_862_; uint8_t v___x_863_; 
v___x_862_ = ((size_t)2048ULL);
v___x_863_ = lean_usize_dec_lt(v_L_858_, v___x_862_);
if (v___x_863_ == 0)
{
size_t v___x_864_; size_t v___x_865_; size_t v_h_866_; lean_object* v_y_867_; size_t v___x_868_; uint64_t v___x_869_; lean_object* v___x_870_; lean_object* v_t_871_; lean_object* v_p_872_; size_t v___x_873_; size_t v___x_874_; size_t v_sh_875_; size_t v___x_876_; lean_object* v_base_877_; uint8_t v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; uint8_t v___x_882_; 
v___x_864_ = ((size_t)1ULL);
v___x_865_ = lean_usize_shift_right(v_L_858_, v___x_864_);
v_h_866_ = lean_usize_add(v___x_865_, v___x_864_);
lean_inc_ref(v___y_860_);
v_y_867_ = l_Nat_Big_recip(v___y_860_, v_h_866_);
v___x_868_ = lean_usize_add(v___y_861_, v_h_866_);
v___x_869_ = 1ULL;
v___x_870_ = l_Nat_Big_ofUInt64(v___x_869_);
v_t_871_ = l_Nat_Big_shiftLeft(v___x_870_, v___x_868_);
lean_dec_ref(v___x_870_);
v_p_872_ = l_Nat_Big_mul(v___y_860_, v_y_867_);
lean_dec_ref(v___y_860_);
v___x_873_ = lean_usize_shift_left(v_h_866_, v___x_864_);
v___x_874_ = lean_usize_add(v___y_861_, v___x_873_);
v_sh_875_ = lean_usize_sub(v___x_874_, v_L_858_);
v___x_876_ = lean_usize_sub(v_L_858_, v_h_866_);
v_base_877_ = l_Nat_Big_shiftLeft(v_y_867_, v___x_876_);
v___x_878_ = l_Nat_Big_cmp(v_p_872_, v_t_871_);
v___x_879_ = lean_box(v___x_878_);
v___x_880_ = lean_obj_tag_nat(v___x_879_);
lean_dec(v___x_879_);
v___x_881_ = lean_unsigned_to_nat(2u);
v___x_882_ = lean_nat_dec_eq(v___x_880_, v___x_881_);
if (v___x_882_ == 0)
{
lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_885_; lean_object* v___x_886_; 
v___x_883_ = l_Nat_Big_sub(v_t_871_, v_p_872_);
lean_dec_ref(v_p_872_);
lean_dec_ref(v_t_871_);
v___x_884_ = l_Nat_Big_mul(v_y_867_, v___x_883_);
lean_dec_ref(v___x_883_);
lean_dec_ref(v_y_867_);
v___x_885_ = l_Nat_Big_shiftRight(v___x_884_, v_sh_875_);
lean_dec_ref(v___x_884_);
v___x_886_ = l_Nat_Big_add(v_base_877_, v___x_885_);
lean_dec_ref(v___x_885_);
lean_dec_ref(v_base_877_);
return v___x_886_;
}
else
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v_d_889_; uint8_t v___x_890_; lean_object* v___x_891_; lean_object* v___x_892_; uint8_t v___x_893_; 
v___x_887_ = l_Nat_Big_sub(v_p_872_, v_t_871_);
lean_dec_ref(v_t_871_);
lean_dec_ref(v_p_872_);
v___x_888_ = l_Nat_Big_mul(v_y_867_, v___x_887_);
lean_dec_ref(v___x_887_);
lean_dec_ref(v_y_867_);
v_d_889_ = l_Nat_Big_shiftRight(v___x_888_, v_sh_875_);
lean_dec_ref(v___x_888_);
v___x_890_ = l_Nat_Big_cmp(v_d_889_, v_base_877_);
v___x_891_ = lean_box(v___x_890_);
v___x_892_ = lean_obj_tag_nat(v___x_891_);
lean_dec(v___x_891_);
v___x_893_ = lean_nat_dec_eq(v___x_892_, v___x_881_);
if (v___x_893_ == 0)
{
lean_object* v___x_894_; 
v___x_894_ = l_Nat_Big_sub(v_base_877_, v_d_889_);
lean_dec_ref(v_d_889_);
lean_dec_ref(v_base_877_);
return v___x_894_;
}
else
{
lean_object* v___x_895_; uint8_t v___x_896_; lean_object* v___x_897_; 
lean_dec_ref(v_d_889_);
lean_dec_ref(v_base_877_);
v___x_895_ = lean_unsigned_to_nat(0u);
v___x_896_ = 0;
v___x_897_ = lean_byte_array_replicate(v___x_895_, v___x_896_);
return v___x_897_;
}
}
}
else
{
size_t v___x_898_; uint64_t v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v_fst_903_; 
v___x_898_ = lean_usize_add(v___y_861_, v_L_858_);
v___x_899_ = 1ULL;
v___x_900_ = l_Nat_Big_ofUInt64(v___x_899_);
v___x_901_ = l_Nat_Big_shiftLeft(v___x_900_, v___x_898_);
lean_dec_ref(v___x_900_);
v___x_902_ = l_Nat_Big_divModBasecase(v___x_901_, v___y_860_);
v_fst_903_ = lean_ctor_get(v___x_902_, 0);
lean_inc(v_fst_903_);
lean_dec_ref(v___x_902_);
return v_fst_903_;
}
}
v___jp_904_:
{
size_t v___x_906_; size_t v___x_907_; size_t v_n_908_; size_t v___x_909_; uint8_t v___x_910_; 
v___x_906_ = lean_sarray_size(v___y_905_);
v___x_907_ = ((size_t)2ULL);
v_n_908_ = lean_usize_shift_right(v___x_906_, v___x_907_);
v___x_909_ = ((size_t)0ULL);
v___x_910_ = lean_usize_dec_eq(v_n_908_, v___x_909_);
if (v___x_910_ == 0)
{
size_t v___x_911_; size_t v___x_912_; size_t v___x_913_; size_t v___x_914_; size_t v___x_915_; uint32_t v___x_916_; uint32_t v___x_917_; size_t v___x_918_; size_t v___x_919_; size_t v___x_920_; 
v___x_911_ = ((size_t)1ULL);
v___x_912_ = lean_usize_sub(v_n_908_, v___x_911_);
v___x_913_ = ((size_t)5ULL);
v___x_914_ = lean_usize_shift_left(v___x_912_, v___x_913_);
v___x_915_ = lean_usize_shift_left(v___x_912_, v___x_907_);
v___x_916_ = lean_byte_array_uget_uint32_le(v___y_905_, v___x_915_);
v___x_917_ = lean_uint32_log2(v___x_916_);
v___x_918_ = lean_uint32_to_usize(v___x_917_);
v___x_919_ = lean_usize_add(v___x_914_, v___x_918_);
v___x_920_ = lean_usize_add(v___x_919_, v___x_911_);
v___y_860_ = v___y_905_;
v___y_861_ = v___x_920_;
goto v___jp_859_;
}
else
{
v___y_860_ = v___y_905_;
v___y_861_ = v___x_909_;
goto v___jp_859_;
}
}
v___jp_921_:
{
size_t v___x_923_; size_t v___x_924_; uint8_t v___x_925_; 
v___x_923_ = ((size_t)64ULL);
v___x_924_ = lean_usize_add(v_L_858_, v___x_923_);
v___x_925_ = lean_usize_dec_lt(v___x_924_, v___y_922_);
if (v___x_925_ == 0)
{
v___y_905_ = v_b_857_;
goto v___jp_904_;
}
else
{
size_t v___x_926_; lean_object* v___x_927_; 
v___x_926_ = lean_usize_sub(v___y_922_, v___x_924_);
v___x_927_ = l_Nat_Big_shiftRight(v_b_857_, v___x_926_);
lean_dec_ref(v_b_857_);
v___y_905_ = v___x_927_;
goto v___jp_904_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_recip___boxed(lean_object* v_b_943_, lean_object* v_L_944_){
_start:
{
size_t v_L_boxed_945_; lean_object* v_res_946_; 
v_L_boxed_945_ = lean_unbox_usize(v_L_944_);
lean_dec(v_L_944_);
v_res_946_ = l_Nat_Big_recip(v_b_943_, v_L_boxed_945_);
return v_res_946_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_newtonDown(lean_object* v_a_947_, lean_object* v_b_948_, lean_object* v_fuel_949_, lean_object* v_q_950_, lean_object* v_qb_951_){
_start:
{
uint64_t v___x_952_; lean_object* v___x_953_; lean_object* v_q_954_; lean_object* v_qb_955_; uint8_t v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; 
v___x_952_ = 1ULL;
v___x_953_ = l_Nat_Big_ofUInt64(v___x_952_);
v_q_954_ = l_Nat_Big_sub(v_q_950_, v___x_953_);
lean_dec_ref(v___x_953_);
lean_dec_ref(v_q_950_);
v_qb_955_ = l_Nat_Big_sub(v_qb_951_, v_b_948_);
lean_dec_ref(v_qb_951_);
v___x_956_ = l_Nat_Big_cmp(v_qb_955_, v_a_947_);
v___x_957_ = lean_box(v___x_956_);
v___x_958_ = lean_obj_tag_nat(v___x_957_);
lean_dec(v___x_957_);
v___x_959_ = lean_unsigned_to_nat(2u);
v___x_960_ = lean_nat_dec_eq(v___x_958_, v___x_959_);
if (v___x_960_ == 0)
{
lean_object* v___x_961_; lean_object* v___x_962_; 
lean_dec(v_fuel_949_);
lean_dec_ref(v_b_948_);
v___x_961_ = l_Nat_Big_sub(v_a_947_, v_qb_955_);
lean_dec_ref(v_qb_955_);
lean_dec_ref(v_a_947_);
v___x_962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_962_, 0, v_q_954_);
lean_ctor_set(v___x_962_, 1, v___x_961_);
return v___x_962_;
}
else
{
lean_object* v_zero_963_; uint8_t v_isZero_964_; 
v_zero_963_ = lean_unsigned_to_nat(0u);
v_isZero_964_ = lean_nat_dec_eq(v_fuel_949_, v_zero_963_);
if (v_isZero_964_ == 1)
{
lean_object* v___x_965_; 
lean_dec_ref(v_qb_955_);
lean_dec_ref(v_q_954_);
lean_dec(v_fuel_949_);
v___x_965_ = l_Nat_Big_divModBasecase(v_a_947_, v_b_948_);
return v___x_965_;
}
else
{
lean_object* v_one_966_; lean_object* v_n_967_; 
v_one_966_ = lean_unsigned_to_nat(1u);
v_n_967_ = lean_nat_sub(v_fuel_949_, v_one_966_);
lean_dec(v_fuel_949_);
v_fuel_949_ = v_n_967_;
v_q_950_ = v_q_954_;
v_qb_951_ = v_qb_955_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_newtonUp(lean_object* v_a_969_, lean_object* v_b_970_, lean_object* v_fuel_971_, lean_object* v_q_972_, lean_object* v_r_973_){
_start:
{
uint8_t v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; uint8_t v___x_978_; 
v___x_974_ = l_Nat_Big_cmp(v_r_973_, v_b_970_);
v___x_975_ = lean_box(v___x_974_);
v___x_976_ = lean_obj_tag_nat(v___x_975_);
lean_dec(v___x_975_);
v___x_977_ = lean_unsigned_to_nat(0u);
v___x_978_ = lean_nat_dec_eq(v___x_976_, v___x_977_);
if (v___x_978_ == 0)
{
uint8_t v_isZero_979_; 
v_isZero_979_ = lean_nat_dec_eq(v_fuel_971_, v___x_977_);
if (v_isZero_979_ == 1)
{
lean_object* v___x_980_; 
lean_dec_ref(v_r_973_);
lean_dec_ref(v_q_972_);
lean_dec(v_fuel_971_);
v___x_980_ = l_Nat_Big_divModBasecase(v_a_969_, v_b_970_);
return v___x_980_;
}
else
{
lean_object* v_one_981_; lean_object* v_n_982_; uint64_t v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v_one_981_ = lean_unsigned_to_nat(1u);
v_n_982_ = lean_nat_sub(v_fuel_971_, v_one_981_);
lean_dec(v_fuel_971_);
v___x_983_ = 1ULL;
v___x_984_ = l_Nat_Big_ofUInt64(v___x_983_);
v___x_985_ = l_Nat_Big_add(v_q_972_, v___x_984_);
lean_dec_ref(v___x_984_);
lean_dec_ref(v_q_972_);
v___x_986_ = l_Nat_Big_sub(v_r_973_, v_b_970_);
lean_dec_ref(v_r_973_);
v_fuel_971_ = v_n_982_;
v_q_972_ = v___x_985_;
v_r_973_ = v___x_986_;
goto _start;
}
}
else
{
lean_object* v___x_988_; 
lean_dec(v_fuel_971_);
lean_dec_ref(v_b_970_);
lean_dec_ref(v_a_969_);
v___x_988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_988_, 0, v_q_972_);
lean_ctor_set(v___x_988_, 1, v_r_973_);
return v___x_988_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_newtonFinish(lean_object* v_a_989_, lean_object* v_b_990_, lean_object* v_q_991_){
_start:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; uint8_t v___x_998_; 
v___x_992_ = l_Nat_Big_BigNat_n(v_q_991_);
v___x_993_ = l_Nat_Big_BigNat_n(v_b_990_);
v___x_994_ = lean_nat_add(v___x_992_, v___x_993_);
lean_dec(v___x_993_);
lean_dec(v___x_992_);
v___x_995_ = l_Nat_Big_BigNat_n(v_a_989_);
v___x_996_ = lean_unsigned_to_nat(2u);
v___x_997_ = lean_nat_add(v___x_995_, v___x_996_);
lean_dec(v___x_995_);
v___x_998_ = lean_nat_dec_le(v___x_994_, v___x_997_);
lean_dec(v___x_997_);
lean_dec(v___x_994_);
if (v___x_998_ == 0)
{
lean_object* v___x_999_; 
lean_dec_ref(v_q_991_);
v___x_999_ = l_Nat_Big_divModBasecase(v_a_989_, v_b_990_);
return v___x_999_;
}
else
{
lean_object* v_qb_1000_; uint8_t v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; uint8_t v___x_1004_; 
v_qb_1000_ = l_Nat_Big_mul(v_q_991_, v_b_990_);
v___x_1001_ = l_Nat_Big_cmp(v_qb_1000_, v_a_989_);
v___x_1002_ = lean_box(v___x_1001_);
v___x_1003_ = lean_obj_tag_nat(v___x_1002_);
lean_dec(v___x_1002_);
v___x_1004_ = lean_nat_dec_eq(v___x_1003_, v___x_996_);
if (v___x_1004_ == 0)
{
lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v___x_1005_ = lean_unsigned_to_nat(64u);
v___x_1006_ = l_Nat_Big_sub(v_a_989_, v_qb_1000_);
lean_dec_ref(v_qb_1000_);
v___x_1007_ = l_Nat_Big_newtonUp(v_a_989_, v_b_990_, v___x_1005_, v_q_991_, v___x_1006_);
return v___x_1007_;
}
else
{
lean_object* v___x_1008_; lean_object* v___x_1009_; 
v___x_1008_ = lean_unsigned_to_nat(64u);
v___x_1009_ = l_Nat_Big_newtonDown(v_a_989_, v_b_990_, v___x_1008_, v_q_991_, v_qb_1000_);
return v___x_1009_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divModNewton(lean_object* v_a_1010_, lean_object* v_b_1011_){
_start:
{
size_t v___y_1013_; size_t v___y_1014_; lean_object* v___y_1015_; size_t v___y_1016_; size_t v___y_1041_; size_t v___y_1042_; size_t v___y_1053_; size_t v___x_1069_; size_t v___x_1070_; size_t v_n_1071_; size_t v___x_1072_; uint8_t v___x_1073_; 
v___x_1069_ = lean_sarray_size(v_b_1011_);
v___x_1070_ = ((size_t)2ULL);
v_n_1071_ = lean_usize_shift_right(v___x_1069_, v___x_1070_);
v___x_1072_ = ((size_t)0ULL);
v___x_1073_ = lean_usize_dec_eq(v_n_1071_, v___x_1072_);
if (v___x_1073_ == 0)
{
size_t v___x_1074_; size_t v___x_1075_; size_t v___x_1076_; size_t v___x_1077_; size_t v___x_1078_; uint32_t v___x_1079_; uint32_t v___x_1080_; size_t v___x_1081_; size_t v___x_1082_; size_t v___x_1083_; 
v___x_1074_ = ((size_t)1ULL);
v___x_1075_ = lean_usize_sub(v_n_1071_, v___x_1074_);
v___x_1076_ = ((size_t)5ULL);
v___x_1077_ = lean_usize_shift_left(v___x_1075_, v___x_1076_);
v___x_1078_ = lean_usize_shift_left(v___x_1075_, v___x_1070_);
v___x_1079_ = lean_byte_array_uget_uint32_le(v_b_1011_, v___x_1078_);
v___x_1080_ = lean_uint32_log2(v___x_1079_);
v___x_1081_ = lean_uint32_to_usize(v___x_1080_);
v___x_1082_ = lean_usize_add(v___x_1077_, v___x_1081_);
v___x_1083_ = lean_usize_add(v___x_1082_, v___x_1074_);
v___y_1053_ = v___x_1083_;
goto v___jp_1052_;
}
else
{
v___y_1053_ = v___x_1072_;
goto v___jp_1052_;
}
v___jp_1012_:
{
lean_object* v___x_1017_; lean_object* v___x_1018_; size_t v___x_1019_; size_t v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; 
v___x_1017_ = l_Nat_Big_shiftRight(v_a_1010_, v___y_1016_);
v___x_1018_ = l_Nat_Big_mul(v___x_1017_, v___y_1015_);
lean_dec_ref(v___y_1015_);
lean_dec_ref(v___x_1017_);
v___x_1019_ = lean_usize_add(v___y_1014_, v___y_1013_);
v___x_1020_ = lean_usize_sub(v___x_1019_, v___y_1016_);
v___x_1021_ = l_Nat_Big_shiftRight(v___x_1018_, v___x_1020_);
lean_dec_ref(v___x_1018_);
v___x_1022_ = l_Nat_Big_BigNat_n(v___x_1021_);
v___x_1023_ = l_Nat_Big_BigNat_n(v_b_1011_);
v___x_1024_ = lean_nat_add(v___x_1022_, v___x_1023_);
lean_dec(v___x_1023_);
lean_dec(v___x_1022_);
v___x_1025_ = l_Nat_Big_BigNat_n(v_a_1010_);
v___x_1026_ = lean_unsigned_to_nat(2u);
v___x_1027_ = lean_nat_add(v___x_1025_, v___x_1026_);
lean_dec(v___x_1025_);
v___x_1028_ = lean_nat_dec_le(v___x_1024_, v___x_1027_);
lean_dec(v___x_1027_);
lean_dec(v___x_1024_);
if (v___x_1028_ == 0)
{
lean_object* v___x_1029_; 
lean_dec_ref(v___x_1021_);
v___x_1029_ = l_Nat_Big_divModBasecase(v_a_1010_, v_b_1011_);
return v___x_1029_;
}
else
{
lean_object* v_qb_1030_; uint8_t v___x_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; uint8_t v___x_1034_; 
v_qb_1030_ = l_Nat_Big_mul(v___x_1021_, v_b_1011_);
v___x_1031_ = l_Nat_Big_cmp(v_qb_1030_, v_a_1010_);
v___x_1032_ = lean_box(v___x_1031_);
v___x_1033_ = lean_obj_tag_nat(v___x_1032_);
lean_dec(v___x_1032_);
v___x_1034_ = lean_nat_dec_eq(v___x_1033_, v___x_1026_);
if (v___x_1034_ == 0)
{
lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v___x_1035_ = lean_unsigned_to_nat(64u);
v___x_1036_ = l_Nat_Big_sub(v_a_1010_, v_qb_1030_);
lean_dec_ref(v_qb_1030_);
v___x_1037_ = l_Nat_Big_newtonUp(v_a_1010_, v_b_1011_, v___x_1035_, v___x_1021_, v___x_1036_);
return v___x_1037_;
}
else
{
lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1038_ = lean_unsigned_to_nat(64u);
v___x_1039_ = l_Nat_Big_newtonDown(v_a_1010_, v_b_1011_, v___x_1038_, v___x_1021_, v_qb_1030_);
return v___x_1039_;
}
}
}
v___jp_1040_:
{
size_t v___x_1043_; size_t v___x_1044_; size_t v_L_1045_; lean_object* v_x_1046_; size_t v___x_1047_; size_t v___x_1048_; uint8_t v___x_1049_; 
v___x_1043_ = lean_usize_sub(v___y_1042_, v___y_1041_);
v___x_1044_ = ((size_t)1ULL);
v_L_1045_ = lean_usize_add(v___x_1043_, v___x_1044_);
lean_inc_ref(v_b_1011_);
v_x_1046_ = l_Nat_Big_recip(v_b_1011_, v_L_1045_);
v___x_1047_ = ((size_t)64ULL);
v___x_1048_ = lean_usize_add(v_L_1045_, v___x_1047_);
v___x_1049_ = lean_usize_dec_lt(v___x_1048_, v___y_1042_);
if (v___x_1049_ == 0)
{
size_t v___x_1050_; 
v___x_1050_ = ((size_t)0ULL);
v___y_1013_ = v_L_1045_;
v___y_1014_ = v___y_1041_;
v___y_1015_ = v_x_1046_;
v___y_1016_ = v___x_1050_;
goto v___jp_1012_;
}
else
{
size_t v___x_1051_; 
v___x_1051_ = lean_usize_sub(v___y_1042_, v___x_1048_);
v___y_1013_ = v_L_1045_;
v___y_1014_ = v___y_1041_;
v___y_1015_ = v_x_1046_;
v___y_1016_ = v___x_1051_;
goto v___jp_1012_;
}
}
v___jp_1052_:
{
size_t v___x_1054_; size_t v___x_1055_; size_t v_n_1056_; size_t v___x_1057_; uint8_t v___x_1058_; 
v___x_1054_ = lean_sarray_size(v_a_1010_);
v___x_1055_ = ((size_t)2ULL);
v_n_1056_ = lean_usize_shift_right(v___x_1054_, v___x_1055_);
v___x_1057_ = ((size_t)0ULL);
v___x_1058_ = lean_usize_dec_eq(v_n_1056_, v___x_1057_);
if (v___x_1058_ == 0)
{
size_t v___x_1059_; size_t v___x_1060_; size_t v___x_1061_; size_t v___x_1062_; size_t v___x_1063_; uint32_t v___x_1064_; uint32_t v___x_1065_; size_t v___x_1066_; size_t v___x_1067_; size_t v___x_1068_; 
v___x_1059_ = ((size_t)1ULL);
v___x_1060_ = lean_usize_sub(v_n_1056_, v___x_1059_);
v___x_1061_ = ((size_t)5ULL);
v___x_1062_ = lean_usize_shift_left(v___x_1060_, v___x_1061_);
v___x_1063_ = lean_usize_shift_left(v___x_1060_, v___x_1055_);
v___x_1064_ = lean_byte_array_uget_uint32_le(v_a_1010_, v___x_1063_);
v___x_1065_ = lean_uint32_log2(v___x_1064_);
v___x_1066_ = lean_uint32_to_usize(v___x_1065_);
v___x_1067_ = lean_usize_add(v___x_1062_, v___x_1066_);
v___x_1068_ = lean_usize_add(v___x_1067_, v___x_1059_);
v___y_1041_ = v___y_1053_;
v___y_1042_ = v___x_1068_;
goto v___jp_1040_;
}
else
{
v___y_1041_ = v___y_1053_;
v___y_1042_ = v___x_1057_;
goto v___jp_1040_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_divMod(lean_object* v_a_1084_, lean_object* v_b_1085_){
_start:
{
size_t v___y_1087_; size_t v___y_1088_; size_t v___y_1097_; size_t v___x_1113_; size_t v___x_1114_; size_t v_n_1115_; size_t v___x_1116_; uint8_t v___x_1117_; 
v___x_1113_ = lean_sarray_size(v_b_1085_);
v___x_1114_ = ((size_t)2ULL);
v_n_1115_ = lean_usize_shift_right(v___x_1113_, v___x_1114_);
v___x_1116_ = ((size_t)0ULL);
v___x_1117_ = lean_usize_dec_eq(v_n_1115_, v___x_1116_);
if (v___x_1117_ == 0)
{
size_t v___x_1118_; size_t v___x_1119_; size_t v___x_1120_; size_t v___x_1121_; size_t v___x_1122_; uint32_t v___x_1123_; uint32_t v___x_1124_; size_t v___x_1125_; size_t v___x_1126_; size_t v___x_1127_; 
v___x_1118_ = ((size_t)1ULL);
v___x_1119_ = lean_usize_sub(v_n_1115_, v___x_1118_);
v___x_1120_ = ((size_t)5ULL);
v___x_1121_ = lean_usize_shift_left(v___x_1119_, v___x_1120_);
v___x_1122_ = lean_usize_shift_left(v___x_1119_, v___x_1114_);
v___x_1123_ = lean_byte_array_uget_uint32_le(v_b_1085_, v___x_1122_);
v___x_1124_ = lean_uint32_log2(v___x_1123_);
v___x_1125_ = lean_uint32_to_usize(v___x_1124_);
v___x_1126_ = lean_usize_add(v___x_1121_, v___x_1125_);
v___x_1127_ = lean_usize_add(v___x_1126_, v___x_1118_);
v___y_1097_ = v___x_1127_;
goto v___jp_1096_;
}
else
{
v___y_1097_ = v___x_1116_;
goto v___jp_1096_;
}
v___jp_1086_:
{
size_t v___x_1089_; uint8_t v___x_1090_; 
v___x_1089_ = ((size_t)24576ULL);
v___x_1090_ = lean_usize_dec_le(v___x_1089_, v___y_1087_);
if (v___x_1090_ == 0)
{
lean_object* v___x_1091_; 
v___x_1091_ = l_Nat_Big_divModBasecase(v_a_1084_, v_b_1085_);
return v___x_1091_;
}
else
{
size_t v___x_1092_; uint8_t v___x_1093_; 
v___x_1092_ = lean_usize_add(v___y_1087_, v___x_1089_);
v___x_1093_ = lean_usize_dec_le(v___x_1092_, v___y_1088_);
if (v___x_1093_ == 0)
{
lean_object* v___x_1094_; 
v___x_1094_ = l_Nat_Big_divModBasecase(v_a_1084_, v_b_1085_);
return v___x_1094_;
}
else
{
lean_object* v___x_1095_; 
v___x_1095_ = l_Nat_Big_divModNewton(v_a_1084_, v_b_1085_);
return v___x_1095_;
}
}
}
v___jp_1096_:
{
size_t v___x_1098_; size_t v___x_1099_; size_t v_n_1100_; size_t v___x_1101_; uint8_t v___x_1102_; 
v___x_1098_ = lean_sarray_size(v_a_1084_);
v___x_1099_ = ((size_t)2ULL);
v_n_1100_ = lean_usize_shift_right(v___x_1098_, v___x_1099_);
v___x_1101_ = ((size_t)0ULL);
v___x_1102_ = lean_usize_dec_eq(v_n_1100_, v___x_1101_);
if (v___x_1102_ == 0)
{
size_t v___x_1103_; size_t v___x_1104_; size_t v___x_1105_; size_t v___x_1106_; size_t v___x_1107_; uint32_t v___x_1108_; uint32_t v___x_1109_; size_t v___x_1110_; size_t v___x_1111_; size_t v___x_1112_; 
v___x_1103_ = ((size_t)1ULL);
v___x_1104_ = lean_usize_sub(v_n_1100_, v___x_1103_);
v___x_1105_ = ((size_t)5ULL);
v___x_1106_ = lean_usize_shift_left(v___x_1104_, v___x_1105_);
v___x_1107_ = lean_usize_shift_left(v___x_1104_, v___x_1099_);
v___x_1108_ = lean_byte_array_uget_uint32_le(v_a_1084_, v___x_1107_);
v___x_1109_ = lean_uint32_log2(v___x_1108_);
v___x_1110_ = lean_uint32_to_usize(v___x_1109_);
v___x_1111_ = lean_usize_add(v___x_1106_, v___x_1110_);
v___x_1112_ = lean_usize_add(v___x_1111_, v___x_1103_);
v___y_1087_ = v___y_1097_;
v___y_1088_ = v___x_1112_;
goto v___jp_1086_;
}
else
{
v___y_1087_ = v___y_1097_;
v___y_1088_ = v___x_1101_;
goto v___jp_1086_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_gcdLoop(lean_object* v_x_1128_, lean_object* v_x_1129_, lean_object* v_x_1130_){
_start:
{
lean_object* v_zero_1131_; uint8_t v_isZero_1132_; 
v_zero_1131_ = lean_unsigned_to_nat(0u);
v_isZero_1132_ = lean_nat_dec_eq(v_x_1128_, v_zero_1131_);
if (v_isZero_1132_ == 1)
{
lean_dec_ref(v_x_1130_);
lean_dec(v_x_1128_);
return v_x_1129_;
}
else
{
size_t v___x_1133_; size_t v___x_1134_; size_t v___x_1135_; size_t v___x_1136_; uint8_t v___x_1137_; 
v___x_1133_ = lean_sarray_size(v_x_1130_);
v___x_1134_ = ((size_t)2ULL);
v___x_1135_ = lean_usize_shift_right(v___x_1133_, v___x_1134_);
v___x_1136_ = ((size_t)0ULL);
v___x_1137_ = lean_usize_dec_eq(v___x_1135_, v___x_1136_);
if (v___x_1137_ == 0)
{
lean_object* v___x_1138_; lean_object* v_snd_1139_; lean_object* v_one_1140_; lean_object* v_n_1141_; 
lean_inc_ref(v_x_1130_);
v___x_1138_ = l_Nat_Big_divMod(v_x_1129_, v_x_1130_);
v_snd_1139_ = lean_ctor_get(v___x_1138_, 1);
lean_inc(v_snd_1139_);
lean_dec_ref(v___x_1138_);
v_one_1140_ = lean_unsigned_to_nat(1u);
v_n_1141_ = lean_nat_sub(v_x_1128_, v_one_1140_);
lean_dec(v_x_1128_);
v_x_1128_ = v_n_1141_;
v_x_1129_ = v_x_1130_;
v_x_1130_ = v_snd_1139_;
goto _start;
}
else
{
lean_dec_ref(v_x_1130_);
lean_dec(v_x_1128_);
return v_x_1129_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_gcd(lean_object* v_a_1143_, lean_object* v_b_1144_){
_start:
{
lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; lean_object* v___x_1148_; lean_object* v___x_1149_; lean_object* v___x_1150_; lean_object* v___x_1151_; lean_object* v___x_1152_; 
v___x_1145_ = lean_unsigned_to_nat(64u);
v___x_1146_ = l_Nat_Big_BigNat_n(v_a_1143_);
v___x_1147_ = l_Nat_Big_BigNat_n(v_b_1144_);
v___x_1148_ = lean_nat_add(v___x_1146_, v___x_1147_);
lean_dec(v___x_1147_);
lean_dec(v___x_1146_);
v___x_1149_ = lean_nat_mul(v___x_1145_, v___x_1148_);
lean_dec(v___x_1148_);
v___x_1150_ = lean_unsigned_to_nat(2u);
v___x_1151_ = lean_nat_add(v___x_1149_, v___x_1150_);
lean_dec(v___x_1149_);
v___x_1152_ = l_Nat_Big_gcdLoop(v___x_1151_, v_a_1143_, v_b_1144_);
return v___x_1152_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powModLoop(lean_object* v_e_1153_, lean_object* v_m_1154_, size_t v_nbits_1155_, size_t v_i_1156_, lean_object* v_base_1157_, lean_object* v_acc_1158_){
_start:
{
lean_object* v___y_1160_; uint32_t v___y_1170_; uint8_t v___x_1181_; 
v___x_1181_ = lean_usize_dec_lt(v_i_1156_, v_nbits_1155_);
if (v___x_1181_ == 0)
{
lean_dec_ref(v_base_1157_);
lean_dec_ref(v_m_1154_);
return v_acc_1158_;
}
else
{
size_t v___x_1182_; size_t v___x_1183_; size_t v___x_1184_; size_t v___x_1185_; size_t v___x_1186_; uint8_t v___x_1187_; 
v___x_1182_ = ((size_t)5ULL);
v___x_1183_ = lean_usize_shift_right(v_i_1156_, v___x_1182_);
v___x_1184_ = lean_sarray_size(v_e_1153_);
v___x_1185_ = ((size_t)2ULL);
v___x_1186_ = lean_usize_shift_right(v___x_1184_, v___x_1185_);
v___x_1187_ = lean_usize_dec_lt(v___x_1183_, v___x_1186_);
if (v___x_1187_ == 0)
{
uint32_t v___x_1188_; 
v___x_1188_ = 0;
v___y_1170_ = v___x_1188_;
goto v___jp_1169_;
}
else
{
size_t v___x_1189_; uint32_t v___x_1190_; 
v___x_1189_ = lean_usize_shift_left(v___x_1183_, v___x_1185_);
v___x_1190_ = lean_byte_array_uget_uint32_le(v_e_1153_, v___x_1189_);
v___y_1170_ = v___x_1190_;
goto v___jp_1169_;
}
}
v___jp_1159_:
{
size_t v___x_1161_; size_t v___x_1162_; uint8_t v___x_1163_; 
v___x_1161_ = ((size_t)1ULL);
v___x_1162_ = lean_usize_add(v_i_1156_, v___x_1161_);
v___x_1163_ = lean_usize_dec_lt(v___x_1162_, v_nbits_1155_);
if (v___x_1163_ == 0)
{
v_i_1156_ = v___x_1162_;
v_acc_1158_ = v___y_1160_;
goto _start;
}
else
{
lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v_snd_1167_; 
v___x_1165_ = l_Nat_Big_mul(v_base_1157_, v_base_1157_);
lean_dec_ref(v_base_1157_);
lean_inc_ref(v_m_1154_);
v___x_1166_ = l_Nat_Big_divMod(v___x_1165_, v_m_1154_);
v_snd_1167_ = lean_ctor_get(v___x_1166_, 1);
lean_inc(v_snd_1167_);
lean_dec_ref(v___x_1166_);
v_i_1156_ = v___x_1162_;
v_base_1157_ = v_snd_1167_;
v_acc_1158_ = v___y_1160_;
goto _start;
}
}
v___jp_1169_:
{
size_t v___x_1171_; size_t v___x_1172_; uint32_t v___x_1173_; uint32_t v___x_1174_; uint32_t v___x_1175_; uint32_t v_bit_1176_; uint8_t v___x_1177_; 
v___x_1171_ = ((size_t)31ULL);
v___x_1172_ = lean_usize_land(v_i_1156_, v___x_1171_);
v___x_1173_ = lean_usize_to_uint32(v___x_1172_);
v___x_1174_ = lean_uint32_shift_right(v___y_1170_, v___x_1173_);
v___x_1175_ = 1;
v_bit_1176_ = lean_uint32_land(v___x_1174_, v___x_1175_);
v___x_1177_ = lean_uint32_dec_eq(v_bit_1176_, v___x_1175_);
if (v___x_1177_ == 0)
{
v___y_1160_ = v_acc_1158_;
goto v___jp_1159_;
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; lean_object* v_snd_1180_; 
v___x_1178_ = l_Nat_Big_mul(v_acc_1158_, v_base_1157_);
lean_dec_ref(v_acc_1158_);
lean_inc_ref(v_m_1154_);
v___x_1179_ = l_Nat_Big_divMod(v___x_1178_, v_m_1154_);
v_snd_1180_ = lean_ctor_get(v___x_1179_, 1);
lean_inc(v_snd_1180_);
lean_dec_ref(v___x_1179_);
v___y_1160_ = v_snd_1180_;
goto v___jp_1159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powModLoop___boxed(lean_object* v_e_1191_, lean_object* v_m_1192_, lean_object* v_nbits_1193_, lean_object* v_i_1194_, lean_object* v_base_1195_, lean_object* v_acc_1196_){
_start:
{
size_t v_nbits_boxed_1197_; size_t v_i_boxed_1198_; lean_object* v_res_1199_; 
v_nbits_boxed_1197_ = lean_unbox_usize(v_nbits_1193_);
lean_dec(v_nbits_1193_);
v_i_boxed_1198_ = lean_unbox_usize(v_i_1194_);
lean_dec(v_i_1194_);
v_res_1199_ = l_Nat_Big_powModLoop(v_e_1191_, v_m_1192_, v_nbits_boxed_1197_, v_i_boxed_1198_, v_base_1195_, v_acc_1196_);
lean_dec_ref(v_e_1191_);
return v_res_1199_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powMod(lean_object* v_a_1200_, lean_object* v_e_1201_, lean_object* v_m_1202_){
_start:
{
size_t v___x_1203_; size_t v___x_1204_; size_t v___x_1205_; size_t v___x_1206_; uint8_t v___x_1207_; 
v___x_1203_ = lean_sarray_size(v_e_1201_);
v___x_1204_ = ((size_t)2ULL);
v___x_1205_ = lean_usize_shift_right(v___x_1203_, v___x_1204_);
v___x_1206_ = ((size_t)0ULL);
v___x_1207_ = lean_usize_dec_eq(v___x_1205_, v___x_1206_);
if (v___x_1207_ == 0)
{
lean_object* v___x_1208_; lean_object* v_snd_1209_; size_t v___x_1210_; size_t v___x_1211_; size_t v___x_1212_; uint64_t v___x_1213_; lean_object* v___x_1214_; lean_object* v___x_1215_; 
lean_inc_ref(v_m_1202_);
v___x_1208_ = l_Nat_Big_divMod(v_a_1200_, v_m_1202_);
v_snd_1209_ = lean_ctor_get(v___x_1208_, 1);
lean_inc(v_snd_1209_);
lean_dec_ref(v___x_1208_);
v___x_1210_ = l_Nat_Big_log2(v_e_1201_);
v___x_1211_ = ((size_t)1ULL);
v___x_1212_ = lean_usize_add(v___x_1210_, v___x_1211_);
v___x_1213_ = 1ULL;
v___x_1214_ = l_Nat_Big_ofUInt64(v___x_1213_);
v___x_1215_ = l_Nat_Big_powModLoop(v_e_1201_, v_m_1202_, v___x_1212_, v___x_1206_, v_snd_1209_, v___x_1214_);
return v___x_1215_;
}
else
{
uint64_t v___x_1216_; lean_object* v___x_1217_; 
lean_dec_ref(v_m_1202_);
lean_dec_ref(v_a_1200_);
v___x_1216_ = 1ULL;
v___x_1217_ = l_Nat_Big_ofUInt64(v___x_1216_);
return v___x_1217_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powMod___boxed(lean_object* v_a_1218_, lean_object* v_e_1219_, lean_object* v_m_1220_){
_start:
{
lean_object* v_res_1221_; 
v_res_1221_ = l_Nat_Big_powMod(v_a_1218_, v_e_1219_, v_m_1220_);
lean_dec_ref(v_e_1219_);
return v_res_1221_;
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
l_Nat_Big_BASE = _init_l_Nat_Big_BASE();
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
