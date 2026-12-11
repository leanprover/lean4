// Lean compiler output
// Module: Init.Data.Nat.Big.Mul
// Imports: public import Init.Data.Nat.Big.Basic import all Init.Data.ByteArray.Extra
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
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_shift_left(size_t, size_t);
uint64_t lean_byte_array_uget_uint64_le(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_byte_array_uset_uint64_le(lean_object*, size_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_mul_hi(uint64_t, uint64_t);
uint8_t lean_uint64_dec_lt(uint64_t, uint64_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_BigNat_n(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_bignum_panic_out_of_memory(lean_object*);
size_t l_Lean_Runtime_Big_BigNat_topNonzero___redArg(lean_object*, size_t);
extern lean_object* l_System_Platform_numBits;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_add(lean_object*, lean_object*);
lean_object* l_Lean_Runtime_Big_sub(lean_object*, lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* l_Lean_Runtime_Big_ofUInt64(uint64_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner___redArg(lean_object*, size_t, size_t, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner(lean_object*, size_t, size_t, lean_object*, uint64_t, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter___redArg(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulBasecase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulBasecase___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Lean_Runtime_Big_clampHi(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_clampHi___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_slice(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_slice___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftDigits(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftDigits___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_powLoop(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_powLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner___redArg(lean_object* v_a_1_, size_t v_la_2_, size_t v_j_3_, uint64_t v_v_4_, size_t v_i_5_, uint64_t v_k_6_, lean_object* v_c_7_){
_start:
{
uint8_t v___x_8_; 
v___x_8_ = lean_usize_dec_lt(v_i_5_, v_la_2_);
if (v___x_8_ == 0)
{
size_t v___x_9_; size_t v___x_10_; size_t v___x_11_; lean_object* v___x_12_; 
v___x_9_ = lean_usize_add(v_j_3_, v_la_2_);
v___x_10_ = ((size_t)3ULL);
v___x_11_ = lean_usize_shift_left(v___x_9_, v___x_10_);
v___x_12_ = lean_byte_array_uset_uint64_le(v_c_7_, v___x_11_, v_k_6_);
return v___x_12_;
}
else
{
size_t v___x_13_; size_t v___x_14_; uint64_t v___x_15_; size_t v___x_16_; size_t v___x_17_; uint64_t v___y_19_; uint64_t v___y_20_; uint64_t v___y_21_; uint64_t v___x_27_; uint64_t v_lo_28_; uint64_t v_hi_29_; uint64_t v_l1_30_; uint64_t v___y_32_; uint8_t v___x_38_; 
v___x_13_ = ((size_t)3ULL);
v___x_14_ = lean_usize_shift_left(v_i_5_, v___x_13_);
v___x_15_ = lean_byte_array_uget_uint64_le(v_a_1_, v___x_14_);
v___x_16_ = lean_usize_add(v_i_5_, v_j_3_);
v___x_17_ = lean_usize_shift_left(v___x_16_, v___x_13_);
v___x_27_ = lean_byte_array_uget_uint64_le(v_c_7_, v___x_17_);
v_lo_28_ = lean_uint64_mul(v___x_15_, v_v_4_);
v_hi_29_ = lean_uint64_mul_hi(v___x_15_, v_v_4_);
v_l1_30_ = lean_uint64_add(v_lo_28_, v___x_27_);
v___x_38_ = lean_uint64_dec_lt(v_l1_30_, v_lo_28_);
if (v___x_38_ == 0)
{
uint64_t v___x_39_; 
v___x_39_ = 0ULL;
v___y_32_ = v___x_39_;
goto v___jp_31_;
}
else
{
uint64_t v___x_40_; 
v___x_40_ = 1ULL;
v___y_32_ = v___x_40_;
goto v___jp_31_;
}
v___jp_18_:
{
uint64_t v___x_22_; size_t v___x_23_; size_t v___x_24_; lean_object* v___x_25_; 
v___x_22_ = lean_uint64_add(v___y_20_, v___y_21_);
v___x_23_ = ((size_t)1ULL);
v___x_24_ = lean_usize_add(v_i_5_, v___x_23_);
v___x_25_ = lean_byte_array_uset_uint64_le(v_c_7_, v___x_17_, v___y_19_);
v_i_5_ = v___x_24_;
v_k_6_ = v___x_22_;
v_c_7_ = v___x_25_;
goto _start;
}
v___jp_31_:
{
uint64_t v_h1_33_; uint64_t v_l2_34_; uint8_t v___x_35_; 
v_h1_33_ = lean_uint64_add(v_hi_29_, v___y_32_);
v_l2_34_ = lean_uint64_add(v_l1_30_, v_k_6_);
v___x_35_ = lean_uint64_dec_lt(v_l2_34_, v_l1_30_);
if (v___x_35_ == 0)
{
uint64_t v___x_36_; 
v___x_36_ = 0ULL;
v___y_19_ = v_l2_34_;
v___y_20_ = v_h1_33_;
v___y_21_ = v___x_36_;
goto v___jp_18_;
}
else
{
uint64_t v___x_37_; 
v___x_37_ = 1ULL;
v___y_19_ = v_l2_34_;
v___y_20_ = v_h1_33_;
v___y_21_ = v___x_37_;
goto v___jp_18_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner___redArg___boxed(lean_object* v_a_41_, lean_object* v_la_42_, lean_object* v_j_43_, lean_object* v_v_44_, lean_object* v_i_45_, lean_object* v_k_46_, lean_object* v_c_47_){
_start:
{
size_t v_la_boxed_48_; size_t v_j_boxed_49_; uint64_t v_v_boxed_50_; size_t v_i_boxed_51_; uint64_t v_k_boxed_52_; lean_object* v_res_53_; 
v_la_boxed_48_ = lean_unbox_usize(v_la_42_);
lean_dec(v_la_42_);
v_j_boxed_49_ = lean_unbox_usize(v_j_43_);
lean_dec(v_j_43_);
v_v_boxed_50_ = lean_unbox_uint64(v_v_44_);
lean_dec_ref(v_v_44_);
v_i_boxed_51_ = lean_unbox_usize(v_i_45_);
lean_dec(v_i_45_);
v_k_boxed_52_ = lean_unbox_uint64(v_k_46_);
lean_dec_ref(v_k_46_);
v_res_53_ = l_Lean_Runtime_Big_mulInner___redArg(v_a_41_, v_la_boxed_48_, v_j_boxed_49_, v_v_boxed_50_, v_i_boxed_51_, v_k_boxed_52_, v_c_47_);
lean_dec_ref(v_a_41_);
return v_res_53_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner(lean_object* v_a_54_, size_t v_la_55_, size_t v_j_56_, lean_object* v_hla_57_, uint64_t v_v_58_, size_t v_i_59_, uint64_t v_k_60_, lean_object* v_c_61_, lean_object* v_hc_62_, lean_object* v___hi_63_){
_start:
{
lean_object* v___x_64_; 
v___x_64_ = l_Lean_Runtime_Big_mulInner___redArg(v_a_54_, v_la_55_, v_j_56_, v_v_58_, v_i_59_, v_k_60_, v_c_61_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulInner___boxed(lean_object* v_a_65_, lean_object* v_la_66_, lean_object* v_j_67_, lean_object* v_hla_68_, lean_object* v_v_69_, lean_object* v_i_70_, lean_object* v_k_71_, lean_object* v_c_72_, lean_object* v_hc_73_, lean_object* v___hi_74_){
_start:
{
size_t v_la_boxed_75_; size_t v_j_boxed_76_; uint64_t v_v_boxed_77_; size_t v_i_boxed_78_; uint64_t v_k_boxed_79_; lean_object* v_res_80_; 
v_la_boxed_75_ = lean_unbox_usize(v_la_66_);
lean_dec(v_la_66_);
v_j_boxed_76_ = lean_unbox_usize(v_j_67_);
lean_dec(v_j_67_);
v_v_boxed_77_ = lean_unbox_uint64(v_v_69_);
lean_dec_ref(v_v_69_);
v_i_boxed_78_ = lean_unbox_usize(v_i_70_);
lean_dec(v_i_70_);
v_k_boxed_79_ = lean_unbox_uint64(v_k_71_);
lean_dec_ref(v_k_71_);
v_res_80_ = l_Lean_Runtime_Big_mulInner(v_a_65_, v_la_boxed_75_, v_j_boxed_76_, v_hla_68_, v_v_boxed_77_, v_i_boxed_78_, v_k_boxed_79_, v_c_72_, v_hc_73_, v___hi_74_);
lean_dec_ref(v_a_65_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter___redArg(lean_object* v_a_81_, lean_object* v_b_82_, size_t v_la_83_, size_t v_lb_84_, size_t v_j_85_, lean_object* v_c_86_){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = lean_usize_dec_lt(v_j_85_, v_lb_84_);
if (v___x_87_ == 0)
{
return v_c_86_;
}
else
{
size_t v___x_88_; size_t v___x_89_; uint64_t v_v_90_; size_t v___x_91_; size_t v___x_92_; uint64_t v___x_93_; uint8_t v___x_94_; 
v___x_88_ = ((size_t)3ULL);
v___x_89_ = lean_usize_shift_left(v_j_85_, v___x_88_);
v_v_90_ = lean_byte_array_uget_uint64_le(v_b_82_, v___x_89_);
v___x_91_ = ((size_t)1ULL);
v___x_92_ = lean_usize_add(v_j_85_, v___x_91_);
v___x_93_ = 0ULL;
v___x_94_ = lean_uint64_dec_eq(v_v_90_, v___x_93_);
if (v___x_94_ == 0)
{
size_t v___x_95_; lean_object* v___x_96_; 
v___x_95_ = ((size_t)0ULL);
v___x_96_ = l_Lean_Runtime_Big_mulInner___redArg(v_a_81_, v_la_83_, v_j_85_, v_v_90_, v___x_95_, v___x_93_, v_c_86_);
v_j_85_ = v___x_92_;
v_c_86_ = v___x_96_;
goto _start;
}
else
{
v_j_85_ = v___x_92_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter___redArg___boxed(lean_object* v_a_99_, lean_object* v_b_100_, lean_object* v_la_101_, lean_object* v_lb_102_, lean_object* v_j_103_, lean_object* v_c_104_){
_start:
{
size_t v_la_boxed_105_; size_t v_lb_boxed_106_; size_t v_j_boxed_107_; lean_object* v_res_108_; 
v_la_boxed_105_ = lean_unbox_usize(v_la_101_);
lean_dec(v_la_101_);
v_lb_boxed_106_ = lean_unbox_usize(v_lb_102_);
lean_dec(v_lb_102_);
v_j_boxed_107_ = lean_unbox_usize(v_j_103_);
lean_dec(v_j_103_);
v_res_108_ = l_Lean_Runtime_Big_mulOuter___redArg(v_a_99_, v_b_100_, v_la_boxed_105_, v_lb_boxed_106_, v_j_boxed_107_, v_c_104_);
lean_dec_ref(v_b_100_);
lean_dec_ref(v_a_99_);
return v_res_108_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter(lean_object* v_a_109_, lean_object* v_b_110_, size_t v_la_111_, size_t v_lb_112_, size_t v_j_113_, lean_object* v_hla_114_, lean_object* v_hlb_115_, lean_object* v_c_116_, lean_object* v_hc_117_, lean_object* v___hj_118_){
_start:
{
lean_object* v___x_119_; 
v___x_119_ = l_Lean_Runtime_Big_mulOuter___redArg(v_a_109_, v_b_110_, v_la_111_, v_lb_112_, v_j_113_, v_c_116_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulOuter___boxed(lean_object* v_a_120_, lean_object* v_b_121_, lean_object* v_la_122_, lean_object* v_lb_123_, lean_object* v_j_124_, lean_object* v_hla_125_, lean_object* v_hlb_126_, lean_object* v_c_127_, lean_object* v_hc_128_, lean_object* v___hj_129_){
_start:
{
size_t v_la_boxed_130_; size_t v_lb_boxed_131_; size_t v_j_boxed_132_; lean_object* v_res_133_; 
v_la_boxed_130_ = lean_unbox_usize(v_la_122_);
lean_dec(v_la_122_);
v_lb_boxed_131_ = lean_unbox_usize(v_lb_123_);
lean_dec(v_lb_123_);
v_j_boxed_132_ = lean_unbox_usize(v_j_124_);
lean_dec(v_j_124_);
v_res_133_ = l_Lean_Runtime_Big_mulOuter(v_a_120_, v_b_121_, v_la_boxed_130_, v_lb_boxed_131_, v_j_boxed_132_, v_hla_125_, v_hlb_126_, v_c_127_, v_hc_128_, v___hj_129_);
lean_dec_ref(v_b_121_);
lean_dec_ref(v_a_120_);
return v_res_133_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore___redArg(lean_object* v_a_134_, lean_object* v_b_135_){
_start:
{
size_t v___x_136_; size_t v___x_137_; size_t v___x_138_; size_t v___x_139_; size_t v___x_140_; size_t v___x_141_; size_t v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; uint8_t v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_136_ = lean_sarray_size(v_a_134_);
v___x_137_ = ((size_t)3ULL);
v___x_138_ = lean_usize_shift_right(v___x_136_, v___x_137_);
v___x_139_ = lean_sarray_size(v_b_135_);
v___x_140_ = lean_usize_shift_right(v___x_139_, v___x_137_);
v___x_141_ = ((size_t)0ULL);
v___x_142_ = lean_usize_add(v___x_138_, v___x_140_);
v___x_143_ = lean_usize_to_nat(v___x_142_);
v___x_144_ = lean_unsigned_to_nat(8u);
v___x_145_ = lean_nat_mul(v___x_143_, v___x_144_);
lean_dec(v___x_143_);
v___x_146_ = lean_unsigned_to_nat(1u);
v___x_147_ = lean_nat_add(v___x_145_, v___x_146_);
v___x_148_ = 0;
v___x_149_ = lean_byte_array_replicate(v___x_147_, v___x_148_);
lean_dec(v___x_147_);
v___x_150_ = lean_byte_array_shrink(v___x_149_, v___x_145_);
lean_dec(v___x_145_);
v___x_151_ = l_Lean_Runtime_Big_mulOuter___redArg(v_a_134_, v_b_135_, v___x_138_, v___x_140_, v___x_141_, v___x_150_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore___redArg___boxed(lean_object* v_a_152_, lean_object* v_b_153_){
_start:
{
lean_object* v_res_154_; 
v_res_154_ = l_Lean_Runtime_Big_mulCore___redArg(v_a_152_, v_b_153_);
lean_dec_ref(v_b_153_);
lean_dec_ref(v_a_152_);
return v_res_154_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore(lean_object* v_a_155_, lean_object* v_b_156_, lean_object* v_h_157_){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = l_Lean_Runtime_Big_mulCore___redArg(v_a_155_, v_b_156_);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulCore___boxed(lean_object* v_a_159_, lean_object* v_b_160_, lean_object* v_h_161_){
_start:
{
lean_object* v_res_162_; 
v_res_162_ = l_Lean_Runtime_Big_mulCore(v_a_159_, v_b_160_, v_h_161_);
lean_dec_ref(v_b_160_);
lean_dec_ref(v_a_159_);
return v_res_162_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulBasecase(lean_object* v_a_163_, lean_object* v_b_164_){
_start:
{
lean_object* v___x_165_; lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___y_171_; lean_object* v___x_192_; lean_object* v___x_193_; uint8_t v___x_194_; 
v___x_165_ = l_Lean_Runtime_Big_BigNat_n(v_a_163_);
v___x_166_ = l_Lean_Runtime_Big_BigNat_n(v_b_164_);
v___x_167_ = lean_nat_add(v___x_165_, v___x_166_);
v___x_168_ = lean_unsigned_to_nat(8u);
v___x_169_ = lean_nat_mul(v___x_167_, v___x_168_);
lean_dec(v___x_167_);
v___x_192_ = l_System_Platform_numBits;
v___x_193_ = lean_unsigned_to_nat(64u);
v___x_194_ = lean_nat_dec_eq(v___x_192_, v___x_193_);
if (v___x_194_ == 0)
{
lean_object* v___x_195_; 
v___x_195_ = lean_unsigned_to_nat(268435456u);
v___y_171_ = v___x_195_;
goto v___jp_170_;
}
else
{
lean_object* v___x_196_; 
v___x_196_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_171_ = v___x_196_;
goto v___jp_170_;
}
v___jp_170_:
{
uint8_t v___x_172_; 
v___x_172_ = lean_nat_dec_le(v___x_169_, v___y_171_);
lean_dec(v___y_171_);
lean_dec(v___x_169_);
if (v___x_172_ == 0)
{
lean_object* v___x_173_; lean_object* v___x_174_; 
lean_dec(v___x_166_);
lean_dec(v___x_165_);
v___x_173_ = lean_box(0);
v___x_174_ = lean_bignum_panic_out_of_memory(v___x_173_);
return v___x_174_;
}
else
{
uint8_t v___x_175_; 
v___x_175_ = lean_nat_dec_le(v___x_166_, v___x_165_);
lean_dec(v___x_165_);
lean_dec(v___x_166_);
if (v___x_175_ == 0)
{
lean_object* v___x_176_; size_t v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_176_ = l_Lean_Runtime_Big_mulCore___redArg(v_b_164_, v_a_163_);
v___x_177_ = lean_sarray_size(v___x_176_);
v___x_178_ = ((size_t)3ULL);
v___x_179_ = lean_usize_shift_right(v___x_177_, v___x_178_);
v___x_180_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_176_, v___x_179_);
v___x_181_ = lean_usize_to_nat(v___x_180_);
v___x_182_ = lean_nat_mul(v___x_181_, v___x_168_);
lean_dec(v___x_181_);
v___x_183_ = lean_byte_array_shrink(v___x_176_, v___x_182_);
lean_dec(v___x_182_);
return v___x_183_;
}
else
{
lean_object* v___x_184_; size_t v___x_185_; size_t v___x_186_; size_t v___x_187_; size_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_184_ = l_Lean_Runtime_Big_mulCore___redArg(v_a_163_, v_b_164_);
v___x_185_ = lean_sarray_size(v___x_184_);
v___x_186_ = ((size_t)3ULL);
v___x_187_ = lean_usize_shift_right(v___x_185_, v___x_186_);
v___x_188_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_184_, v___x_187_);
v___x_189_ = lean_usize_to_nat(v___x_188_);
v___x_190_ = lean_nat_mul(v___x_189_, v___x_168_);
lean_dec(v___x_189_);
v___x_191_ = lean_byte_array_shrink(v___x_184_, v___x_190_);
lean_dec(v___x_190_);
return v___x_191_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mulBasecase___boxed(lean_object* v_a_197_, lean_object* v_b_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l_Lean_Runtime_Big_mulBasecase(v_a_197_, v_b_198_);
lean_dec_ref(v_b_198_);
lean_dec_ref(v_a_197_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits___redArg(lean_object* v_a_200_, size_t v_lo_201_, size_t v_hi_202_){
_start:
{
size_t v___x_203_; size_t v___x_204_; lean_object* v___x_205_; size_t v___x_206_; lean_object* v___x_207_; lean_object* v___x_208_; 
v___x_203_ = ((size_t)3ULL);
v___x_204_ = lean_usize_shift_left(v_lo_201_, v___x_203_);
v___x_205_ = lean_usize_to_nat(v___x_204_);
v___x_206_ = lean_usize_shift_left(v_hi_202_, v___x_203_);
v___x_207_ = lean_usize_to_nat(v___x_206_);
v___x_208_ = l_ByteArray_extract(v_a_200_, v___x_205_, v___x_207_);
lean_dec(v___x_207_);
lean_dec(v___x_205_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits___redArg___boxed(lean_object* v_a_209_, lean_object* v_lo_210_, lean_object* v_hi_211_){
_start:
{
size_t v_lo_boxed_212_; size_t v_hi_boxed_213_; lean_object* v_res_214_; 
v_lo_boxed_212_ = lean_unbox_usize(v_lo_210_);
lean_dec(v_lo_210_);
v_hi_boxed_213_ = lean_unbox_usize(v_hi_211_);
lean_dec(v_hi_211_);
v_res_214_ = l_Lean_Runtime_Big_extractDigits___redArg(v_a_209_, v_lo_boxed_212_, v_hi_boxed_213_);
lean_dec_ref(v_a_209_);
return v_res_214_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits(lean_object* v_a_215_, size_t v_lo_216_, size_t v_hi_217_, lean_object* v_h1_218_, lean_object* v_h2_219_){
_start:
{
size_t v___x_220_; size_t v___x_221_; lean_object* v___x_222_; size_t v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; 
v___x_220_ = ((size_t)3ULL);
v___x_221_ = lean_usize_shift_left(v_lo_216_, v___x_220_);
v___x_222_ = lean_usize_to_nat(v___x_221_);
v___x_223_ = lean_usize_shift_left(v_hi_217_, v___x_220_);
v___x_224_ = lean_usize_to_nat(v___x_223_);
v___x_225_ = l_ByteArray_extract(v_a_215_, v___x_222_, v___x_224_);
lean_dec(v___x_224_);
lean_dec(v___x_222_);
return v___x_225_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_extractDigits___boxed(lean_object* v_a_226_, lean_object* v_lo_227_, lean_object* v_hi_228_, lean_object* v_h1_229_, lean_object* v_h2_230_){
_start:
{
size_t v_lo_boxed_231_; size_t v_hi_boxed_232_; lean_object* v_res_233_; 
v_lo_boxed_231_ = lean_unbox_usize(v_lo_227_);
lean_dec(v_lo_227_);
v_hi_boxed_232_ = lean_unbox_usize(v_hi_228_);
lean_dec(v_hi_228_);
v_res_233_ = l_Lean_Runtime_Big_extractDigits(v_a_226_, v_lo_boxed_231_, v_hi_boxed_232_, v_h1_229_, v_h2_230_);
lean_dec_ref(v_a_226_);
return v_res_233_;
}
}
LEAN_EXPORT size_t l_Lean_Runtime_Big_clampHi(lean_object* v_a_234_, size_t v_hi_235_){
_start:
{
size_t v___x_236_; size_t v___x_237_; size_t v___x_238_; uint8_t v___x_239_; 
v___x_236_ = lean_sarray_size(v_a_234_);
v___x_237_ = ((size_t)3ULL);
v___x_238_ = lean_usize_shift_right(v___x_236_, v___x_237_);
v___x_239_ = lean_usize_dec_le(v_hi_235_, v___x_238_);
if (v___x_239_ == 0)
{
return v___x_238_;
}
else
{
return v_hi_235_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_clampHi___boxed(lean_object* v_a_240_, lean_object* v_hi_241_){
_start:
{
size_t v_hi_boxed_242_; size_t v_res_243_; lean_object* v_r_244_; 
v_hi_boxed_242_ = lean_unbox_usize(v_hi_241_);
lean_dec(v_hi_241_);
v_res_243_ = l_Lean_Runtime_Big_clampHi(v_a_240_, v_hi_boxed_242_);
lean_dec_ref(v_a_240_);
v_r_244_ = lean_box_usize(v_res_243_);
return v_r_244_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_slice(lean_object* v_a_245_, size_t v_lo_246_, size_t v_hi_247_){
_start:
{
size_t v___y_249_; size_t v___x_267_; size_t v___x_268_; size_t v___x_269_; uint8_t v___x_270_; 
v___x_267_ = lean_sarray_size(v_a_245_);
v___x_268_ = ((size_t)3ULL);
v___x_269_ = lean_usize_shift_right(v___x_267_, v___x_268_);
v___x_270_ = lean_usize_dec_le(v_hi_247_, v___x_269_);
if (v___x_270_ == 0)
{
v___y_249_ = v___x_269_;
goto v___jp_248_;
}
else
{
v___y_249_ = v_hi_247_;
goto v___jp_248_;
}
v___jp_248_:
{
uint8_t v___x_250_; 
v___x_250_ = lean_usize_dec_le(v___y_249_, v_lo_246_);
if (v___x_250_ == 0)
{
size_t v___x_251_; size_t v___x_252_; lean_object* v___x_253_; size_t v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; size_t v___x_257_; size_t v___x_258_; size_t v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_251_ = ((size_t)3ULL);
v___x_252_ = lean_usize_shift_left(v_lo_246_, v___x_251_);
v___x_253_ = lean_usize_to_nat(v___x_252_);
v___x_254_ = lean_usize_shift_left(v___y_249_, v___x_251_);
v___x_255_ = lean_usize_to_nat(v___x_254_);
v___x_256_ = l_ByteArray_extract(v_a_245_, v___x_253_, v___x_255_);
lean_dec(v___x_255_);
lean_dec(v___x_253_);
v___x_257_ = lean_sarray_size(v___x_256_);
v___x_258_ = lean_usize_shift_right(v___x_257_, v___x_251_);
v___x_259_ = l_Lean_Runtime_Big_BigNat_topNonzero___redArg(v___x_256_, v___x_258_);
v___x_260_ = lean_usize_to_nat(v___x_259_);
v___x_261_ = lean_unsigned_to_nat(8u);
v___x_262_ = lean_nat_mul(v___x_260_, v___x_261_);
lean_dec(v___x_260_);
v___x_263_ = lean_byte_array_shrink(v___x_256_, v___x_262_);
lean_dec(v___x_262_);
return v___x_263_;
}
else
{
lean_object* v___x_264_; uint8_t v___x_265_; lean_object* v___x_266_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = 0;
v___x_266_ = lean_byte_array_replicate(v___x_264_, v___x_265_);
return v___x_266_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_slice___boxed(lean_object* v_a_271_, lean_object* v_lo_272_, lean_object* v_hi_273_){
_start:
{
size_t v_lo_boxed_274_; size_t v_hi_boxed_275_; lean_object* v_res_276_; 
v_lo_boxed_274_ = lean_unbox_usize(v_lo_272_);
lean_dec(v_lo_272_);
v_hi_boxed_275_ = lean_unbox_usize(v_hi_273_);
lean_dec(v_hi_273_);
v_res_276_ = l_Lean_Runtime_Big_slice(v_a_271_, v_lo_boxed_274_, v_hi_boxed_275_);
lean_dec_ref(v_a_271_);
return v_res_276_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftDigits(lean_object* v_a_277_, size_t v_k_278_){
_start:
{
size_t v___x_279_; size_t v___x_280_; size_t v___x_281_; size_t v___x_282_; uint8_t v___x_283_; 
v___x_279_ = lean_sarray_size(v_a_277_);
v___x_280_ = ((size_t)3ULL);
v___x_281_ = lean_usize_shift_right(v___x_279_, v___x_280_);
v___x_282_ = ((size_t)0ULL);
v___x_283_ = lean_usize_dec_eq(v___x_281_, v___x_282_);
if (v___x_283_ == 0)
{
lean_object* v___x_284_; uint8_t v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___y_292_; lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; 
v___x_284_ = lean_unsigned_to_nat(0u);
v___x_285_ = 1;
v___x_286_ = l_Lean_Runtime_Big_BigNat_n(v_a_277_);
v___x_287_ = lean_usize_to_nat(v_k_278_);
v___x_288_ = lean_nat_add(v___x_286_, v___x_287_);
lean_dec(v___x_287_);
lean_dec(v___x_286_);
v___x_289_ = lean_unsigned_to_nat(8u);
v___x_290_ = lean_nat_mul(v___x_288_, v___x_289_);
lean_dec(v___x_288_);
v___x_309_ = l_System_Platform_numBits;
v___x_310_ = lean_unsigned_to_nat(64u);
v___x_311_ = lean_nat_dec_eq(v___x_309_, v___x_310_);
if (v___x_311_ == 0)
{
lean_object* v___x_312_; 
v___x_312_ = lean_unsigned_to_nat(268435456u);
v___y_292_ = v___x_312_;
goto v___jp_291_;
}
else
{
lean_object* v___x_313_; 
v___x_313_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_292_ = v___x_313_;
goto v___jp_291_;
}
v___jp_291_:
{
uint8_t v___x_293_; 
v___x_293_ = lean_nat_dec_le(v___x_290_, v___y_292_);
lean_dec(v___y_292_);
lean_dec(v___x_290_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; 
v___x_294_ = lean_box(0);
v___x_295_ = lean_bignum_panic_out_of_memory(v___x_294_);
return v___x_295_;
}
else
{
size_t v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; uint8_t v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; size_t v___x_304_; lean_object* v___x_305_; size_t v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; 
v___x_296_ = lean_usize_add(v___x_281_, v_k_278_);
v___x_297_ = lean_usize_to_nat(v___x_296_);
v___x_298_ = lean_nat_mul(v___x_297_, v___x_289_);
lean_dec(v___x_297_);
v___x_299_ = lean_unsigned_to_nat(1u);
v___x_300_ = lean_nat_add(v___x_298_, v___x_299_);
v___x_301_ = 0;
v___x_302_ = lean_byte_array_replicate(v___x_300_, v___x_301_);
lean_dec(v___x_300_);
v___x_303_ = lean_byte_array_shrink(v___x_302_, v___x_298_);
lean_dec(v___x_298_);
v___x_304_ = lean_usize_shift_left(v_k_278_, v___x_280_);
v___x_305_ = lean_usize_to_nat(v___x_304_);
v___x_306_ = lean_usize_shift_left(v___x_281_, v___x_280_);
v___x_307_ = lean_usize_to_nat(v___x_306_);
v___x_308_ = lean_byte_array_copy_slice(v_a_277_, v___x_284_, v___x_303_, v___x_305_, v___x_307_, v___x_285_);
lean_dec(v___x_307_);
lean_dec(v___x_305_);
return v___x_308_;
}
}
}
else
{
lean_inc_ref(v_a_277_);
return v_a_277_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_shiftDigits___boxed(lean_object* v_a_314_, lean_object* v_k_315_){
_start:
{
size_t v_k_boxed_316_; lean_object* v_res_317_; 
v_k_boxed_316_ = lean_unbox_usize(v_k_315_);
lean_dec(v_k_315_);
v_res_317_ = l_Lean_Runtime_Big_shiftDigits(v_a_314_, v_k_boxed_316_);
lean_dec_ref(v_a_314_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mul(lean_object* v_a_318_, lean_object* v_b_319_){
_start:
{
size_t v___x_320_; size_t v___x_321_; size_t v___x_322_; size_t v___x_323_; size_t v___x_324_; uint8_t v___x_325_; 
v___x_320_ = lean_sarray_size(v_a_318_);
v___x_321_ = ((size_t)3ULL);
v___x_322_ = lean_usize_shift_right(v___x_320_, v___x_321_);
v___x_323_ = lean_sarray_size(v_b_319_);
v___x_324_ = lean_usize_shift_right(v___x_323_, v___x_321_);
v___x_325_ = lean_usize_dec_lt(v___x_322_, v___x_324_);
if (v___x_325_ == 0)
{
size_t v___x_326_; uint8_t v___x_327_; 
v___x_326_ = ((size_t)64ULL);
v___x_327_ = lean_usize_dec_lt(v___x_324_, v___x_326_);
if (v___x_327_ == 0)
{
size_t v___x_328_; size_t v_m_329_; size_t v___x_330_; lean_object* v_a0_331_; lean_object* v___y_333_; lean_object* v_a1_336_; uint8_t v___x_337_; 
v___x_328_ = ((size_t)1ULL);
v_m_329_ = lean_usize_shift_right(v___x_322_, v___x_328_);
v___x_330_ = ((size_t)0ULL);
v_a0_331_ = l_Lean_Runtime_Big_slice(v_a_318_, v___x_330_, v_m_329_);
v_a1_336_ = l_Lean_Runtime_Big_slice(v_a_318_, v_m_329_, v___x_322_);
v___x_337_ = lean_usize_dec_le(v___x_324_, v_m_329_);
if (v___x_337_ == 0)
{
lean_object* v_b0_338_; lean_object* v_b1_339_; lean_object* v___x_340_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___x_346_; lean_object* v___x_347_; lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; uint8_t v___y_353_; lean_object* v___y_354_; lean_object* v___y_355_; size_t v___y_356_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v___y_359_; lean_object* v___y_377_; size_t v___x_393_; size_t v___x_394_; uint8_t v___x_395_; 
v_b0_338_ = l_Lean_Runtime_Big_slice(v_b_319_, v___x_330_, v_m_329_);
v_b1_339_ = l_Lean_Runtime_Big_slice(v_b_319_, v_m_329_, v___x_324_);
v___x_340_ = l_Lean_Runtime_Big_mul(v_a0_331_, v_b0_338_);
v___x_346_ = l_Lean_Runtime_Big_mul(v_a1_336_, v_b1_339_);
v___x_347_ = l_Lean_Runtime_Big_add(v_a0_331_, v_a1_336_);
lean_dec_ref(v_a1_336_);
lean_dec_ref(v_a0_331_);
v___x_348_ = l_Lean_Runtime_Big_add(v_b0_338_, v_b1_339_);
lean_dec_ref(v_b1_339_);
lean_dec_ref(v_b0_338_);
v___x_349_ = l_Lean_Runtime_Big_mul(v___x_347_, v___x_348_);
lean_dec_ref(v___x_348_);
lean_dec_ref(v___x_347_);
v___x_350_ = l_Lean_Runtime_Big_sub(v___x_349_, v___x_340_);
lean_dec_ref(v___x_349_);
v___x_351_ = l_Lean_Runtime_Big_sub(v___x_350_, v___x_346_);
lean_dec_ref(v___x_350_);
v___x_393_ = lean_sarray_size(v___x_346_);
v___x_394_ = lean_usize_shift_right(v___x_393_, v___x_321_);
v___x_395_ = lean_usize_dec_eq(v___x_394_, v___x_330_);
if (v___x_395_ == 0)
{
size_t v___x_396_; lean_object* v___x_397_; uint8_t v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___y_405_; lean_object* v___x_422_; lean_object* v___x_423_; uint8_t v___x_424_; 
v___x_396_ = lean_usize_shift_left(v_m_329_, v___x_328_);
v___x_397_ = lean_unsigned_to_nat(0u);
v___x_398_ = 1;
v___x_399_ = l_Lean_Runtime_Big_BigNat_n(v___x_346_);
v___x_400_ = lean_usize_to_nat(v___x_396_);
v___x_401_ = lean_nat_add(v___x_399_, v___x_400_);
lean_dec(v___x_400_);
lean_dec(v___x_399_);
v___x_402_ = lean_unsigned_to_nat(8u);
v___x_403_ = lean_nat_mul(v___x_401_, v___x_402_);
lean_dec(v___x_401_);
v___x_422_ = l_System_Platform_numBits;
v___x_423_ = lean_unsigned_to_nat(64u);
v___x_424_ = lean_nat_dec_eq(v___x_422_, v___x_423_);
if (v___x_424_ == 0)
{
lean_object* v___x_425_; 
v___x_425_ = lean_unsigned_to_nat(268435456u);
v___y_405_ = v___x_425_;
goto v___jp_404_;
}
else
{
lean_object* v___x_426_; 
v___x_426_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_405_ = v___x_426_;
goto v___jp_404_;
}
v___jp_404_:
{
uint8_t v___x_406_; 
v___x_406_ = lean_nat_dec_le(v___x_403_, v___y_405_);
lean_dec(v___y_405_);
lean_dec(v___x_403_);
if (v___x_406_ == 0)
{
lean_object* v___x_407_; lean_object* v___x_408_; 
lean_dec_ref(v___x_346_);
v___x_407_ = lean_box(0);
v___x_408_ = lean_bignum_panic_out_of_memory(v___x_407_);
v___y_377_ = v___x_408_;
goto v___jp_376_;
}
else
{
size_t v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; uint8_t v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; size_t v___x_417_; lean_object* v___x_418_; size_t v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; 
v___x_409_ = lean_usize_add(v___x_394_, v___x_396_);
v___x_410_ = lean_usize_to_nat(v___x_409_);
v___x_411_ = lean_nat_mul(v___x_410_, v___x_402_);
lean_dec(v___x_410_);
v___x_412_ = lean_unsigned_to_nat(1u);
v___x_413_ = lean_nat_add(v___x_411_, v___x_412_);
v___x_414_ = 0;
v___x_415_ = lean_byte_array_replicate(v___x_413_, v___x_414_);
lean_dec(v___x_413_);
v___x_416_ = lean_byte_array_shrink(v___x_415_, v___x_411_);
lean_dec(v___x_411_);
v___x_417_ = lean_usize_shift_left(v___x_396_, v___x_321_);
v___x_418_ = lean_usize_to_nat(v___x_417_);
v___x_419_ = lean_usize_shift_left(v___x_394_, v___x_321_);
v___x_420_ = lean_usize_to_nat(v___x_419_);
v___x_421_ = lean_byte_array_copy_slice(v___x_346_, v___x_397_, v___x_416_, v___x_418_, v___x_420_, v___x_398_);
lean_dec(v___x_420_);
lean_dec(v___x_418_);
lean_dec_ref(v___x_346_);
v___y_377_ = v___x_421_;
goto v___jp_376_;
}
}
}
else
{
v___y_377_ = v___x_346_;
goto v___jp_376_;
}
v___jp_341_:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = l_Lean_Runtime_Big_add(v___y_342_, v___y_343_);
lean_dec_ref(v___y_343_);
lean_dec_ref(v___y_342_);
v___x_345_ = l_Lean_Runtime_Big_add(v___x_344_, v___x_340_);
lean_dec_ref(v___x_340_);
lean_dec_ref(v___x_344_);
return v___x_345_;
}
v___jp_352_:
{
uint8_t v___x_360_; 
v___x_360_ = lean_nat_dec_le(v___y_355_, v___y_359_);
lean_dec(v___y_359_);
lean_dec(v___y_355_);
if (v___x_360_ == 0)
{
lean_object* v___x_361_; lean_object* v___x_362_; 
lean_dec_ref(v___x_351_);
v___x_361_ = lean_box(0);
v___x_362_ = lean_bignum_panic_out_of_memory(v___x_361_);
v___y_342_ = v___y_357_;
v___y_343_ = v___x_362_;
goto v___jp_341_;
}
else
{
size_t v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; uint8_t v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; size_t v___x_371_; lean_object* v___x_372_; size_t v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_363_ = lean_usize_add(v___y_356_, v_m_329_);
v___x_364_ = lean_usize_to_nat(v___x_363_);
v___x_365_ = lean_nat_mul(v___x_364_, v___y_358_);
lean_dec(v___x_364_);
v___x_366_ = lean_unsigned_to_nat(1u);
v___x_367_ = lean_nat_add(v___x_365_, v___x_366_);
v___x_368_ = 0;
v___x_369_ = lean_byte_array_replicate(v___x_367_, v___x_368_);
lean_dec(v___x_367_);
v___x_370_ = lean_byte_array_shrink(v___x_369_, v___x_365_);
lean_dec(v___x_365_);
v___x_371_ = lean_usize_shift_left(v_m_329_, v___x_321_);
v___x_372_ = lean_usize_to_nat(v___x_371_);
v___x_373_ = lean_usize_shift_left(v___y_356_, v___x_321_);
v___x_374_ = lean_usize_to_nat(v___x_373_);
v___x_375_ = lean_byte_array_copy_slice(v___x_351_, v___y_354_, v___x_370_, v___x_372_, v___x_374_, v___y_353_);
lean_dec(v___x_374_);
lean_dec(v___x_372_);
lean_dec_ref(v___x_351_);
v___y_342_ = v___y_357_;
v___y_343_ = v___x_375_;
goto v___jp_341_;
}
}
v___jp_376_:
{
size_t v___x_378_; size_t v___x_379_; uint8_t v___x_380_; 
v___x_378_ = lean_sarray_size(v___x_351_);
v___x_379_ = lean_usize_shift_right(v___x_378_, v___x_321_);
v___x_380_ = lean_usize_dec_eq(v___x_379_, v___x_330_);
if (v___x_380_ == 0)
{
lean_object* v___x_381_; uint8_t v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; uint8_t v___x_390_; 
v___x_381_ = lean_unsigned_to_nat(0u);
v___x_382_ = 1;
v___x_383_ = l_Lean_Runtime_Big_BigNat_n(v___x_351_);
v___x_384_ = lean_usize_to_nat(v_m_329_);
v___x_385_ = lean_nat_add(v___x_383_, v___x_384_);
lean_dec(v___x_384_);
lean_dec(v___x_383_);
v___x_386_ = lean_unsigned_to_nat(8u);
v___x_387_ = lean_nat_mul(v___x_385_, v___x_386_);
lean_dec(v___x_385_);
v___x_388_ = l_System_Platform_numBits;
v___x_389_ = lean_unsigned_to_nat(64u);
v___x_390_ = lean_nat_dec_eq(v___x_388_, v___x_389_);
if (v___x_390_ == 0)
{
lean_object* v___x_391_; 
v___x_391_ = lean_unsigned_to_nat(268435456u);
v___y_353_ = v___x_382_;
v___y_354_ = v___x_381_;
v___y_355_ = v___x_387_;
v___y_356_ = v___x_379_;
v___y_357_ = v___y_377_;
v___y_358_ = v___x_386_;
v___y_359_ = v___x_391_;
goto v___jp_352_;
}
else
{
lean_object* v___x_392_; 
v___x_392_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_353_ = v___x_382_;
v___y_354_ = v___x_381_;
v___y_355_ = v___x_387_;
v___y_356_ = v___x_379_;
v___y_357_ = v___y_377_;
v___y_358_ = v___x_386_;
v___y_359_ = v___x_392_;
goto v___jp_352_;
}
}
else
{
v___y_342_ = v___y_377_;
v___y_343_ = v___x_351_;
goto v___jp_341_;
}
}
}
else
{
lean_object* v___x_427_; size_t v___x_428_; size_t v___x_429_; uint8_t v___x_430_; 
v___x_427_ = l_Lean_Runtime_Big_mul(v_a1_336_, v_b_319_);
lean_dec_ref(v_a1_336_);
v___x_428_ = lean_sarray_size(v___x_427_);
v___x_429_ = lean_usize_shift_right(v___x_428_, v___x_321_);
v___x_430_ = lean_usize_dec_eq(v___x_429_, v___x_330_);
if (v___x_430_ == 0)
{
lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___y_438_; lean_object* v___x_455_; lean_object* v___x_456_; uint8_t v___x_457_; 
v___x_431_ = lean_unsigned_to_nat(0u);
v___x_432_ = l_Lean_Runtime_Big_BigNat_n(v___x_427_);
v___x_433_ = lean_usize_to_nat(v_m_329_);
v___x_434_ = lean_nat_add(v___x_432_, v___x_433_);
lean_dec(v___x_433_);
lean_dec(v___x_432_);
v___x_435_ = lean_unsigned_to_nat(8u);
v___x_436_ = lean_nat_mul(v___x_434_, v___x_435_);
lean_dec(v___x_434_);
v___x_455_ = l_System_Platform_numBits;
v___x_456_ = lean_unsigned_to_nat(64u);
v___x_457_ = lean_nat_dec_eq(v___x_455_, v___x_456_);
if (v___x_457_ == 0)
{
lean_object* v___x_458_; 
v___x_458_ = lean_unsigned_to_nat(268435456u);
v___y_438_ = v___x_458_;
goto v___jp_437_;
}
else
{
lean_object* v___x_459_; 
v___x_459_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_438_ = v___x_459_;
goto v___jp_437_;
}
v___jp_437_:
{
uint8_t v___x_439_; 
v___x_439_ = lean_nat_dec_le(v___x_436_, v___y_438_);
lean_dec(v___y_438_);
lean_dec(v___x_436_);
if (v___x_439_ == 0)
{
lean_object* v___x_440_; lean_object* v___x_441_; 
lean_dec_ref(v___x_427_);
v___x_440_ = lean_box(0);
v___x_441_ = lean_bignum_panic_out_of_memory(v___x_440_);
v___y_333_ = v___x_441_;
goto v___jp_332_;
}
else
{
size_t v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; uint8_t v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; size_t v___x_450_; lean_object* v___x_451_; size_t v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_442_ = lean_usize_add(v___x_429_, v_m_329_);
v___x_443_ = lean_usize_to_nat(v___x_442_);
v___x_444_ = lean_nat_mul(v___x_443_, v___x_435_);
lean_dec(v___x_443_);
v___x_445_ = lean_unsigned_to_nat(1u);
v___x_446_ = lean_nat_add(v___x_444_, v___x_445_);
v___x_447_ = 0;
v___x_448_ = lean_byte_array_replicate(v___x_446_, v___x_447_);
lean_dec(v___x_446_);
v___x_449_ = lean_byte_array_shrink(v___x_448_, v___x_444_);
lean_dec(v___x_444_);
v___x_450_ = lean_usize_shift_left(v_m_329_, v___x_321_);
v___x_451_ = lean_usize_to_nat(v___x_450_);
v___x_452_ = lean_usize_shift_left(v___x_429_, v___x_321_);
v___x_453_ = lean_usize_to_nat(v___x_452_);
v___x_454_ = lean_byte_array_copy_slice(v___x_427_, v___x_431_, v___x_449_, v___x_451_, v___x_453_, v___x_337_);
lean_dec(v___x_453_);
lean_dec(v___x_451_);
lean_dec_ref(v___x_427_);
v___y_333_ = v___x_454_;
goto v___jp_332_;
}
}
}
else
{
v___y_333_ = v___x_427_;
goto v___jp_332_;
}
}
v___jp_332_:
{
lean_object* v___x_334_; lean_object* v___x_335_; 
v___x_334_ = l_Lean_Runtime_Big_mul(v_a0_331_, v_b_319_);
lean_dec_ref(v_a0_331_);
v___x_335_ = l_Lean_Runtime_Big_add(v___y_333_, v___x_334_);
lean_dec_ref(v___x_334_);
lean_dec_ref(v___y_333_);
return v___x_335_;
}
}
else
{
lean_object* v___x_460_; 
v___x_460_ = l_Lean_Runtime_Big_mulBasecase(v_a_318_, v_b_319_);
return v___x_460_;
}
}
else
{
{
lean_object* _tmp_0 = v_b_319_;
lean_object* _tmp_1 = v_a_318_;
v_a_318_ = _tmp_0;
v_b_319_ = _tmp_1;
}
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_mul___boxed(lean_object* v_a_462_, lean_object* v_b_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l_Lean_Runtime_Big_mul(v_a_462_, v_b_463_);
lean_dec_ref(v_b_463_);
lean_dec_ref(v_a_462_);
return v_res_464_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter___redArg(lean_object* v_x_465_, lean_object* v_h__1_466_){
_start:
{
lean_object* v___x_467_; 
v___x_467_ = lean_apply_2(v_h__1_466_, v_x_465_, lean_box(0));
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter(lean_object* v_b0_468_, lean_object* v_b1_469_, lean_object* v_motive_470_, lean_object* v_x_471_, lean_object* v_h__1_472_){
_start:
{
lean_object* v___x_473_; 
v___x_473_ = lean_apply_2(v_h__1_472_, v_x_471_, lean_box(0));
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter___boxed(lean_object* v_b0_474_, lean_object* v_b1_475_, lean_object* v_motive_476_, lean_object* v_x_477_, lean_object* v_h__1_478_){
_start:
{
lean_object* v_res_479_; 
v_res_479_ = l___private_Init_Data_Nat_Big_Mul_0__Lean_Runtime_Big_mul_match__1_splitter(v_b0_474_, v_b1_475_, v_motive_476_, v_x_477_, v_h__1_478_);
lean_dec_ref(v_b1_475_);
lean_dec_ref(v_b0_474_);
return v_res_479_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_powLoop(lean_object* v_base_480_, size_t v_e_481_, lean_object* v_acc_482_){
_start:
{
size_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = ((size_t)0ULL);
v___x_484_ = lean_usize_dec_eq(v_e_481_, v___x_483_);
if (v___x_484_ == 0)
{
size_t v___x_485_; lean_object* v___y_487_; size_t v___x_492_; uint8_t v___x_493_; 
v___x_485_ = ((size_t)1ULL);
v___x_492_ = lean_usize_land(v_e_481_, v___x_485_);
v___x_493_ = lean_usize_dec_eq(v___x_492_, v___x_485_);
if (v___x_493_ == 0)
{
v___y_487_ = v_acc_482_;
goto v___jp_486_;
}
else
{
lean_object* v___x_494_; 
v___x_494_ = l_Lean_Runtime_Big_mul(v_acc_482_, v_base_480_);
lean_dec_ref(v_acc_482_);
v___y_487_ = v___x_494_;
goto v___jp_486_;
}
v___jp_486_:
{
uint8_t v___x_488_; 
v___x_488_ = lean_usize_dec_eq(v_e_481_, v___x_485_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; size_t v___x_490_; 
v___x_489_ = l_Lean_Runtime_Big_mul(v_base_480_, v_base_480_);
lean_dec_ref(v_base_480_);
v___x_490_ = lean_usize_shift_right(v_e_481_, v___x_485_);
v_base_480_ = v___x_489_;
v_e_481_ = v___x_490_;
v_acc_482_ = v___y_487_;
goto _start;
}
else
{
lean_dec_ref(v_base_480_);
return v___y_487_;
}
}
}
else
{
lean_dec_ref(v_base_480_);
return v_acc_482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_powLoop___boxed(lean_object* v_base_495_, lean_object* v_e_496_, lean_object* v_acc_497_){
_start:
{
size_t v_e_boxed_498_; lean_object* v_res_499_; 
v_e_boxed_498_ = lean_unbox_usize(v_e_496_);
lean_dec(v_e_496_);
v_res_499_ = l_Lean_Runtime_Big_powLoop(v_base_495_, v_e_boxed_498_, v_acc_497_);
return v_res_499_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow(lean_object* v_a_500_, size_t v_e_501_){
_start:
{
uint64_t v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v___x_502_ = 1ULL;
v___x_503_ = l_Lean_Runtime_Big_ofUInt64(v___x_502_);
v___x_504_ = l_Lean_Runtime_Big_powLoop(v_a_500_, v_e_501_, v___x_503_);
return v___x_504_;
}
}
LEAN_EXPORT lean_object* l_Lean_Runtime_Big_pow___boxed(lean_object* v_a_505_, lean_object* v_e_506_){
_start:
{
size_t v_e_boxed_507_; lean_object* v_res_508_; 
v_e_boxed_507_ = lean_unbox_usize(v_e_506_);
lean_dec(v_e_506_);
v_res_508_ = l_Lean_Runtime_Big_pow(v_a_505_, v_e_boxed_507_);
return v_res_508_;
}
}
lean_object* runtime_initialize_Init_Data_Nat_Big_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Init_Data_Nat_Big_Mul(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Nat_Big_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Init_Data_Nat_Big_Mul(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Nat_Big_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_ByteArray_Extra(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Init_Data_Nat_Big_Mul(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Nat_Big_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ByteArray_Extra(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Big_Mul(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Init_Data_Nat_Big_Mul(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Init_Data_Nat_Big_Mul(builtin);
}
#ifdef __cplusplus
}
#endif
