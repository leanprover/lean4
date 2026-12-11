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
uint32_t lean_byte_array_uget_uint32_le(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint64_t lean_uint32_to_uint64(uint32_t);
uint32_t lean_uint64_to_uint32(uint64_t);
lean_object* lean_byte_array_uset_uint32_le(lean_object*, size_t, uint32_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
lean_object* l_Nat_Big_ofUInt64(uint64_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
size_t lean_sarray_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* l_ByteArray_extract(lean_object*, lean_object*, lean_object*);
size_t l_Nat_Big_BigNat_topNonzero___redArg(lean_object*, size_t);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_byte_array_shrink(lean_object*, lean_object*);
lean_object* lean_byte_array_replicate(lean_object*, uint8_t);
lean_object* l_Nat_Big_add(lean_object*, lean_object*);
lean_object* l_Nat_Big_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_bignum_panic_out_of_memory(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_byte_array_copy_slice(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Nat_Big_BigNat_n(lean_object*);
extern lean_object* l_System_Platform_numBits;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_mulInner___redArg(lean_object*, size_t, size_t, uint64_t, size_t, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulInner___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulInner(lean_object*, size_t, size_t, lean_object*, uint64_t, size_t, uint64_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulInner___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter___redArg(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter(lean_object*, lean_object*, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulCore___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulCore___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulCore(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulCore___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulBasecase(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulBasecase___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits___redArg(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT size_t l_Nat_Big_clampHi(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_clampHi___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_slice(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_slice___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDigits(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_shiftDigits___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mul___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_powLoop(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_powLoop___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_pow(lean_object*, size_t);
LEAN_EXPORT lean_object* l_Nat_Big_pow___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Nat_Big_mulInner___redArg(lean_object* v_a_1_, size_t v_la_2_, size_t v_j_3_, uint64_t v_v_4_, size_t v_i_5_, uint64_t v_k_6_, lean_object* v_c_7_){
_start:
{
uint8_t v___x_8_; 
v___x_8_ = lean_usize_dec_lt(v_i_5_, v_la_2_);
if (v___x_8_ == 0)
{
size_t v___x_9_; uint32_t v___x_10_; size_t v___x_11_; size_t v___x_12_; lean_object* v___x_13_; 
v___x_9_ = lean_usize_add(v_j_3_, v_la_2_);
v___x_10_ = lean_uint64_to_uint32(v_k_6_);
v___x_11_ = ((size_t)2ULL);
v___x_12_ = lean_usize_shift_left(v___x_9_, v___x_11_);
v___x_13_ = lean_byte_array_uset_uint32_le(v_c_7_, v___x_12_, v___x_10_);
return v___x_13_;
}
else
{
size_t v___x_14_; size_t v___x_15_; uint32_t v___x_16_; uint64_t v___x_17_; uint64_t v___x_18_; size_t v___x_19_; size_t v___x_20_; uint32_t v___x_21_; uint64_t v___x_22_; uint64_t v___x_23_; uint64_t v_t_24_; size_t v___x_25_; size_t v___x_26_; uint64_t v___x_27_; uint64_t v___x_28_; uint32_t v___x_29_; lean_object* v___x_30_; 
v___x_14_ = ((size_t)2ULL);
v___x_15_ = lean_usize_shift_left(v_i_5_, v___x_14_);
v___x_16_ = lean_byte_array_uget_uint32_le(v_a_1_, v___x_15_);
v___x_17_ = lean_uint32_to_uint64(v___x_16_);
v___x_18_ = lean_uint64_mul(v___x_17_, v_v_4_);
v___x_19_ = lean_usize_add(v_i_5_, v_j_3_);
v___x_20_ = lean_usize_shift_left(v___x_19_, v___x_14_);
v___x_21_ = lean_byte_array_uget_uint32_le(v_c_7_, v___x_20_);
v___x_22_ = lean_uint32_to_uint64(v___x_21_);
v___x_23_ = lean_uint64_add(v___x_18_, v___x_22_);
v_t_24_ = lean_uint64_add(v___x_23_, v_k_6_);
v___x_25_ = ((size_t)1ULL);
v___x_26_ = lean_usize_add(v_i_5_, v___x_25_);
v___x_27_ = 32ULL;
v___x_28_ = lean_uint64_shift_right(v_t_24_, v___x_27_);
v___x_29_ = lean_uint64_to_uint32(v_t_24_);
v___x_30_ = lean_byte_array_uset_uint32_le(v_c_7_, v___x_20_, v___x_29_);
v_i_5_ = v___x_26_;
v_k_6_ = v___x_28_;
v_c_7_ = v___x_30_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulInner___redArg___boxed(lean_object* v_a_32_, lean_object* v_la_33_, lean_object* v_j_34_, lean_object* v_v_35_, lean_object* v_i_36_, lean_object* v_k_37_, lean_object* v_c_38_){
_start:
{
size_t v_la_boxed_39_; size_t v_j_boxed_40_; uint64_t v_v_boxed_41_; size_t v_i_boxed_42_; uint64_t v_k_boxed_43_; lean_object* v_res_44_; 
v_la_boxed_39_ = lean_unbox_usize(v_la_33_);
lean_dec(v_la_33_);
v_j_boxed_40_ = lean_unbox_usize(v_j_34_);
lean_dec(v_j_34_);
v_v_boxed_41_ = lean_unbox_uint64(v_v_35_);
lean_dec_ref(v_v_35_);
v_i_boxed_42_ = lean_unbox_usize(v_i_36_);
lean_dec(v_i_36_);
v_k_boxed_43_ = lean_unbox_uint64(v_k_37_);
lean_dec_ref(v_k_37_);
v_res_44_ = l_Nat_Big_mulInner___redArg(v_a_32_, v_la_boxed_39_, v_j_boxed_40_, v_v_boxed_41_, v_i_boxed_42_, v_k_boxed_43_, v_c_38_);
lean_dec_ref(v_a_32_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulInner(lean_object* v_a_45_, size_t v_la_46_, size_t v_j_47_, lean_object* v_hla_48_, uint64_t v_v_49_, size_t v_i_50_, uint64_t v_k_51_, lean_object* v_c_52_, lean_object* v_hc_53_, lean_object* v___hi_54_){
_start:
{
lean_object* v___x_55_; 
v___x_55_ = l_Nat_Big_mulInner___redArg(v_a_45_, v_la_46_, v_j_47_, v_v_49_, v_i_50_, v_k_51_, v_c_52_);
return v___x_55_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulInner___boxed(lean_object* v_a_56_, lean_object* v_la_57_, lean_object* v_j_58_, lean_object* v_hla_59_, lean_object* v_v_60_, lean_object* v_i_61_, lean_object* v_k_62_, lean_object* v_c_63_, lean_object* v_hc_64_, lean_object* v___hi_65_){
_start:
{
size_t v_la_boxed_66_; size_t v_j_boxed_67_; uint64_t v_v_boxed_68_; size_t v_i_boxed_69_; uint64_t v_k_boxed_70_; lean_object* v_res_71_; 
v_la_boxed_66_ = lean_unbox_usize(v_la_57_);
lean_dec(v_la_57_);
v_j_boxed_67_ = lean_unbox_usize(v_j_58_);
lean_dec(v_j_58_);
v_v_boxed_68_ = lean_unbox_uint64(v_v_60_);
lean_dec_ref(v_v_60_);
v_i_boxed_69_ = lean_unbox_usize(v_i_61_);
lean_dec(v_i_61_);
v_k_boxed_70_ = lean_unbox_uint64(v_k_62_);
lean_dec_ref(v_k_62_);
v_res_71_ = l_Nat_Big_mulInner(v_a_56_, v_la_boxed_66_, v_j_boxed_67_, v_hla_59_, v_v_boxed_68_, v_i_boxed_69_, v_k_boxed_70_, v_c_63_, v_hc_64_, v___hi_65_);
lean_dec_ref(v_a_56_);
return v_res_71_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter___redArg(lean_object* v_a_72_, lean_object* v_b_73_, size_t v_la_74_, size_t v_lb_75_, size_t v_j_76_, lean_object* v_c_77_){
_start:
{
uint8_t v___x_78_; 
v___x_78_ = lean_usize_dec_lt(v_j_76_, v_lb_75_);
if (v___x_78_ == 0)
{
return v_c_77_;
}
else
{
size_t v___x_79_; size_t v___x_80_; uint32_t v_v_81_; size_t v___x_82_; size_t v___x_83_; uint32_t v___x_84_; uint8_t v___x_85_; 
v___x_79_ = ((size_t)2ULL);
v___x_80_ = lean_usize_shift_left(v_j_76_, v___x_79_);
v_v_81_ = lean_byte_array_uget_uint32_le(v_b_73_, v___x_80_);
v___x_82_ = ((size_t)1ULL);
v___x_83_ = lean_usize_add(v_j_76_, v___x_82_);
v___x_84_ = 0;
v___x_85_ = lean_uint32_dec_eq(v_v_81_, v___x_84_);
if (v___x_85_ == 0)
{
uint64_t v___x_86_; size_t v___x_87_; uint64_t v___x_88_; lean_object* v___x_89_; 
v___x_86_ = lean_uint32_to_uint64(v_v_81_);
v___x_87_ = ((size_t)0ULL);
v___x_88_ = 0ULL;
v___x_89_ = l_Nat_Big_mulInner___redArg(v_a_72_, v_la_74_, v_j_76_, v___x_86_, v___x_87_, v___x_88_, v_c_77_);
v_j_76_ = v___x_83_;
v_c_77_ = v___x_89_;
goto _start;
}
else
{
v_j_76_ = v___x_83_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter___redArg___boxed(lean_object* v_a_92_, lean_object* v_b_93_, lean_object* v_la_94_, lean_object* v_lb_95_, lean_object* v_j_96_, lean_object* v_c_97_){
_start:
{
size_t v_la_boxed_98_; size_t v_lb_boxed_99_; size_t v_j_boxed_100_; lean_object* v_res_101_; 
v_la_boxed_98_ = lean_unbox_usize(v_la_94_);
lean_dec(v_la_94_);
v_lb_boxed_99_ = lean_unbox_usize(v_lb_95_);
lean_dec(v_lb_95_);
v_j_boxed_100_ = lean_unbox_usize(v_j_96_);
lean_dec(v_j_96_);
v_res_101_ = l_Nat_Big_mulOuter___redArg(v_a_92_, v_b_93_, v_la_boxed_98_, v_lb_boxed_99_, v_j_boxed_100_, v_c_97_);
lean_dec_ref(v_b_93_);
lean_dec_ref(v_a_92_);
return v_res_101_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter(lean_object* v_a_102_, lean_object* v_b_103_, size_t v_la_104_, size_t v_lb_105_, size_t v_j_106_, lean_object* v_hla_107_, lean_object* v_hlb_108_, lean_object* v_c_109_, lean_object* v_hc_110_, lean_object* v___hj_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l_Nat_Big_mulOuter___redArg(v_a_102_, v_b_103_, v_la_104_, v_lb_105_, v_j_106_, v_c_109_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulOuter___boxed(lean_object* v_a_113_, lean_object* v_b_114_, lean_object* v_la_115_, lean_object* v_lb_116_, lean_object* v_j_117_, lean_object* v_hla_118_, lean_object* v_hlb_119_, lean_object* v_c_120_, lean_object* v_hc_121_, lean_object* v___hj_122_){
_start:
{
size_t v_la_boxed_123_; size_t v_lb_boxed_124_; size_t v_j_boxed_125_; lean_object* v_res_126_; 
v_la_boxed_123_ = lean_unbox_usize(v_la_115_);
lean_dec(v_la_115_);
v_lb_boxed_124_ = lean_unbox_usize(v_lb_116_);
lean_dec(v_lb_116_);
v_j_boxed_125_ = lean_unbox_usize(v_j_117_);
lean_dec(v_j_117_);
v_res_126_ = l_Nat_Big_mulOuter(v_a_113_, v_b_114_, v_la_boxed_123_, v_lb_boxed_124_, v_j_boxed_125_, v_hla_118_, v_hlb_119_, v_c_120_, v_hc_121_, v___hj_122_);
lean_dec_ref(v_b_114_);
lean_dec_ref(v_a_113_);
return v_res_126_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulCore___redArg(lean_object* v_a_127_, lean_object* v_b_128_){
_start:
{
size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; size_t v___x_133_; size_t v___x_134_; size_t v___x_135_; lean_object* v___x_136_; lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; uint8_t v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_129_ = lean_sarray_size(v_a_127_);
v___x_130_ = ((size_t)2ULL);
v___x_131_ = lean_usize_shift_right(v___x_129_, v___x_130_);
v___x_132_ = lean_sarray_size(v_b_128_);
v___x_133_ = lean_usize_shift_right(v___x_132_, v___x_130_);
v___x_134_ = ((size_t)0ULL);
v___x_135_ = lean_usize_add(v___x_131_, v___x_133_);
v___x_136_ = lean_usize_to_nat(v___x_135_);
v___x_137_ = lean_unsigned_to_nat(4u);
v___x_138_ = lean_nat_mul(v___x_136_, v___x_137_);
lean_dec(v___x_136_);
v___x_139_ = lean_unsigned_to_nat(1u);
v___x_140_ = lean_nat_add(v___x_138_, v___x_139_);
v___x_141_ = 0;
v___x_142_ = lean_byte_array_replicate(v___x_140_, v___x_141_);
lean_dec(v___x_140_);
v___x_143_ = lean_byte_array_shrink(v___x_142_, v___x_138_);
lean_dec(v___x_138_);
v___x_144_ = l_Nat_Big_mulOuter___redArg(v_a_127_, v_b_128_, v___x_131_, v___x_133_, v___x_134_, v___x_143_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulCore___redArg___boxed(lean_object* v_a_145_, lean_object* v_b_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Nat_Big_mulCore___redArg(v_a_145_, v_b_146_);
lean_dec_ref(v_b_146_);
lean_dec_ref(v_a_145_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulCore(lean_object* v_a_148_, lean_object* v_b_149_, lean_object* v_h_150_){
_start:
{
lean_object* v___x_151_; 
v___x_151_ = l_Nat_Big_mulCore___redArg(v_a_148_, v_b_149_);
return v___x_151_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulCore___boxed(lean_object* v_a_152_, lean_object* v_b_153_, lean_object* v_h_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l_Nat_Big_mulCore(v_a_152_, v_b_153_, v_h_154_);
lean_dec_ref(v_b_153_);
lean_dec_ref(v_a_152_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulBasecase(lean_object* v_a_156_, lean_object* v_b_157_){
_start:
{
lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___y_164_; lean_object* v___x_185_; lean_object* v___x_186_; uint8_t v___x_187_; 
v___x_158_ = l_Nat_Big_BigNat_n(v_a_156_);
v___x_159_ = l_Nat_Big_BigNat_n(v_b_157_);
v___x_160_ = lean_nat_add(v___x_158_, v___x_159_);
v___x_161_ = lean_unsigned_to_nat(4u);
v___x_162_ = lean_nat_mul(v___x_160_, v___x_161_);
lean_dec(v___x_160_);
v___x_185_ = l_System_Platform_numBits;
v___x_186_ = lean_unsigned_to_nat(64u);
v___x_187_ = lean_nat_dec_eq(v___x_185_, v___x_186_);
if (v___x_187_ == 0)
{
lean_object* v___x_188_; 
v___x_188_ = lean_unsigned_to_nat(268435456u);
v___y_164_ = v___x_188_;
goto v___jp_163_;
}
else
{
lean_object* v___x_189_; 
v___x_189_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_164_ = v___x_189_;
goto v___jp_163_;
}
v___jp_163_:
{
uint8_t v___x_165_; 
v___x_165_ = lean_nat_dec_le(v___x_162_, v___y_164_);
lean_dec(v___y_164_);
lean_dec(v___x_162_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; 
lean_dec(v___x_159_);
lean_dec(v___x_158_);
v___x_166_ = lean_box(0);
v___x_167_ = lean_bignum_panic_out_of_memory(v___x_166_);
return v___x_167_;
}
else
{
uint8_t v___x_168_; 
v___x_168_ = lean_nat_dec_le(v___x_159_, v___x_158_);
lean_dec(v___x_158_);
lean_dec(v___x_159_);
if (v___x_168_ == 0)
{
lean_object* v___x_169_; size_t v___x_170_; size_t v___x_171_; size_t v___x_172_; size_t v___x_173_; lean_object* v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; 
v___x_169_ = l_Nat_Big_mulCore___redArg(v_b_157_, v_a_156_);
v___x_170_ = lean_sarray_size(v___x_169_);
v___x_171_ = ((size_t)2ULL);
v___x_172_ = lean_usize_shift_right(v___x_170_, v___x_171_);
v___x_173_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_169_, v___x_172_);
v___x_174_ = lean_usize_to_nat(v___x_173_);
v___x_175_ = lean_nat_mul(v___x_174_, v___x_161_);
lean_dec(v___x_174_);
v___x_176_ = lean_byte_array_shrink(v___x_169_, v___x_175_);
lean_dec(v___x_175_);
return v___x_176_;
}
else
{
lean_object* v___x_177_; size_t v___x_178_; size_t v___x_179_; size_t v___x_180_; size_t v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; 
v___x_177_ = l_Nat_Big_mulCore___redArg(v_a_156_, v_b_157_);
v___x_178_ = lean_sarray_size(v___x_177_);
v___x_179_ = ((size_t)2ULL);
v___x_180_ = lean_usize_shift_right(v___x_178_, v___x_179_);
v___x_181_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_177_, v___x_180_);
v___x_182_ = lean_usize_to_nat(v___x_181_);
v___x_183_ = lean_nat_mul(v___x_182_, v___x_161_);
lean_dec(v___x_182_);
v___x_184_ = lean_byte_array_shrink(v___x_177_, v___x_183_);
lean_dec(v___x_183_);
return v___x_184_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mulBasecase___boxed(lean_object* v_a_190_, lean_object* v_b_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_Nat_Big_mulBasecase(v_a_190_, v_b_191_);
lean_dec_ref(v_b_191_);
lean_dec_ref(v_a_190_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits___redArg(lean_object* v_a_193_, size_t v_lo_194_, size_t v_hi_195_){
_start:
{
size_t v___x_196_; size_t v___x_197_; lean_object* v___x_198_; size_t v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_196_ = ((size_t)2ULL);
v___x_197_ = lean_usize_shift_left(v_lo_194_, v___x_196_);
v___x_198_ = lean_usize_to_nat(v___x_197_);
v___x_199_ = lean_usize_shift_left(v_hi_195_, v___x_196_);
v___x_200_ = lean_usize_to_nat(v___x_199_);
v___x_201_ = l_ByteArray_extract(v_a_193_, v___x_198_, v___x_200_);
lean_dec(v___x_200_);
lean_dec(v___x_198_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits___redArg___boxed(lean_object* v_a_202_, lean_object* v_lo_203_, lean_object* v_hi_204_){
_start:
{
size_t v_lo_boxed_205_; size_t v_hi_boxed_206_; lean_object* v_res_207_; 
v_lo_boxed_205_ = lean_unbox_usize(v_lo_203_);
lean_dec(v_lo_203_);
v_hi_boxed_206_ = lean_unbox_usize(v_hi_204_);
lean_dec(v_hi_204_);
v_res_207_ = l_Nat_Big_extractDigits___redArg(v_a_202_, v_lo_boxed_205_, v_hi_boxed_206_);
lean_dec_ref(v_a_202_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits(lean_object* v_a_208_, size_t v_lo_209_, size_t v_hi_210_, lean_object* v_h1_211_, lean_object* v_h2_212_){
_start:
{
size_t v___x_213_; size_t v___x_214_; lean_object* v___x_215_; size_t v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v___x_213_ = ((size_t)2ULL);
v___x_214_ = lean_usize_shift_left(v_lo_209_, v___x_213_);
v___x_215_ = lean_usize_to_nat(v___x_214_);
v___x_216_ = lean_usize_shift_left(v_hi_210_, v___x_213_);
v___x_217_ = lean_usize_to_nat(v___x_216_);
v___x_218_ = l_ByteArray_extract(v_a_208_, v___x_215_, v___x_217_);
lean_dec(v___x_217_);
lean_dec(v___x_215_);
return v___x_218_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_extractDigits___boxed(lean_object* v_a_219_, lean_object* v_lo_220_, lean_object* v_hi_221_, lean_object* v_h1_222_, lean_object* v_h2_223_){
_start:
{
size_t v_lo_boxed_224_; size_t v_hi_boxed_225_; lean_object* v_res_226_; 
v_lo_boxed_224_ = lean_unbox_usize(v_lo_220_);
lean_dec(v_lo_220_);
v_hi_boxed_225_ = lean_unbox_usize(v_hi_221_);
lean_dec(v_hi_221_);
v_res_226_ = l_Nat_Big_extractDigits(v_a_219_, v_lo_boxed_224_, v_hi_boxed_225_, v_h1_222_, v_h2_223_);
lean_dec_ref(v_a_219_);
return v_res_226_;
}
}
LEAN_EXPORT size_t l_Nat_Big_clampHi(lean_object* v_a_227_, size_t v_hi_228_){
_start:
{
size_t v___x_229_; size_t v___x_230_; size_t v___x_231_; uint8_t v___x_232_; 
v___x_229_ = lean_sarray_size(v_a_227_);
v___x_230_ = ((size_t)2ULL);
v___x_231_ = lean_usize_shift_right(v___x_229_, v___x_230_);
v___x_232_ = lean_usize_dec_le(v_hi_228_, v___x_231_);
if (v___x_232_ == 0)
{
return v___x_231_;
}
else
{
return v_hi_228_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_clampHi___boxed(lean_object* v_a_233_, lean_object* v_hi_234_){
_start:
{
size_t v_hi_boxed_235_; size_t v_res_236_; lean_object* v_r_237_; 
v_hi_boxed_235_ = lean_unbox_usize(v_hi_234_);
lean_dec(v_hi_234_);
v_res_236_ = l_Nat_Big_clampHi(v_a_233_, v_hi_boxed_235_);
lean_dec_ref(v_a_233_);
v_r_237_ = lean_box_usize(v_res_236_);
return v_r_237_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_slice(lean_object* v_a_238_, size_t v_lo_239_, size_t v_hi_240_){
_start:
{
size_t v___y_242_; size_t v___x_260_; size_t v___x_261_; size_t v___x_262_; uint8_t v___x_263_; 
v___x_260_ = lean_sarray_size(v_a_238_);
v___x_261_ = ((size_t)2ULL);
v___x_262_ = lean_usize_shift_right(v___x_260_, v___x_261_);
v___x_263_ = lean_usize_dec_le(v_hi_240_, v___x_262_);
if (v___x_263_ == 0)
{
v___y_242_ = v___x_262_;
goto v___jp_241_;
}
else
{
v___y_242_ = v_hi_240_;
goto v___jp_241_;
}
v___jp_241_:
{
uint8_t v___x_243_; 
v___x_243_ = lean_usize_dec_le(v___y_242_, v_lo_239_);
if (v___x_243_ == 0)
{
size_t v___x_244_; size_t v___x_245_; lean_object* v___x_246_; size_t v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; size_t v___x_250_; size_t v___x_251_; size_t v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_244_ = ((size_t)2ULL);
v___x_245_ = lean_usize_shift_left(v_lo_239_, v___x_244_);
v___x_246_ = lean_usize_to_nat(v___x_245_);
v___x_247_ = lean_usize_shift_left(v___y_242_, v___x_244_);
v___x_248_ = lean_usize_to_nat(v___x_247_);
v___x_249_ = l_ByteArray_extract(v_a_238_, v___x_246_, v___x_248_);
lean_dec(v___x_248_);
lean_dec(v___x_246_);
v___x_250_ = lean_sarray_size(v___x_249_);
v___x_251_ = lean_usize_shift_right(v___x_250_, v___x_244_);
v___x_252_ = l_Nat_Big_BigNat_topNonzero___redArg(v___x_249_, v___x_251_);
v___x_253_ = lean_usize_to_nat(v___x_252_);
v___x_254_ = lean_unsigned_to_nat(4u);
v___x_255_ = lean_nat_mul(v___x_253_, v___x_254_);
lean_dec(v___x_253_);
v___x_256_ = lean_byte_array_shrink(v___x_249_, v___x_255_);
lean_dec(v___x_255_);
return v___x_256_;
}
else
{
lean_object* v___x_257_; uint8_t v___x_258_; lean_object* v___x_259_; 
v___x_257_ = lean_unsigned_to_nat(0u);
v___x_258_ = 0;
v___x_259_ = lean_byte_array_replicate(v___x_257_, v___x_258_);
return v___x_259_;
}
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_slice___boxed(lean_object* v_a_264_, lean_object* v_lo_265_, lean_object* v_hi_266_){
_start:
{
size_t v_lo_boxed_267_; size_t v_hi_boxed_268_; lean_object* v_res_269_; 
v_lo_boxed_267_ = lean_unbox_usize(v_lo_265_);
lean_dec(v_lo_265_);
v_hi_boxed_268_ = lean_unbox_usize(v_hi_266_);
lean_dec(v_hi_266_);
v_res_269_ = l_Nat_Big_slice(v_a_264_, v_lo_boxed_267_, v_hi_boxed_268_);
lean_dec_ref(v_a_264_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDigits(lean_object* v_a_270_, size_t v_k_271_){
_start:
{
size_t v___x_272_; size_t v___x_273_; size_t v___x_274_; size_t v___x_275_; uint8_t v___x_276_; 
v___x_272_ = lean_sarray_size(v_a_270_);
v___x_273_ = ((size_t)2ULL);
v___x_274_ = lean_usize_shift_right(v___x_272_, v___x_273_);
v___x_275_ = ((size_t)0ULL);
v___x_276_ = lean_usize_dec_eq(v___x_274_, v___x_275_);
if (v___x_276_ == 0)
{
lean_object* v___x_277_; uint8_t v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; lean_object* v___x_282_; lean_object* v___x_283_; lean_object* v___y_285_; lean_object* v___x_302_; lean_object* v___x_303_; uint8_t v___x_304_; 
v___x_277_ = lean_unsigned_to_nat(0u);
v___x_278_ = 1;
v___x_279_ = l_Nat_Big_BigNat_n(v_a_270_);
v___x_280_ = lean_usize_to_nat(v_k_271_);
v___x_281_ = lean_nat_add(v___x_279_, v___x_280_);
lean_dec(v___x_280_);
lean_dec(v___x_279_);
v___x_282_ = lean_unsigned_to_nat(4u);
v___x_283_ = lean_nat_mul(v___x_281_, v___x_282_);
lean_dec(v___x_281_);
v___x_302_ = l_System_Platform_numBits;
v___x_303_ = lean_unsigned_to_nat(64u);
v___x_304_ = lean_nat_dec_eq(v___x_302_, v___x_303_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; 
v___x_305_ = lean_unsigned_to_nat(268435456u);
v___y_285_ = v___x_305_;
goto v___jp_284_;
}
else
{
lean_object* v___x_306_; 
v___x_306_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_285_ = v___x_306_;
goto v___jp_284_;
}
v___jp_284_:
{
uint8_t v___x_286_; 
v___x_286_ = lean_nat_dec_le(v___x_283_, v___y_285_);
lean_dec(v___y_285_);
lean_dec(v___x_283_);
if (v___x_286_ == 0)
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = lean_box(0);
v___x_288_ = lean_bignum_panic_out_of_memory(v___x_287_);
return v___x_288_;
}
else
{
size_t v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; size_t v___x_297_; lean_object* v___x_298_; size_t v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; 
v___x_289_ = lean_usize_add(v___x_274_, v_k_271_);
v___x_290_ = lean_usize_to_nat(v___x_289_);
v___x_291_ = lean_nat_mul(v___x_290_, v___x_282_);
lean_dec(v___x_290_);
v___x_292_ = lean_unsigned_to_nat(1u);
v___x_293_ = lean_nat_add(v___x_291_, v___x_292_);
v___x_294_ = 0;
v___x_295_ = lean_byte_array_replicate(v___x_293_, v___x_294_);
lean_dec(v___x_293_);
v___x_296_ = lean_byte_array_shrink(v___x_295_, v___x_291_);
lean_dec(v___x_291_);
v___x_297_ = lean_usize_shift_left(v_k_271_, v___x_273_);
v___x_298_ = lean_usize_to_nat(v___x_297_);
v___x_299_ = lean_usize_shift_left(v___x_274_, v___x_273_);
v___x_300_ = lean_usize_to_nat(v___x_299_);
v___x_301_ = lean_byte_array_copy_slice(v_a_270_, v___x_277_, v___x_296_, v___x_298_, v___x_300_, v___x_278_);
lean_dec(v___x_300_);
lean_dec(v___x_298_);
return v___x_301_;
}
}
}
else
{
lean_inc_ref(v_a_270_);
return v_a_270_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_shiftDigits___boxed(lean_object* v_a_307_, lean_object* v_k_308_){
_start:
{
size_t v_k_boxed_309_; lean_object* v_res_310_; 
v_k_boxed_309_ = lean_unbox_usize(v_k_308_);
lean_dec(v_k_308_);
v_res_310_ = l_Nat_Big_shiftDigits(v_a_307_, v_k_boxed_309_);
lean_dec_ref(v_a_307_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul(lean_object* v_a_311_, lean_object* v_b_312_){
_start:
{
size_t v___x_313_; size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; uint8_t v___x_318_; 
v___x_313_ = lean_sarray_size(v_a_311_);
v___x_314_ = ((size_t)2ULL);
v___x_315_ = lean_usize_shift_right(v___x_313_, v___x_314_);
v___x_316_ = lean_sarray_size(v_b_312_);
v___x_317_ = lean_usize_shift_right(v___x_316_, v___x_314_);
v___x_318_ = lean_usize_dec_lt(v___x_315_, v___x_317_);
if (v___x_318_ == 0)
{
size_t v___x_319_; uint8_t v___x_320_; 
v___x_319_ = ((size_t)48ULL);
v___x_320_ = lean_usize_dec_lt(v___x_317_, v___x_319_);
if (v___x_320_ == 0)
{
size_t v___x_321_; size_t v_m_322_; size_t v___x_323_; lean_object* v_a0_324_; lean_object* v___y_326_; lean_object* v_a1_329_; uint8_t v___x_330_; 
v___x_321_ = ((size_t)1ULL);
v_m_322_ = lean_usize_shift_right(v___x_315_, v___x_321_);
v___x_323_ = ((size_t)0ULL);
v_a0_324_ = l_Nat_Big_slice(v_a_311_, v___x_323_, v_m_322_);
v_a1_329_ = l_Nat_Big_slice(v_a_311_, v_m_322_, v___x_315_);
v___x_330_ = lean_usize_dec_le(v___x_317_, v_m_322_);
if (v___x_330_ == 0)
{
lean_object* v_b0_331_; lean_object* v_b1_332_; lean_object* v_z0_333_; lean_object* v___y_335_; lean_object* v___y_336_; lean_object* v_z2_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v_z1_344_; uint8_t v___y_346_; lean_object* v___y_347_; lean_object* v___y_348_; lean_object* v___y_349_; lean_object* v___y_350_; size_t v___y_351_; lean_object* v___y_352_; lean_object* v___y_370_; size_t v___x_386_; size_t v___x_387_; uint8_t v___x_388_; 
v_b0_331_ = l_Nat_Big_slice(v_b_312_, v___x_323_, v_m_322_);
v_b1_332_ = l_Nat_Big_slice(v_b_312_, v_m_322_, v___x_317_);
v_z0_333_ = l_Nat_Big_mul(v_a0_324_, v_b0_331_);
v_z2_339_ = l_Nat_Big_mul(v_a1_329_, v_b1_332_);
v___x_340_ = l_Nat_Big_add(v_a0_324_, v_a1_329_);
lean_dec_ref(v_a1_329_);
lean_dec_ref(v_a0_324_);
v___x_341_ = l_Nat_Big_add(v_b0_331_, v_b1_332_);
lean_dec_ref(v_b1_332_);
lean_dec_ref(v_b0_331_);
v___x_342_ = l_Nat_Big_mul(v___x_340_, v___x_341_);
lean_dec_ref(v___x_341_);
lean_dec_ref(v___x_340_);
v___x_343_ = l_Nat_Big_sub(v___x_342_, v_z0_333_);
lean_dec_ref(v___x_342_);
v_z1_344_ = l_Nat_Big_sub(v___x_343_, v_z2_339_);
lean_dec_ref(v___x_343_);
v___x_386_ = lean_sarray_size(v_z2_339_);
v___x_387_ = lean_usize_shift_right(v___x_386_, v___x_314_);
v___x_388_ = lean_usize_dec_eq(v___x_387_, v___x_323_);
if (v___x_388_ == 0)
{
size_t v___x_389_; lean_object* v___x_390_; uint8_t v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___y_398_; lean_object* v___x_415_; lean_object* v___x_416_; uint8_t v___x_417_; 
v___x_389_ = lean_usize_shift_left(v_m_322_, v___x_321_);
v___x_390_ = lean_unsigned_to_nat(0u);
v___x_391_ = 1;
v___x_392_ = l_Nat_Big_BigNat_n(v_z2_339_);
v___x_393_ = lean_usize_to_nat(v___x_389_);
v___x_394_ = lean_nat_add(v___x_392_, v___x_393_);
lean_dec(v___x_393_);
lean_dec(v___x_392_);
v___x_395_ = lean_unsigned_to_nat(4u);
v___x_396_ = lean_nat_mul(v___x_394_, v___x_395_);
lean_dec(v___x_394_);
v___x_415_ = l_System_Platform_numBits;
v___x_416_ = lean_unsigned_to_nat(64u);
v___x_417_ = lean_nat_dec_eq(v___x_415_, v___x_416_);
if (v___x_417_ == 0)
{
lean_object* v___x_418_; 
v___x_418_ = lean_unsigned_to_nat(268435456u);
v___y_398_ = v___x_418_;
goto v___jp_397_;
}
else
{
lean_object* v___x_419_; 
v___x_419_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_398_ = v___x_419_;
goto v___jp_397_;
}
v___jp_397_:
{
uint8_t v___x_399_; 
v___x_399_ = lean_nat_dec_le(v___x_396_, v___y_398_);
lean_dec(v___y_398_);
lean_dec(v___x_396_);
if (v___x_399_ == 0)
{
lean_object* v___x_400_; lean_object* v___x_401_; 
lean_dec_ref(v_z2_339_);
v___x_400_ = lean_box(0);
v___x_401_ = lean_bignum_panic_out_of_memory(v___x_400_);
v___y_370_ = v___x_401_;
goto v___jp_369_;
}
else
{
size_t v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; uint8_t v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; size_t v___x_410_; lean_object* v___x_411_; size_t v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
v___x_402_ = lean_usize_add(v___x_387_, v___x_389_);
v___x_403_ = lean_usize_to_nat(v___x_402_);
v___x_404_ = lean_nat_mul(v___x_403_, v___x_395_);
lean_dec(v___x_403_);
v___x_405_ = lean_unsigned_to_nat(1u);
v___x_406_ = lean_nat_add(v___x_404_, v___x_405_);
v___x_407_ = 0;
v___x_408_ = lean_byte_array_replicate(v___x_406_, v___x_407_);
lean_dec(v___x_406_);
v___x_409_ = lean_byte_array_shrink(v___x_408_, v___x_404_);
lean_dec(v___x_404_);
v___x_410_ = lean_usize_shift_left(v___x_389_, v___x_314_);
v___x_411_ = lean_usize_to_nat(v___x_410_);
v___x_412_ = lean_usize_shift_left(v___x_387_, v___x_314_);
v___x_413_ = lean_usize_to_nat(v___x_412_);
v___x_414_ = lean_byte_array_copy_slice(v_z2_339_, v___x_390_, v___x_409_, v___x_411_, v___x_413_, v___x_391_);
lean_dec(v___x_413_);
lean_dec(v___x_411_);
lean_dec_ref(v_z2_339_);
v___y_370_ = v___x_414_;
goto v___jp_369_;
}
}
}
else
{
v___y_370_ = v_z2_339_;
goto v___jp_369_;
}
v___jp_334_:
{
lean_object* v___x_337_; lean_object* v___x_338_; 
v___x_337_ = l_Nat_Big_add(v___y_335_, v___y_336_);
lean_dec_ref(v___y_336_);
lean_dec_ref(v___y_335_);
v___x_338_ = l_Nat_Big_add(v___x_337_, v_z0_333_);
lean_dec_ref(v_z0_333_);
lean_dec_ref(v___x_337_);
return v___x_338_;
}
v___jp_345_:
{
uint8_t v___x_353_; 
v___x_353_ = lean_nat_dec_le(v___y_350_, v___y_352_);
lean_dec(v___y_352_);
lean_dec(v___y_350_);
if (v___x_353_ == 0)
{
lean_object* v___x_354_; lean_object* v___x_355_; 
lean_dec_ref(v_z1_344_);
v___x_354_ = lean_box(0);
v___x_355_ = lean_bignum_panic_out_of_memory(v___x_354_);
v___y_335_ = v___y_349_;
v___y_336_ = v___x_355_;
goto v___jp_334_;
}
else
{
size_t v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; uint8_t v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; size_t v___x_364_; lean_object* v___x_365_; size_t v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; 
v___x_356_ = lean_usize_add(v___y_351_, v_m_322_);
v___x_357_ = lean_usize_to_nat(v___x_356_);
v___x_358_ = lean_nat_mul(v___x_357_, v___y_347_);
lean_dec(v___x_357_);
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_nat_add(v___x_358_, v___x_359_);
v___x_361_ = 0;
v___x_362_ = lean_byte_array_replicate(v___x_360_, v___x_361_);
lean_dec(v___x_360_);
v___x_363_ = lean_byte_array_shrink(v___x_362_, v___x_358_);
lean_dec(v___x_358_);
v___x_364_ = lean_usize_shift_left(v_m_322_, v___x_314_);
v___x_365_ = lean_usize_to_nat(v___x_364_);
v___x_366_ = lean_usize_shift_left(v___y_351_, v___x_314_);
v___x_367_ = lean_usize_to_nat(v___x_366_);
v___x_368_ = lean_byte_array_copy_slice(v_z1_344_, v___y_348_, v___x_363_, v___x_365_, v___x_367_, v___y_346_);
lean_dec(v___x_367_);
lean_dec(v___x_365_);
lean_dec_ref(v_z1_344_);
v___y_335_ = v___y_349_;
v___y_336_ = v___x_368_;
goto v___jp_334_;
}
}
v___jp_369_:
{
size_t v___x_371_; size_t v___x_372_; uint8_t v___x_373_; 
v___x_371_ = lean_sarray_size(v_z1_344_);
v___x_372_ = lean_usize_shift_right(v___x_371_, v___x_314_);
v___x_373_ = lean_usize_dec_eq(v___x_372_, v___x_323_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; uint8_t v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
v___x_374_ = lean_unsigned_to_nat(0u);
v___x_375_ = 1;
v___x_376_ = l_Nat_Big_BigNat_n(v_z1_344_);
v___x_377_ = lean_usize_to_nat(v_m_322_);
v___x_378_ = lean_nat_add(v___x_376_, v___x_377_);
lean_dec(v___x_377_);
lean_dec(v___x_376_);
v___x_379_ = lean_unsigned_to_nat(4u);
v___x_380_ = lean_nat_mul(v___x_378_, v___x_379_);
lean_dec(v___x_378_);
v___x_381_ = l_System_Platform_numBits;
v___x_382_ = lean_unsigned_to_nat(64u);
v___x_383_ = lean_nat_dec_eq(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; 
v___x_384_ = lean_unsigned_to_nat(268435456u);
v___y_346_ = v___x_375_;
v___y_347_ = v___x_379_;
v___y_348_ = v___x_374_;
v___y_349_ = v___y_370_;
v___y_350_ = v___x_380_;
v___y_351_ = v___x_372_;
v___y_352_ = v___x_384_;
goto v___jp_345_;
}
else
{
lean_object* v___x_385_; 
v___x_385_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_346_ = v___x_375_;
v___y_347_ = v___x_379_;
v___y_348_ = v___x_374_;
v___y_349_ = v___y_370_;
v___y_350_ = v___x_380_;
v___y_351_ = v___x_372_;
v___y_352_ = v___x_385_;
goto v___jp_345_;
}
}
else
{
v___y_335_ = v___y_370_;
v___y_336_ = v_z1_344_;
goto v___jp_334_;
}
}
}
else
{
lean_object* v___x_420_; size_t v___x_421_; size_t v___x_422_; uint8_t v___x_423_; 
v___x_420_ = l_Nat_Big_mul(v_a1_329_, v_b_312_);
lean_dec_ref(v_a1_329_);
v___x_421_ = lean_sarray_size(v___x_420_);
v___x_422_ = lean_usize_shift_right(v___x_421_, v___x_314_);
v___x_423_ = lean_usize_dec_eq(v___x_422_, v___x_323_);
if (v___x_423_ == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___y_431_; lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v___x_450_; 
v___x_424_ = lean_unsigned_to_nat(0u);
v___x_425_ = l_Nat_Big_BigNat_n(v___x_420_);
v___x_426_ = lean_usize_to_nat(v_m_322_);
v___x_427_ = lean_nat_add(v___x_425_, v___x_426_);
lean_dec(v___x_426_);
lean_dec(v___x_425_);
v___x_428_ = lean_unsigned_to_nat(4u);
v___x_429_ = lean_nat_mul(v___x_427_, v___x_428_);
lean_dec(v___x_427_);
v___x_448_ = l_System_Platform_numBits;
v___x_449_ = lean_unsigned_to_nat(64u);
v___x_450_ = lean_nat_dec_eq(v___x_448_, v___x_449_);
if (v___x_450_ == 0)
{
lean_object* v___x_451_; 
v___x_451_ = lean_unsigned_to_nat(268435456u);
v___y_431_ = v___x_451_;
goto v___jp_430_;
}
else
{
lean_object* v___x_452_; 
v___x_452_ = lean_uint64_to_nat(1152921504606846976ULL);
v___y_431_ = v___x_452_;
goto v___jp_430_;
}
v___jp_430_:
{
uint8_t v___x_432_; 
v___x_432_ = lean_nat_dec_le(v___x_429_, v___y_431_);
lean_dec(v___y_431_);
lean_dec(v___x_429_);
if (v___x_432_ == 0)
{
lean_object* v___x_433_; lean_object* v___x_434_; 
lean_dec_ref(v___x_420_);
v___x_433_ = lean_box(0);
v___x_434_ = lean_bignum_panic_out_of_memory(v___x_433_);
v___y_326_ = v___x_434_;
goto v___jp_325_;
}
else
{
size_t v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; uint8_t v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; size_t v___x_443_; lean_object* v___x_444_; size_t v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v___x_435_ = lean_usize_add(v___x_422_, v_m_322_);
v___x_436_ = lean_usize_to_nat(v___x_435_);
v___x_437_ = lean_nat_mul(v___x_436_, v___x_428_);
lean_dec(v___x_436_);
v___x_438_ = lean_unsigned_to_nat(1u);
v___x_439_ = lean_nat_add(v___x_437_, v___x_438_);
v___x_440_ = 0;
v___x_441_ = lean_byte_array_replicate(v___x_439_, v___x_440_);
lean_dec(v___x_439_);
v___x_442_ = lean_byte_array_shrink(v___x_441_, v___x_437_);
lean_dec(v___x_437_);
v___x_443_ = lean_usize_shift_left(v_m_322_, v___x_314_);
v___x_444_ = lean_usize_to_nat(v___x_443_);
v___x_445_ = lean_usize_shift_left(v___x_422_, v___x_314_);
v___x_446_ = lean_usize_to_nat(v___x_445_);
v___x_447_ = lean_byte_array_copy_slice(v___x_420_, v___x_424_, v___x_442_, v___x_444_, v___x_446_, v___x_330_);
lean_dec(v___x_446_);
lean_dec(v___x_444_);
lean_dec_ref(v___x_420_);
v___y_326_ = v___x_447_;
goto v___jp_325_;
}
}
}
else
{
v___y_326_ = v___x_420_;
goto v___jp_325_;
}
}
v___jp_325_:
{
lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_327_ = l_Nat_Big_mul(v_a0_324_, v_b_312_);
lean_dec_ref(v_a0_324_);
v___x_328_ = l_Nat_Big_add(v___y_326_, v___x_327_);
lean_dec_ref(v___x_327_);
lean_dec_ref(v___y_326_);
return v___x_328_;
}
}
else
{
lean_object* v___x_453_; 
v___x_453_ = l_Nat_Big_mulBasecase(v_a_311_, v_b_312_);
return v___x_453_;
}
}
else
{
{
lean_object* _tmp_0 = v_b_312_;
lean_object* _tmp_1 = v_a_311_;
v_a_311_ = _tmp_0;
v_b_312_ = _tmp_1;
}
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_mul___boxed(lean_object* v_a_455_, lean_object* v_b_456_){
_start:
{
lean_object* v_res_457_; 
v_res_457_ = l_Nat_Big_mul(v_a_455_, v_b_456_);
lean_dec_ref(v_b_456_);
lean_dec_ref(v_a_455_);
return v_res_457_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powLoop(lean_object* v_base_458_, size_t v_e_459_, lean_object* v_acc_460_){
_start:
{
size_t v___x_461_; uint8_t v___x_462_; 
v___x_461_ = ((size_t)0ULL);
v___x_462_ = lean_usize_dec_eq(v_e_459_, v___x_461_);
if (v___x_462_ == 0)
{
size_t v___x_463_; lean_object* v___y_465_; size_t v___x_470_; uint8_t v___x_471_; 
v___x_463_ = ((size_t)1ULL);
v___x_470_ = lean_usize_land(v_e_459_, v___x_463_);
v___x_471_ = lean_usize_dec_eq(v___x_470_, v___x_463_);
if (v___x_471_ == 0)
{
v___y_465_ = v_acc_460_;
goto v___jp_464_;
}
else
{
lean_object* v___x_472_; 
v___x_472_ = l_Nat_Big_mul(v_acc_460_, v_base_458_);
lean_dec_ref(v_acc_460_);
v___y_465_ = v___x_472_;
goto v___jp_464_;
}
v___jp_464_:
{
uint8_t v___x_466_; 
v___x_466_ = lean_usize_dec_eq(v_e_459_, v___x_463_);
if (v___x_466_ == 0)
{
lean_object* v___x_467_; size_t v___x_468_; 
v___x_467_ = l_Nat_Big_mul(v_base_458_, v_base_458_);
lean_dec_ref(v_base_458_);
v___x_468_ = lean_usize_shift_right(v_e_459_, v___x_463_);
v_base_458_ = v___x_467_;
v_e_459_ = v___x_468_;
v_acc_460_ = v___y_465_;
goto _start;
}
else
{
lean_dec_ref(v_base_458_);
return v___y_465_;
}
}
}
else
{
lean_dec_ref(v_base_458_);
return v_acc_460_;
}
}
}
LEAN_EXPORT lean_object* l_Nat_Big_powLoop___boxed(lean_object* v_base_473_, lean_object* v_e_474_, lean_object* v_acc_475_){
_start:
{
size_t v_e_boxed_476_; lean_object* v_res_477_; 
v_e_boxed_476_ = lean_unbox_usize(v_e_474_);
lean_dec(v_e_474_);
v_res_477_ = l_Nat_Big_powLoop(v_base_473_, v_e_boxed_476_, v_acc_475_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow(lean_object* v_a_478_, size_t v_e_479_){
_start:
{
uint64_t v___x_480_; lean_object* v___x_481_; lean_object* v___x_482_; 
v___x_480_ = 1ULL;
v___x_481_ = l_Nat_Big_ofUInt64(v___x_480_);
v___x_482_ = l_Nat_Big_powLoop(v_a_478_, v_e_479_, v___x_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Nat_Big_pow___boxed(lean_object* v_a_483_, lean_object* v_e_484_){
_start:
{
size_t v_e_boxed_485_; lean_object* v_res_486_; 
v_e_boxed_485_ = lean_unbox_usize(v_e_484_);
lean_dec(v_e_484_);
v_res_486_ = l_Nat_Big_pow(v_a_483_, v_e_boxed_485_);
return v_res_486_;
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
