// Lean compiler output
// Module: Std.Http.Data.Headers.Bytes
// Imports: public import Init.Data.String.Basic public import Std.Http.Internal.Char import Init.Omega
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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint32_t lean_uint8_to_uint32(uint8_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_all(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_all___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_isTchar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_isTchar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_isNotWhitespace(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_isNotWhitespace___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_get(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_get___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespace(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespace___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespaceBack(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespaceBack___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findByte(lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findByte___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipZeros(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipZeros___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findLastByte(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findLastByte___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allFrom(lean_object* v_p_1_, lean_object* v_s_2_, lean_object* v_i_3_){
_start:
{
lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_4_ = lean_string_utf8_byte_size(v_s_2_);
v___x_5_ = lean_nat_dec_lt(v_i_3_, v___x_4_);
if (v___x_5_ == 0)
{
uint8_t v___x_6_; 
lean_dec(v_i_3_);
lean_dec_ref(v_p_1_);
v___x_6_ = 1;
return v___x_6_;
}
else
{
uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v___x_10_; 
lean_inc(v_i_3_);
v___x_7_ = lean_string_get_byte_fast(v_s_2_, v_i_3_);
v___x_8_ = lean_box(v___x_7_);
lean_inc_ref(v_p_1_);
v___x_9_ = lean_apply_1(v_p_1_, v___x_8_);
v___x_10_ = lean_unbox(v___x_9_);
if (v___x_10_ == 0)
{
uint8_t v___x_11_; 
lean_dec(v_i_3_);
lean_dec_ref(v_p_1_);
v___x_11_ = lean_unbox(v___x_9_);
return v___x_11_;
}
else
{
lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_12_ = lean_unsigned_to_nat(1u);
v___x_13_ = lean_nat_add(v_i_3_, v___x_12_);
lean_dec(v_i_3_);
v_i_3_ = v___x_13_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allFrom___boxed(lean_object* v_p_15_, lean_object* v_s_16_, lean_object* v_i_17_){
_start:
{
uint8_t v_res_18_; lean_object* v_r_19_; 
v_res_18_ = l_Std_Http_Internal_Bytes_allFrom(v_p_15_, v_s_16_, v_i_17_);
lean_dec_ref(v_s_16_);
v_r_19_ = lean_box(v_res_18_);
return v_r_19_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_all(lean_object* v_p_20_, lean_object* v_s_21_){
_start:
{
lean_object* v___x_22_; uint8_t v___x_23_; 
v___x_22_ = lean_unsigned_to_nat(0u);
v___x_23_ = l_Std_Http_Internal_Bytes_allFrom(v_p_20_, v_s_21_, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_all___boxed(lean_object* v_p_24_, lean_object* v_s_25_){
_start:
{
uint8_t v_res_26_; lean_object* v_r_27_; 
v_res_26_ = l_Std_Http_Internal_Bytes_all(v_p_24_, v_s_25_);
lean_dec_ref(v_s_25_);
v_r_27_ = lean_box(v_res_26_);
return v_r_27_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_isTchar(uint8_t v_b_28_){
_start:
{
uint32_t v___x_29_; uint32_t v___x_40_; uint8_t v___x_41_; 
v___x_29_ = lean_uint8_to_uint32(v_b_28_);
v___x_40_ = 33;
v___x_41_ = lean_uint32_dec_eq(v___x_29_, v___x_40_);
if (v___x_41_ == 0)
{
uint32_t v___x_42_; uint8_t v___x_43_; 
v___x_42_ = 35;
v___x_43_ = lean_uint32_dec_eq(v___x_29_, v___x_42_);
if (v___x_43_ == 0)
{
uint32_t v___x_44_; uint8_t v___x_45_; 
v___x_44_ = 36;
v___x_45_ = lean_uint32_dec_eq(v___x_29_, v___x_44_);
if (v___x_45_ == 0)
{
uint32_t v___x_46_; uint8_t v___x_47_; 
v___x_46_ = 37;
v___x_47_ = lean_uint32_dec_eq(v___x_29_, v___x_46_);
if (v___x_47_ == 0)
{
uint32_t v___x_48_; uint8_t v___x_49_; 
v___x_48_ = 38;
v___x_49_ = lean_uint32_dec_eq(v___x_29_, v___x_48_);
if (v___x_49_ == 0)
{
uint32_t v___x_50_; uint8_t v___x_51_; 
v___x_50_ = 39;
v___x_51_ = lean_uint32_dec_eq(v___x_29_, v___x_50_);
if (v___x_51_ == 0)
{
uint32_t v___x_52_; uint8_t v___x_53_; 
v___x_52_ = 42;
v___x_53_ = lean_uint32_dec_eq(v___x_29_, v___x_52_);
if (v___x_53_ == 0)
{
uint32_t v___x_54_; uint8_t v___x_55_; 
v___x_54_ = 43;
v___x_55_ = lean_uint32_dec_eq(v___x_29_, v___x_54_);
if (v___x_55_ == 0)
{
uint32_t v___x_56_; uint8_t v___x_57_; 
v___x_56_ = 45;
v___x_57_ = lean_uint32_dec_eq(v___x_29_, v___x_56_);
if (v___x_57_ == 0)
{
uint32_t v___x_58_; uint8_t v___x_59_; 
v___x_58_ = 46;
v___x_59_ = lean_uint32_dec_eq(v___x_29_, v___x_58_);
if (v___x_59_ == 0)
{
uint32_t v___x_60_; uint8_t v___x_61_; 
v___x_60_ = 94;
v___x_61_ = lean_uint32_dec_eq(v___x_29_, v___x_60_);
if (v___x_61_ == 0)
{
uint32_t v___x_62_; uint8_t v___x_63_; 
v___x_62_ = 95;
v___x_63_ = lean_uint32_dec_eq(v___x_29_, v___x_62_);
if (v___x_63_ == 0)
{
uint32_t v___x_64_; uint8_t v___x_65_; 
v___x_64_ = 96;
v___x_65_ = lean_uint32_dec_eq(v___x_29_, v___x_64_);
if (v___x_65_ == 0)
{
uint32_t v___x_66_; uint8_t v___x_67_; 
v___x_66_ = 124;
v___x_67_ = lean_uint32_dec_eq(v___x_29_, v___x_66_);
if (v___x_67_ == 0)
{
uint32_t v___x_68_; uint8_t v___x_69_; 
v___x_68_ = 126;
v___x_69_ = lean_uint32_dec_eq(v___x_29_, v___x_68_);
if (v___x_69_ == 0)
{
uint32_t v___x_70_; uint8_t v___x_71_; 
v___x_70_ = 48;
v___x_71_ = lean_uint32_dec_le(v___x_70_, v___x_29_);
if (v___x_71_ == 0)
{
goto v___jp_35_;
}
else
{
uint32_t v___x_72_; uint8_t v___x_73_; 
v___x_72_ = 57;
v___x_73_ = lean_uint32_dec_le(v___x_29_, v___x_72_);
if (v___x_73_ == 0)
{
goto v___jp_35_;
}
else
{
return v___x_73_;
}
}
}
else
{
return v___x_69_;
}
}
else
{
return v___x_67_;
}
}
else
{
return v___x_65_;
}
}
else
{
return v___x_63_;
}
}
else
{
return v___x_61_;
}
}
else
{
return v___x_59_;
}
}
else
{
return v___x_57_;
}
}
else
{
return v___x_55_;
}
}
else
{
return v___x_53_;
}
}
else
{
return v___x_51_;
}
}
else
{
return v___x_49_;
}
}
else
{
return v___x_47_;
}
}
else
{
return v___x_45_;
}
}
else
{
return v___x_43_;
}
}
else
{
return v___x_41_;
}
v___jp_30_:
{
uint32_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 97;
v___x_32_ = lean_uint32_dec_le(v___x_31_, v___x_29_);
if (v___x_32_ == 0)
{
return v___x_32_;
}
else
{
uint32_t v___x_33_; uint8_t v___x_34_; 
v___x_33_ = 122;
v___x_34_ = lean_uint32_dec_le(v___x_29_, v___x_33_);
return v___x_34_;
}
}
v___jp_35_:
{
uint32_t v___x_36_; uint8_t v___x_37_; 
v___x_36_ = 65;
v___x_37_ = lean_uint32_dec_le(v___x_36_, v___x_29_);
if (v___x_37_ == 0)
{
goto v___jp_30_;
}
else
{
uint32_t v___x_38_; uint8_t v___x_39_; 
v___x_38_ = 90;
v___x_39_ = lean_uint32_dec_le(v___x_29_, v___x_38_);
if (v___x_39_ == 0)
{
goto v___jp_30_;
}
else
{
return v___x_39_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_isTchar___boxed(lean_object* v_b_74_){
_start:
{
uint8_t v_b_boxed_75_; uint8_t v_res_76_; lean_object* v_r_77_; 
v_b_boxed_75_ = lean_unbox(v_b_74_);
v_res_76_ = l_Std_Http_Internal_Bytes_isTchar(v_b_boxed_75_);
v_r_77_ = lean_box(v_res_76_);
return v_r_77_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_isNotWhitespace(uint8_t v_b_78_){
_start:
{
uint32_t v___x_79_; uint32_t v___x_80_; uint8_t v___x_81_; 
v___x_79_ = lean_uint8_to_uint32(v_b_78_);
v___x_80_ = 32;
v___x_81_ = lean_uint32_dec_eq(v___x_79_, v___x_80_);
if (v___x_81_ == 0)
{
uint32_t v___x_82_; uint8_t v___x_83_; 
v___x_82_ = 9;
v___x_83_ = lean_uint32_dec_eq(v___x_79_, v___x_82_);
if (v___x_83_ == 0)
{
uint32_t v___x_84_; uint8_t v___x_85_; 
v___x_84_ = 13;
v___x_85_ = lean_uint32_dec_eq(v___x_79_, v___x_84_);
if (v___x_85_ == 0)
{
uint32_t v___x_86_; uint8_t v___x_87_; 
v___x_86_ = 10;
v___x_87_ = lean_uint32_dec_eq(v___x_79_, v___x_86_);
if (v___x_87_ == 0)
{
uint8_t v___x_88_; 
v___x_88_ = 1;
return v___x_88_;
}
else
{
return v___x_85_;
}
}
else
{
return v___x_83_;
}
}
else
{
return v___x_81_;
}
}
else
{
uint8_t v___x_89_; 
v___x_89_ = 0;
return v___x_89_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_isNotWhitespace___boxed(lean_object* v_b_90_){
_start:
{
uint8_t v_b_boxed_91_; uint8_t v_res_92_; lean_object* v_r_93_; 
v_b_boxed_91_ = lean_unbox(v_b_90_);
v_res_92_ = l_Std_Http_Internal_Bytes_isNotWhitespace(v_b_boxed_91_);
v_r_93_ = lean_box(v_res_92_);
return v_r_93_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_get(lean_object* v_s_94_, lean_object* v_i_95_){
_start:
{
lean_object* v___x_96_; uint8_t v___x_97_; 
v___x_96_ = lean_string_utf8_byte_size(v_s_94_);
v___x_97_ = lean_nat_dec_lt(v_i_95_, v___x_96_);
if (v___x_97_ == 0)
{
uint8_t v___x_98_; 
lean_dec(v_i_95_);
v___x_98_ = 0;
return v___x_98_;
}
else
{
uint8_t v___x_99_; 
v___x_99_ = lean_string_get_byte_fast(v_s_94_, v_i_95_);
return v___x_99_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_get___boxed(lean_object* v_s_100_, lean_object* v_i_101_){
_start:
{
uint8_t v_res_102_; lean_object* v_r_103_; 
v_res_102_ = l_Std_Http_Internal_Bytes_get(v_s_100_, v_i_101_);
lean_dec_ref(v_s_100_);
v_r_103_ = lean_box(v_res_102_);
return v_r_103_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespace(lean_object* v_s_104_, lean_object* v_i_105_, lean_object* v_stop_106_){
_start:
{
uint8_t v___x_111_; 
v___x_111_ = lean_nat_dec_lt(v_i_105_, v_stop_106_);
if (v___x_111_ == 0)
{
return v_i_105_;
}
else
{
lean_object* v___x_112_; uint8_t v___x_113_; 
v___x_112_ = lean_string_utf8_byte_size(v_s_104_);
v___x_113_ = lean_nat_dec_lt(v_i_105_, v___x_112_);
if (v___x_113_ == 0)
{
return v_i_105_;
}
else
{
uint8_t v___x_114_; uint32_t v___x_115_; uint32_t v___x_116_; uint8_t v___x_117_; 
lean_inc(v_i_105_);
v___x_114_ = lean_string_get_byte_fast(v_s_104_, v_i_105_);
v___x_115_ = lean_uint8_to_uint32(v___x_114_);
v___x_116_ = 32;
v___x_117_ = lean_uint32_dec_eq(v___x_115_, v___x_116_);
if (v___x_117_ == 0)
{
uint32_t v___x_118_; uint8_t v___x_119_; 
v___x_118_ = 9;
v___x_119_ = lean_uint32_dec_eq(v___x_115_, v___x_118_);
if (v___x_119_ == 0)
{
uint32_t v___x_120_; uint8_t v___x_121_; 
v___x_120_ = 13;
v___x_121_ = lean_uint32_dec_eq(v___x_115_, v___x_120_);
if (v___x_121_ == 0)
{
uint32_t v___x_122_; uint8_t v___x_123_; 
v___x_122_ = 10;
v___x_123_ = lean_uint32_dec_eq(v___x_115_, v___x_122_);
if (v___x_123_ == 0)
{
return v_i_105_;
}
else
{
goto v___jp_107_;
}
}
else
{
goto v___jp_107_;
}
}
else
{
goto v___jp_107_;
}
}
else
{
goto v___jp_107_;
}
}
}
v___jp_107_:
{
lean_object* v___x_108_; lean_object* v___x_109_; 
v___x_108_ = lean_unsigned_to_nat(1u);
v___x_109_ = lean_nat_add(v_i_105_, v___x_108_);
lean_dec(v_i_105_);
v_i_105_ = v___x_109_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespace___boxed(lean_object* v_s_124_, lean_object* v_i_125_, lean_object* v_stop_126_){
_start:
{
lean_object* v_res_127_; 
v_res_127_ = l_Std_Http_Internal_Bytes_skipWhitespace(v_s_124_, v_i_125_, v_stop_126_);
lean_dec(v_stop_126_);
lean_dec_ref(v_s_124_);
return v_res_127_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespaceBack(lean_object* v_s_128_, lean_object* v_start_129_, lean_object* v_j_130_){
_start:
{
uint8_t v___x_131_; 
v___x_131_ = lean_nat_dec_lt(v_start_129_, v_j_130_);
if (v___x_131_ == 0)
{
return v_j_130_;
}
else
{
lean_object* v___x_132_; lean_object* v___x_133_; uint8_t v___y_135_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_132_ = lean_unsigned_to_nat(1u);
v___x_133_ = lean_nat_sub(v_j_130_, v___x_132_);
v___x_149_ = lean_string_utf8_byte_size(v_s_128_);
v___x_150_ = lean_nat_dec_lt(v___x_133_, v___x_149_);
if (v___x_150_ == 0)
{
uint8_t v___x_151_; 
v___x_151_ = 0;
v___y_135_ = v___x_151_;
goto v___jp_134_;
}
else
{
uint8_t v___x_152_; 
lean_inc(v___x_133_);
v___x_152_ = lean_string_get_byte_fast(v_s_128_, v___x_133_);
v___y_135_ = v___x_152_;
goto v___jp_134_;
}
v___jp_134_:
{
uint32_t v___x_136_; uint32_t v___x_137_; uint8_t v___x_138_; 
v___x_136_ = lean_uint8_to_uint32(v___y_135_);
v___x_137_ = 32;
v___x_138_ = lean_uint32_dec_eq(v___x_136_, v___x_137_);
if (v___x_138_ == 0)
{
uint32_t v___x_139_; uint8_t v___x_140_; 
v___x_139_ = 9;
v___x_140_ = lean_uint32_dec_eq(v___x_136_, v___x_139_);
if (v___x_140_ == 0)
{
uint32_t v___x_141_; uint8_t v___x_142_; 
v___x_141_ = 13;
v___x_142_ = lean_uint32_dec_eq(v___x_136_, v___x_141_);
if (v___x_142_ == 0)
{
uint32_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 10;
v___x_144_ = lean_uint32_dec_eq(v___x_136_, v___x_143_);
if (v___x_144_ == 0)
{
lean_dec(v___x_133_);
return v_j_130_;
}
else
{
lean_dec(v_j_130_);
v_j_130_ = v___x_133_;
goto _start;
}
}
else
{
lean_dec(v_j_130_);
v_j_130_ = v___x_133_;
goto _start;
}
}
else
{
lean_dec(v_j_130_);
v_j_130_ = v___x_133_;
goto _start;
}
}
else
{
lean_dec(v_j_130_);
v_j_130_ = v___x_133_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipWhitespaceBack___boxed(lean_object* v_s_153_, lean_object* v_start_154_, lean_object* v_j_155_){
_start:
{
lean_object* v_res_156_; 
v_res_156_ = l_Std_Http_Internal_Bytes_skipWhitespaceBack(v_s_153_, v_start_154_, v_j_155_);
lean_dec(v_start_154_);
lean_dec_ref(v_s_153_);
return v_res_156_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findByte(lean_object* v_s_157_, uint8_t v_b_158_, lean_object* v_i_159_){
_start:
{
lean_object* v___x_160_; uint8_t v___x_161_; 
v___x_160_ = lean_string_utf8_byte_size(v_s_157_);
v___x_161_ = lean_nat_dec_lt(v_i_159_, v___x_160_);
if (v___x_161_ == 0)
{
lean_dec(v_i_159_);
return v___x_160_;
}
else
{
uint8_t v___x_162_; uint8_t v___x_163_; 
lean_inc(v_i_159_);
v___x_162_ = lean_string_get_byte_fast(v_s_157_, v_i_159_);
v___x_163_ = lean_uint8_dec_eq(v___x_162_, v_b_158_);
if (v___x_163_ == 0)
{
lean_object* v___x_164_; lean_object* v___x_165_; 
v___x_164_ = lean_unsigned_to_nat(1u);
v___x_165_ = lean_nat_add(v_i_159_, v___x_164_);
lean_dec(v_i_159_);
v_i_159_ = v___x_165_;
goto _start;
}
else
{
return v_i_159_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findByte___boxed(lean_object* v_s_167_, lean_object* v_b_168_, lean_object* v_i_169_){
_start:
{
uint8_t v_b_boxed_170_; lean_object* v_res_171_; 
v_b_boxed_170_ = lean_unbox(v_b_168_);
v_res_171_ = l_Std_Http_Internal_Bytes_findByte(v_s_167_, v_b_boxed_170_, v_i_169_);
lean_dec_ref(v_s_167_);
return v_res_171_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween(lean_object* v_p_172_, lean_object* v_s_173_, lean_object* v_i_174_, lean_object* v_j_175_){
_start:
{
uint8_t v___y_177_; uint8_t v___x_185_; 
v___x_185_ = lean_nat_dec_lt(v_i_174_, v_j_175_);
if (v___x_185_ == 0)
{
uint8_t v___x_186_; 
lean_dec(v_i_174_);
lean_dec_ref(v_p_172_);
v___x_186_ = 1;
return v___x_186_;
}
else
{
lean_object* v___x_187_; uint8_t v___x_188_; 
v___x_187_ = lean_string_utf8_byte_size(v_s_173_);
v___x_188_ = lean_nat_dec_lt(v_i_174_, v___x_187_);
if (v___x_188_ == 0)
{
uint8_t v___x_189_; 
v___x_189_ = 0;
v___y_177_ = v___x_189_;
goto v___jp_176_;
}
else
{
uint8_t v___x_190_; 
lean_inc(v_i_174_);
v___x_190_ = lean_string_get_byte_fast(v_s_173_, v_i_174_);
v___y_177_ = v___x_190_;
goto v___jp_176_;
}
}
v___jp_176_:
{
lean_object* v___x_178_; lean_object* v___x_179_; uint8_t v___x_180_; 
v___x_178_ = lean_box(v___y_177_);
lean_inc_ref(v_p_172_);
v___x_179_ = lean_apply_1(v_p_172_, v___x_178_);
v___x_180_ = lean_unbox(v___x_179_);
if (v___x_180_ == 0)
{
uint8_t v___x_181_; 
lean_dec(v_i_174_);
lean_dec_ref(v_p_172_);
v___x_181_ = lean_unbox(v___x_179_);
return v___x_181_;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; 
v___x_182_ = lean_unsigned_to_nat(1u);
v___x_183_ = lean_nat_add(v_i_174_, v___x_182_);
lean_dec(v_i_174_);
v_i_174_ = v___x_183_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___boxed(lean_object* v_p_191_, lean_object* v_s_192_, lean_object* v_i_193_, lean_object* v_j_194_){
_start:
{
uint8_t v_res_195_; lean_object* v_r_196_; 
v_res_195_ = l_Std_Http_Internal_Bytes_allBetween(v_p_191_, v_s_192_, v_i_193_, v_j_194_);
lean_dec(v_j_194_);
lean_dec_ref(v_s_192_);
v_r_196_ = lean_box(v_res_195_);
return v_r_196_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipZeros(lean_object* v_s_197_, lean_object* v_i_198_, lean_object* v_stop_199_){
_start:
{
uint8_t v___y_201_; uint8_t v___x_207_; 
v___x_207_ = lean_nat_dec_lt(v_i_198_, v_stop_199_);
if (v___x_207_ == 0)
{
return v_i_198_;
}
else
{
lean_object* v___x_208_; uint8_t v___x_209_; 
v___x_208_ = lean_string_utf8_byte_size(v_s_197_);
v___x_209_ = lean_nat_dec_lt(v_i_198_, v___x_208_);
if (v___x_209_ == 0)
{
uint8_t v___x_210_; 
v___x_210_ = 0;
v___y_201_ = v___x_210_;
goto v___jp_200_;
}
else
{
uint8_t v___x_211_; 
lean_inc(v_i_198_);
v___x_211_ = lean_string_get_byte_fast(v_s_197_, v_i_198_);
v___y_201_ = v___x_211_;
goto v___jp_200_;
}
}
v___jp_200_:
{
uint8_t v___x_202_; uint8_t v___x_203_; 
v___x_202_ = 48;
v___x_203_ = lean_uint8_dec_eq(v___y_201_, v___x_202_);
if (v___x_203_ == 0)
{
return v_i_198_;
}
else
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = lean_unsigned_to_nat(1u);
v___x_205_ = lean_nat_add(v_i_198_, v___x_204_);
lean_dec(v_i_198_);
v_i_198_ = v___x_205_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_skipZeros___boxed(lean_object* v_s_212_, lean_object* v_i_213_, lean_object* v_stop_214_){
_start:
{
lean_object* v_res_215_; 
v_res_215_ = l_Std_Http_Internal_Bytes_skipZeros(v_s_212_, v_i_213_, v_stop_214_);
lean_dec(v_stop_214_);
lean_dec_ref(v_s_212_);
return v_res_215_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findLastByte(lean_object* v_s_216_, uint8_t v_b_217_, lean_object* v_start_218_, lean_object* v_j_219_){
_start:
{
uint8_t v___x_220_; 
v___x_220_ = lean_nat_dec_lt(v_start_218_, v_j_219_);
if (v___x_220_ == 0)
{
lean_dec(v_j_219_);
lean_inc(v_start_218_);
return v_start_218_;
}
else
{
lean_object* v___x_221_; lean_object* v___x_222_; uint8_t v___y_224_; lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_221_ = lean_unsigned_to_nat(1u);
v___x_222_ = lean_nat_sub(v_j_219_, v___x_221_);
v___x_227_ = lean_string_utf8_byte_size(v_s_216_);
v___x_228_ = lean_nat_dec_lt(v___x_222_, v___x_227_);
if (v___x_228_ == 0)
{
uint8_t v___x_229_; 
v___x_229_ = 0;
v___y_224_ = v___x_229_;
goto v___jp_223_;
}
else
{
uint8_t v___x_230_; 
lean_inc(v___x_222_);
v___x_230_ = lean_string_get_byte_fast(v_s_216_, v___x_222_);
v___y_224_ = v___x_230_;
goto v___jp_223_;
}
v___jp_223_:
{
uint8_t v___x_225_; 
v___x_225_ = lean_uint8_dec_eq(v___y_224_, v_b_217_);
if (v___x_225_ == 0)
{
lean_dec(v_j_219_);
v_j_219_ = v___x_222_;
goto _start;
}
else
{
lean_dec(v___x_222_);
return v_j_219_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_findLastByte___boxed(lean_object* v_s_231_, lean_object* v_b_232_, lean_object* v_start_233_, lean_object* v_j_234_){
_start:
{
uint8_t v_b_boxed_235_; lean_object* v_res_236_; 
v_b_boxed_235_ = lean_unbox(v_b_232_);
v_res_236_ = l_Std_Http_Internal_Bytes_findLastByte(v_s_231_, v_b_boxed_235_, v_start_233_, v_j_234_);
lean_dec(v_start_233_);
lean_dec_ref(v_s_231_);
return v_res_236_;
}
}
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Std_Http_Internal_Char(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Data_Headers_Bytes(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Data_Headers_Bytes(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Std_Http_Internal_Char(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Data_Headers_Bytes(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Data_Headers_Bytes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Data_Headers_Bytes(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Data_Headers_Bytes(builtin);
}
#ifdef __cplusplus
}
#endif
