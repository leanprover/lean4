// Lean compiler output
// Module: Std.Http.Protocol.H1.Host
// Imports: public import Std.Http.Data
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
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_get_byte_fast(lean_object*, lean_object*);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_uint8_sub(uint8_t, uint8_t);
lean_object* lean_uint8_to_nat(uint8_t);
lean_object* l_Std_Http_Internal_Bytes_skipZeros(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Std_Http_Internal_Bytes_findByte(lean_object*, uint8_t, lean_object*);
lean_object* l_Std_Http_Header_Host_parse(lean_object*);
lean_object* l_Std_Http_Internal_Bytes_findLastByte(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isLabel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isLabel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_allLabels(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_allLabels___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort_digitsValue(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort_digitsValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Protocol_H1_Host_isValid_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Protocol_H1_Host_isValid_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Host_isValid(lean_object*);
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Host_isValid___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isLabel(lean_object* v_s_1_, lean_object* v_i_2_, lean_object* v_j_3_){
_start:
{
uint8_t v___x_4_; 
v___x_4_ = lean_nat_dec_lt(v_i_2_, v_j_3_);
if (v___x_4_ == 0)
{
lean_dec(v_i_2_);
return v___x_4_;
}
else
{
lean_object* v___x_5_; lean_object* v___x_6_; uint8_t v___x_7_; uint8_t v___y_9_; uint8_t v___y_10_; uint8_t v___y_11_; uint8_t v___y_14_; 
v___x_5_ = lean_nat_sub(v_j_3_, v_i_2_);
v___x_6_ = lean_unsigned_to_nat(63u);
v___x_7_ = lean_nat_dec_le(v___x_5_, v___x_6_);
lean_dec(v___x_5_);
if (v___x_7_ == 0)
{
lean_dec(v_i_2_);
return v___x_7_;
}
else
{
lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_24_ = lean_string_utf8_byte_size(v_s_1_);
v___x_25_ = lean_nat_dec_lt(v_i_2_, v___x_24_);
if (v___x_25_ == 0)
{
uint8_t v___x_26_; 
lean_dec(v_i_2_);
v___x_26_ = 0;
v___y_14_ = v___x_26_;
goto v___jp_13_;
}
else
{
uint8_t v___x_27_; 
v___x_27_ = lean_string_get_byte_fast(v_s_1_, v_i_2_);
v___y_14_ = v___x_27_;
goto v___jp_13_;
}
}
v___jp_8_:
{
uint8_t v___x_12_; 
v___x_12_ = lean_uint8_dec_eq(v___y_11_, v___y_10_);
if (v___x_12_ == 0)
{
return v___x_7_;
}
else
{
return v___y_9_;
}
}
v___jp_13_:
{
uint8_t v___x_15_; uint8_t v___x_16_; 
v___x_15_ = 45;
v___x_16_ = lean_uint8_dec_eq(v___y_14_, v___x_15_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_17_ = lean_unsigned_to_nat(1u);
v___x_18_ = lean_nat_sub(v_j_3_, v___x_17_);
v___x_19_ = lean_string_utf8_byte_size(v_s_1_);
v___x_20_ = lean_nat_dec_lt(v___x_18_, v___x_19_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; 
lean_dec(v___x_18_);
v___x_21_ = 0;
v___y_9_ = v___x_16_;
v___y_10_ = v___x_15_;
v___y_11_ = v___x_21_;
goto v___jp_8_;
}
else
{
uint8_t v___x_22_; 
v___x_22_ = lean_string_get_byte_fast(v_s_1_, v___x_18_);
v___y_9_ = v___x_16_;
v___y_10_ = v___x_15_;
v___y_11_ = v___x_22_;
goto v___jp_8_;
}
}
else
{
uint8_t v___x_23_; 
v___x_23_ = 0;
return v___x_23_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isLabel___boxed(lean_object* v_s_28_, lean_object* v_i_29_, lean_object* v_j_30_){
_start:
{
uint8_t v_res_31_; lean_object* v_r_32_; 
v_res_31_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isLabel(v_s_28_, v_i_29_, v_j_30_);
lean_dec(v_j_30_);
lean_dec_ref(v_s_28_);
v_r_32_ = lean_box(v_res_31_);
return v_r_32_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_allLabels(lean_object* v_s_33_, lean_object* v_i_34_, lean_object* v_stop_35_){
_start:
{
lean_object* v___y_37_; uint8_t v___x_44_; lean_object* v___x_45_; uint8_t v___x_46_; 
v___x_44_ = 46;
lean_inc(v_i_34_);
v___x_45_ = l_Std_Http_Internal_Bytes_findByte(v_s_33_, v___x_44_, v_i_34_);
v___x_46_ = lean_nat_dec_le(v___x_45_, v_stop_35_);
if (v___x_46_ == 0)
{
lean_dec(v___x_45_);
lean_inc(v_stop_35_);
v___y_37_ = v_stop_35_;
goto v___jp_36_;
}
else
{
v___y_37_ = v___x_45_;
goto v___jp_36_;
}
v___jp_36_:
{
uint8_t v___x_38_; 
v___x_38_ = lean_nat_dec_lt(v_i_34_, v___y_37_);
if (v___x_38_ == 0)
{
lean_dec(v___y_37_);
lean_dec(v_stop_35_);
lean_dec(v_i_34_);
return v___x_38_;
}
else
{
uint8_t v___x_39_; 
v___x_39_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isLabel(v_s_33_, v_i_34_, v___y_37_);
if (v___x_39_ == 0)
{
lean_dec(v___y_37_);
lean_dec(v_stop_35_);
return v___x_39_;
}
else
{
uint8_t v___x_40_; 
v___x_40_ = lean_nat_dec_lt(v___y_37_, v_stop_35_);
if (v___x_40_ == 0)
{
lean_dec(v___y_37_);
lean_dec(v_stop_35_);
return v___x_39_;
}
else
{
lean_object* v___x_41_; lean_object* v___x_42_; 
v___x_41_ = lean_unsigned_to_nat(1u);
v___x_42_ = lean_nat_add(v___y_37_, v___x_41_);
lean_dec(v___y_37_);
v_i_34_ = v___x_42_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_allLabels___boxed(lean_object* v_s_47_, lean_object* v_i_48_, lean_object* v_stop_49_){
_start:
{
uint8_t v_res_50_; lean_object* v_r_51_; 
v_res_50_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_allLabels(v_s_47_, v_i_48_, v_stop_49_);
lean_dec_ref(v_s_47_);
v_r_51_ = lean_box(v_res_50_);
return v_r_51_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0_spec__0(lean_object* v_s_52_, lean_object* v_i_53_, lean_object* v_j_54_){
_start:
{
uint8_t v___y_60_; uint8_t v___y_66_; uint8_t v___y_72_; uint8_t v___x_77_; 
v___x_77_ = lean_nat_dec_lt(v_i_53_, v_j_54_);
if (v___x_77_ == 0)
{
uint8_t v___x_78_; 
lean_dec(v_i_53_);
v___x_78_ = 1;
return v___x_78_;
}
else
{
lean_object* v___x_79_; uint8_t v___x_80_; 
v___x_79_ = lean_string_utf8_byte_size(v_s_52_);
v___x_80_ = lean_nat_dec_lt(v_i_53_, v___x_79_);
if (v___x_80_ == 0)
{
uint8_t v___x_81_; 
v___x_81_ = 0;
v___y_72_ = v___x_81_;
goto v___jp_71_;
}
else
{
uint8_t v___x_82_; 
lean_inc(v_i_53_);
v___x_82_ = lean_string_get_byte_fast(v_s_52_, v_i_53_);
v___y_72_ = v___x_82_;
goto v___jp_71_;
}
}
v___jp_55_:
{
lean_object* v___x_56_; lean_object* v___x_57_; 
v___x_56_ = lean_unsigned_to_nat(1u);
v___x_57_ = lean_nat_add(v_i_53_, v___x_56_);
lean_dec(v_i_53_);
v_i_53_ = v___x_57_;
goto _start;
}
v___jp_59_:
{
uint8_t v___x_61_; uint8_t v___x_62_; 
v___x_61_ = 65;
v___x_62_ = lean_uint8_dec_le(v___x_61_, v___y_60_);
if (v___x_62_ == 0)
{
lean_dec(v_i_53_);
return v___x_62_;
}
else
{
uint8_t v___x_63_; uint8_t v___x_64_; 
v___x_63_ = 70;
v___x_64_ = lean_uint8_dec_le(v___y_60_, v___x_63_);
if (v___x_64_ == 0)
{
lean_dec(v_i_53_);
return v___x_64_;
}
else
{
goto v___jp_55_;
}
}
}
v___jp_65_:
{
uint8_t v___x_67_; uint8_t v___x_68_; 
v___x_67_ = 97;
v___x_68_ = lean_uint8_dec_le(v___x_67_, v___y_66_);
if (v___x_68_ == 0)
{
v___y_60_ = v___y_66_;
goto v___jp_59_;
}
else
{
uint8_t v___x_69_; uint8_t v___x_70_; 
v___x_69_ = 102;
v___x_70_ = lean_uint8_dec_le(v___y_66_, v___x_69_);
if (v___x_70_ == 0)
{
v___y_60_ = v___y_66_;
goto v___jp_59_;
}
else
{
goto v___jp_55_;
}
}
}
v___jp_71_:
{
uint8_t v___x_73_; uint8_t v___x_74_; 
v___x_73_ = 48;
v___x_74_ = lean_uint8_dec_le(v___x_73_, v___y_72_);
if (v___x_74_ == 0)
{
v___y_66_ = v___y_72_;
goto v___jp_65_;
}
else
{
uint8_t v___x_75_; uint8_t v___x_76_; 
v___x_75_ = 57;
v___x_76_ = lean_uint8_dec_le(v___y_72_, v___x_75_);
if (v___x_76_ == 0)
{
v___y_66_ = v___y_72_;
goto v___jp_65_;
}
else
{
goto v___jp_55_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0_spec__0___boxed(lean_object* v_s_83_, lean_object* v_i_84_, lean_object* v_j_85_){
_start:
{
uint8_t v_res_86_; lean_object* v_r_87_; 
v_res_86_ = l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0_spec__0(v_s_83_, v_i_84_, v_j_85_);
lean_dec(v_j_85_);
lean_dec_ref(v_s_83_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0(lean_object* v_s_88_, lean_object* v_i_89_, lean_object* v_j_90_){
_start:
{
uint8_t v___y_96_; uint8_t v___y_102_; uint8_t v___y_108_; uint8_t v___x_113_; 
v___x_113_ = lean_nat_dec_lt(v_i_89_, v_j_90_);
if (v___x_113_ == 0)
{
uint8_t v___x_114_; 
lean_dec(v_i_89_);
v___x_114_ = 1;
return v___x_114_;
}
else
{
lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_115_ = lean_string_utf8_byte_size(v_s_88_);
v___x_116_ = lean_nat_dec_lt(v_i_89_, v___x_115_);
if (v___x_116_ == 0)
{
uint8_t v___x_117_; 
v___x_117_ = 0;
v___y_108_ = v___x_117_;
goto v___jp_107_;
}
else
{
uint8_t v___x_118_; 
lean_inc(v_i_89_);
v___x_118_ = lean_string_get_byte_fast(v_s_88_, v_i_89_);
v___y_108_ = v___x_118_;
goto v___jp_107_;
}
}
v___jp_91_:
{
lean_object* v___x_92_; lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_92_ = lean_unsigned_to_nat(1u);
v___x_93_ = lean_nat_add(v_i_89_, v___x_92_);
lean_dec(v_i_89_);
v___x_94_ = l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0_spec__0(v_s_88_, v___x_93_, v_j_90_);
return v___x_94_;
}
v___jp_95_:
{
uint8_t v___x_97_; uint8_t v___x_98_; 
v___x_97_ = 65;
v___x_98_ = lean_uint8_dec_le(v___x_97_, v___y_96_);
if (v___x_98_ == 0)
{
lean_dec(v_i_89_);
return v___x_98_;
}
else
{
uint8_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 70;
v___x_100_ = lean_uint8_dec_le(v___y_96_, v___x_99_);
if (v___x_100_ == 0)
{
lean_dec(v_i_89_);
return v___x_100_;
}
else
{
goto v___jp_91_;
}
}
}
v___jp_101_:
{
uint8_t v___x_103_; uint8_t v___x_104_; 
v___x_103_ = 97;
v___x_104_ = lean_uint8_dec_le(v___x_103_, v___y_102_);
if (v___x_104_ == 0)
{
v___y_96_ = v___y_102_;
goto v___jp_95_;
}
else
{
uint8_t v___x_105_; uint8_t v___x_106_; 
v___x_105_ = 102;
v___x_106_ = lean_uint8_dec_le(v___y_102_, v___x_105_);
if (v___x_106_ == 0)
{
v___y_96_ = v___y_102_;
goto v___jp_95_;
}
else
{
goto v___jp_91_;
}
}
}
v___jp_107_:
{
uint8_t v___x_109_; uint8_t v___x_110_; 
v___x_109_ = 48;
v___x_110_ = lean_uint8_dec_le(v___x_109_, v___y_108_);
if (v___x_110_ == 0)
{
v___y_102_ = v___y_108_;
goto v___jp_101_;
}
else
{
uint8_t v___x_111_; uint8_t v___x_112_; 
v___x_111_ = 57;
v___x_112_ = lean_uint8_dec_le(v___y_108_, v___x_111_);
if (v___x_112_ == 0)
{
v___y_102_ = v___y_108_;
goto v___jp_101_;
}
else
{
goto v___jp_91_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0___boxed(lean_object* v_s_119_, lean_object* v_i_120_, lean_object* v_j_121_){
_start:
{
uint8_t v_res_122_; lean_object* v_r_123_; 
v_res_122_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0(v_s_119_, v_i_120_, v_j_121_);
lean_dec(v_j_121_);
lean_dec_ref(v_s_119_);
v_r_123_ = lean_box(v_res_122_);
return v_r_123_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1(lean_object* v_s_124_, lean_object* v_i_125_, lean_object* v_j_126_){
_start:
{
uint8_t v___y_128_; uint8_t v___x_136_; 
v___x_136_ = lean_nat_dec_lt(v_i_125_, v_j_126_);
if (v___x_136_ == 0)
{
uint8_t v___x_137_; 
lean_dec(v_i_125_);
v___x_137_ = 1;
return v___x_137_;
}
else
{
lean_object* v___x_138_; uint8_t v___x_139_; 
v___x_138_ = lean_string_utf8_byte_size(v_s_124_);
v___x_139_ = lean_nat_dec_lt(v_i_125_, v___x_138_);
if (v___x_139_ == 0)
{
uint8_t v___x_140_; 
v___x_140_ = 0;
v___y_128_ = v___x_140_;
goto v___jp_127_;
}
else
{
uint8_t v___x_141_; 
lean_inc(v_i_125_);
v___x_141_ = lean_string_get_byte_fast(v_s_124_, v_i_125_);
v___y_128_ = v___x_141_;
goto v___jp_127_;
}
}
v___jp_127_:
{
uint8_t v___x_129_; uint8_t v___x_130_; 
v___x_129_ = 48;
v___x_130_ = lean_uint8_dec_le(v___x_129_, v___y_128_);
if (v___x_130_ == 0)
{
lean_dec(v_i_125_);
return v___x_130_;
}
else
{
uint8_t v___x_131_; uint8_t v___x_132_; 
v___x_131_ = 57;
v___x_132_ = lean_uint8_dec_le(v___y_128_, v___x_131_);
if (v___x_132_ == 0)
{
lean_dec(v_i_125_);
return v___x_132_;
}
else
{
lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_133_ = lean_unsigned_to_nat(1u);
v___x_134_ = lean_nat_add(v_i_125_, v___x_133_);
lean_dec(v_i_125_);
v_i_125_ = v___x_134_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1___boxed(lean_object* v_s_142_, lean_object* v_i_143_, lean_object* v_j_144_){
_start:
{
uint8_t v_res_145_; lean_object* v_r_146_; 
v_res_145_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1(v_s_142_, v_i_143_, v_j_144_);
lean_dec(v_j_144_);
lean_dec_ref(v_s_142_);
v_r_146_ = lean_box(v_res_145_);
return v_r_146_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel(lean_object* v_s_147_, lean_object* v_i_148_, lean_object* v_j_149_){
_start:
{
uint8_t v___y_155_; uint8_t v___y_159_; uint8_t v___y_169_; uint8_t v___x_186_; 
v___x_186_ = lean_nat_dec_lt(v_i_148_, v_j_149_);
if (v___x_186_ == 0)
{
goto v___jp_178_;
}
else
{
uint8_t v___x_187_; 
lean_inc(v_i_148_);
v___x_187_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1(v_s_147_, v_i_148_, v_j_149_);
if (v___x_187_ == 0)
{
goto v___jp_178_;
}
else
{
lean_dec(v_i_148_);
return v___x_187_;
}
}
v___jp_150_:
{
lean_object* v___x_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v___x_151_ = lean_unsigned_to_nat(2u);
v___x_152_ = lean_nat_add(v_i_148_, v___x_151_);
lean_dec(v_i_148_);
v___x_153_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__0(v_s_147_, v___x_152_, v_j_149_);
return v___x_153_;
}
v___jp_154_:
{
uint8_t v___x_156_; uint8_t v___x_157_; 
v___x_156_ = 88;
v___x_157_ = lean_uint8_dec_eq(v___y_155_, v___x_156_);
if (v___x_157_ == 0)
{
lean_dec(v_i_148_);
return v___x_157_;
}
else
{
goto v___jp_150_;
}
}
v___jp_158_:
{
uint8_t v___x_160_; uint8_t v___x_161_; 
v___x_160_ = 120;
v___x_161_ = lean_uint8_dec_eq(v___y_159_, v___x_160_);
if (v___x_161_ == 0)
{
lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_162_ = lean_unsigned_to_nat(1u);
v___x_163_ = lean_nat_add(v_i_148_, v___x_162_);
v___x_164_ = lean_string_utf8_byte_size(v_s_147_);
v___x_165_ = lean_nat_dec_lt(v___x_163_, v___x_164_);
if (v___x_165_ == 0)
{
uint8_t v___x_166_; 
lean_dec(v___x_163_);
v___x_166_ = 0;
v___y_155_ = v___x_166_;
goto v___jp_154_;
}
else
{
uint8_t v___x_167_; 
v___x_167_ = lean_string_get_byte_fast(v_s_147_, v___x_163_);
v___y_155_ = v___x_167_;
goto v___jp_154_;
}
}
else
{
goto v___jp_150_;
}
}
v___jp_168_:
{
uint8_t v___x_170_; uint8_t v___x_171_; 
v___x_170_ = 48;
v___x_171_ = lean_uint8_dec_eq(v___y_169_, v___x_170_);
if (v___x_171_ == 0)
{
lean_dec(v_i_148_);
return v___x_171_;
}
else
{
lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v___x_172_ = lean_unsigned_to_nat(1u);
v___x_173_ = lean_nat_add(v_i_148_, v___x_172_);
v___x_174_ = lean_string_utf8_byte_size(v_s_147_);
v___x_175_ = lean_nat_dec_lt(v___x_173_, v___x_174_);
if (v___x_175_ == 0)
{
uint8_t v___x_176_; 
lean_dec(v___x_173_);
v___x_176_ = 0;
v___y_159_ = v___x_176_;
goto v___jp_158_;
}
else
{
uint8_t v___x_177_; 
v___x_177_ = lean_string_get_byte_fast(v_s_147_, v___x_173_);
v___y_159_ = v___x_177_;
goto v___jp_158_;
}
}
}
v___jp_178_:
{
lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v___x_179_ = lean_unsigned_to_nat(2u);
v___x_180_ = lean_nat_add(v_i_148_, v___x_179_);
v___x_181_ = lean_nat_dec_le(v___x_180_, v_j_149_);
lean_dec(v___x_180_);
if (v___x_181_ == 0)
{
lean_dec(v_i_148_);
return v___x_181_;
}
else
{
lean_object* v___x_182_; uint8_t v___x_183_; 
v___x_182_ = lean_string_utf8_byte_size(v_s_147_);
v___x_183_ = lean_nat_dec_lt(v_i_148_, v___x_182_);
if (v___x_183_ == 0)
{
uint8_t v___x_184_; 
v___x_184_ = 0;
v___y_169_ = v___x_184_;
goto v___jp_168_;
}
else
{
uint8_t v___x_185_; 
lean_inc(v_i_148_);
v___x_185_ = lean_string_get_byte_fast(v_s_147_, v_i_148_);
v___y_169_ = v___x_185_;
goto v___jp_168_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel___boxed(lean_object* v_s_188_, lean_object* v_i_189_, lean_object* v_j_190_){
_start:
{
uint8_t v_res_191_; lean_object* v_r_192_; 
v_res_191_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel(v_s_188_, v_i_189_, v_j_190_);
lean_dec(v_j_190_);
lean_dec_ref(v_s_188_);
v_r_192_ = lean_box(v_res_191_);
return v_r_192_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort_digitsValue(lean_object* v_s_193_, lean_object* v_i_194_, lean_object* v_n_195_, lean_object* v_acc_196_){
_start:
{
uint8_t v___x_197_; 
v___x_197_ = lean_nat_dec_lt(v_i_194_, v_n_195_);
if (v___x_197_ == 0)
{
lean_dec(v_i_194_);
return v_acc_196_;
}
else
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; uint8_t v___y_203_; lean_object* v___x_209_; uint8_t v___x_210_; 
v___x_198_ = lean_unsigned_to_nat(1u);
v___x_199_ = lean_nat_add(v_i_194_, v___x_198_);
v___x_200_ = lean_unsigned_to_nat(10u);
v___x_201_ = lean_nat_mul(v_acc_196_, v___x_200_);
lean_dec(v_acc_196_);
v___x_209_ = lean_string_utf8_byte_size(v_s_193_);
v___x_210_ = lean_nat_dec_lt(v_i_194_, v___x_209_);
if (v___x_210_ == 0)
{
uint8_t v___x_211_; 
lean_dec(v_i_194_);
v___x_211_ = 0;
v___y_203_ = v___x_211_;
goto v___jp_202_;
}
else
{
uint8_t v___x_212_; 
v___x_212_ = lean_string_get_byte_fast(v_s_193_, v_i_194_);
v___y_203_ = v___x_212_;
goto v___jp_202_;
}
v___jp_202_:
{
uint8_t v___x_204_; uint8_t v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; 
v___x_204_ = 48;
v___x_205_ = lean_uint8_sub(v___y_203_, v___x_204_);
v___x_206_ = lean_uint8_to_nat(v___x_205_);
v___x_207_ = lean_nat_add(v___x_201_, v___x_206_);
lean_dec(v___x_201_);
v_i_194_ = v___x_199_;
v_acc_196_ = v___x_207_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort_digitsValue___boxed(lean_object* v_s_213_, lean_object* v_i_214_, lean_object* v_n_215_, lean_object* v_acc_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort_digitsValue(v_s_213_, v_i_214_, v_n_215_, v_acc_216_);
lean_dec(v_n_215_);
lean_dec_ref(v_s_213_);
return v_res_217_;
}
}
LEAN_EXPORT uint8_t l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort(lean_object* v_s_218_, lean_object* v_i_219_){
_start:
{
lean_object* v_n_220_; uint8_t v___x_221_; 
v_n_220_ = lean_string_utf8_byte_size(v_s_218_);
lean_inc(v_i_219_);
v___x_221_ = l_Std_Http_Internal_Bytes_allBetween___at___00__private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel_spec__1(v_s_218_, v_i_219_, v_n_220_);
if (v___x_221_ == 0)
{
lean_dec(v_i_219_);
return v___x_221_;
}
else
{
lean_object* v_start_222_; lean_object* v___x_223_; lean_object* v___x_224_; uint8_t v___x_225_; 
v_start_222_ = l_Std_Http_Internal_Bytes_skipZeros(v_s_218_, v_i_219_, v_n_220_);
v___x_223_ = lean_nat_sub(v_n_220_, v_start_222_);
v___x_224_ = lean_unsigned_to_nat(5u);
v___x_225_ = lean_nat_dec_le(v___x_223_, v___x_224_);
lean_dec(v___x_223_);
if (v___x_225_ == 0)
{
lean_dec(v_start_222_);
return v___x_225_;
}
else
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; uint8_t v___x_229_; 
v___x_226_ = lean_unsigned_to_nat(0u);
v___x_227_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort_digitsValue(v_s_218_, v_start_222_, v_n_220_, v___x_226_);
v___x_228_ = lean_unsigned_to_nat(65535u);
v___x_229_ = lean_nat_dec_le(v___x_227_, v___x_228_);
lean_dec(v___x_227_);
return v___x_229_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort___boxed(lean_object* v_s_230_, lean_object* v_i_231_){
_start:
{
uint8_t v_res_232_; lean_object* v_r_233_; 
v_res_232_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort(v_s_230_, v_i_231_);
lean_dec_ref(v_s_230_);
v_r_233_ = lean_box(v_res_232_);
return v_r_233_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Protocol_H1_Host_isValid_spec__0(lean_object* v_s_234_, lean_object* v_i_235_, lean_object* v_j_236_){
_start:
{
uint8_t v___y_242_; uint8_t v___y_250_; uint8_t v___y_256_; uint8_t v___y_262_; uint8_t v___x_267_; 
v___x_267_ = lean_nat_dec_lt(v_i_235_, v_j_236_);
if (v___x_267_ == 0)
{
uint8_t v___x_268_; 
lean_dec(v_i_235_);
v___x_268_ = 1;
return v___x_268_;
}
else
{
lean_object* v___x_269_; uint8_t v___x_270_; 
v___x_269_ = lean_string_utf8_byte_size(v_s_234_);
v___x_270_ = lean_nat_dec_lt(v_i_235_, v___x_269_);
if (v___x_270_ == 0)
{
uint8_t v___x_271_; 
v___x_271_ = 0;
v___y_262_ = v___x_271_;
goto v___jp_261_;
}
else
{
uint8_t v___x_272_; 
lean_inc(v_i_235_);
v___x_272_ = lean_string_get_byte_fast(v_s_234_, v_i_235_);
v___y_262_ = v___x_272_;
goto v___jp_261_;
}
}
v___jp_237_:
{
lean_object* v___x_238_; lean_object* v___x_239_; 
v___x_238_ = lean_unsigned_to_nat(1u);
v___x_239_ = lean_nat_add(v_i_235_, v___x_238_);
lean_dec(v_i_235_);
v_i_235_ = v___x_239_;
goto _start;
}
v___jp_241_:
{
uint8_t v___x_243_; uint8_t v___x_244_; 
v___x_243_ = 45;
v___x_244_ = lean_uint8_dec_eq(v___y_242_, v___x_243_);
if (v___x_244_ == 0)
{
uint8_t v___x_245_; uint8_t v___x_246_; 
v___x_245_ = 95;
v___x_246_ = lean_uint8_dec_eq(v___y_242_, v___x_245_);
if (v___x_246_ == 0)
{
uint8_t v___x_247_; uint8_t v___x_248_; 
v___x_247_ = 46;
v___x_248_ = lean_uint8_dec_eq(v___y_242_, v___x_247_);
if (v___x_248_ == 0)
{
lean_dec(v_i_235_);
return v___x_248_;
}
else
{
goto v___jp_237_;
}
}
else
{
goto v___jp_237_;
}
}
else
{
goto v___jp_237_;
}
}
v___jp_249_:
{
uint8_t v___x_251_; uint8_t v___x_252_; 
v___x_251_ = 48;
v___x_252_ = lean_uint8_dec_le(v___x_251_, v___y_250_);
if (v___x_252_ == 0)
{
v___y_242_ = v___y_250_;
goto v___jp_241_;
}
else
{
uint8_t v___x_253_; uint8_t v___x_254_; 
v___x_253_ = 57;
v___x_254_ = lean_uint8_dec_le(v___y_250_, v___x_253_);
if (v___x_254_ == 0)
{
v___y_242_ = v___y_250_;
goto v___jp_241_;
}
else
{
goto v___jp_237_;
}
}
}
v___jp_255_:
{
uint8_t v___x_257_; uint8_t v___x_258_; 
v___x_257_ = 65;
v___x_258_ = lean_uint8_dec_le(v___x_257_, v___y_256_);
if (v___x_258_ == 0)
{
v___y_250_ = v___y_256_;
goto v___jp_249_;
}
else
{
uint8_t v___x_259_; uint8_t v___x_260_; 
v___x_259_ = 90;
v___x_260_ = lean_uint8_dec_le(v___y_256_, v___x_259_);
if (v___x_260_ == 0)
{
v___y_250_ = v___y_256_;
goto v___jp_249_;
}
else
{
goto v___jp_237_;
}
}
}
v___jp_261_:
{
uint8_t v___x_263_; uint8_t v___x_264_; 
v___x_263_ = 97;
v___x_264_ = lean_uint8_dec_le(v___x_263_, v___y_262_);
if (v___x_264_ == 0)
{
v___y_256_ = v___y_262_;
goto v___jp_255_;
}
else
{
uint8_t v___x_265_; uint8_t v___x_266_; 
v___x_265_ = 122;
v___x_266_ = lean_uint8_dec_le(v___y_262_, v___x_265_);
if (v___x_266_ == 0)
{
v___y_256_ = v___y_262_;
goto v___jp_255_;
}
else
{
goto v___jp_237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Protocol_H1_Host_isValid_spec__0___boxed(lean_object* v_s_273_, lean_object* v_i_274_, lean_object* v_j_275_){
_start:
{
uint8_t v_res_276_; lean_object* v_r_277_; 
v_res_276_ = l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Protocol_H1_Host_isValid_spec__0(v_s_273_, v_i_274_, v_j_275_);
lean_dec(v_j_275_);
lean_dec_ref(v_s_273_);
v_r_277_ = lean_box(v_res_276_);
return v_r_277_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Protocol_H1_Host_isValid(lean_object* v_v_278_){
_start:
{
uint8_t v___y_280_; lean_object* v___x_283_; uint8_t v___y_285_; lean_object* v___y_286_; lean_object* v___y_287_; lean_object* v___y_288_; lean_object* v___y_300_; lean_object* v___y_301_; lean_object* v___y_302_; uint8_t v___y_303_; lean_object* v___y_307_; lean_object* v___y_316_; uint8_t v___y_317_; uint8_t v___y_323_; lean_object* v___x_330_; uint8_t v___x_331_; 
v___x_283_ = lean_unsigned_to_nat(0u);
v___x_330_ = lean_string_utf8_byte_size(v_v_278_);
v___x_331_ = lean_nat_dec_lt(v___x_283_, v___x_330_);
if (v___x_331_ == 0)
{
uint8_t v___x_332_; 
v___x_332_ = 0;
v___y_323_ = v___x_332_;
goto v___jp_322_;
}
else
{
uint8_t v___x_333_; 
v___x_333_ = lean_string_get_byte_fast(v_v_278_, v___x_283_);
v___y_323_ = v___x_333_;
goto v___jp_322_;
}
v___jp_279_:
{
lean_object* v___x_281_; 
v___x_281_ = l_Std_Http_Header_Host_parse(v_v_278_);
if (lean_obj_tag(v___x_281_) == 0)
{
return v___y_280_;
}
else
{
uint8_t v___x_282_; 
lean_dec_ref_known(v___x_281_, 1);
v___x_282_ = 1;
return v___x_282_;
}
}
v___jp_284_:
{
lean_object* v___x_289_; uint8_t v___x_290_; 
v___x_289_ = lean_unsigned_to_nat(253u);
v___x_290_ = lean_nat_dec_le(v___y_288_, v___x_289_);
if (v___x_290_ == 0)
{
lean_dec(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v_v_278_);
return v___x_290_;
}
else
{
lean_object* v_lastLabel_291_; uint8_t v___x_292_; 
lean_inc_n(v___y_288_, 2);
v_lastLabel_291_ = l_Std_Http_Internal_Bytes_findLastByte(v_v_278_, v___y_285_, v___x_283_, v___y_288_);
v___x_292_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_allLabels(v_v_278_, v___x_283_, v___y_288_);
if (v___x_292_ == 0)
{
lean_dec(v_lastLabel_291_);
lean_dec(v___y_288_);
lean_dec(v___y_287_);
lean_dec_ref(v_v_278_);
return v___x_292_;
}
else
{
uint8_t v___x_293_; 
v___x_293_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isNumericLabel(v_v_278_, v_lastLabel_291_, v___y_288_);
lean_dec(v___y_288_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_294_ = lean_string_utf8_byte_size(v_v_278_);
v___x_295_ = lean_nat_dec_eq(v___y_287_, v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; uint8_t v___x_297_; 
v___x_296_ = lean_nat_add(v___y_287_, v___y_286_);
lean_dec(v___y_287_);
v___x_297_ = l___private_Std_Http_Protocol_H1_Host_0__Std_Http_Protocol_H1_Host_isPort(v_v_278_, v___x_296_);
lean_dec_ref(v_v_278_);
return v___x_297_;
}
else
{
lean_dec(v___y_287_);
lean_dec_ref(v_v_278_);
return v___x_295_;
}
}
else
{
uint8_t v___x_298_; 
lean_dec(v___y_287_);
lean_dec_ref(v_v_278_);
v___x_298_ = 0;
return v___x_298_;
}
}
}
}
v___jp_299_:
{
uint8_t v___x_304_; uint8_t v___x_305_; 
v___x_304_ = 46;
v___x_305_ = lean_uint8_dec_eq(v___y_303_, v___x_304_);
if (v___x_305_ == 0)
{
lean_dec(v___y_300_);
lean_inc(v___y_302_);
v___y_285_ = v___x_304_;
v___y_286_ = v___y_301_;
v___y_287_ = v___y_302_;
v___y_288_ = v___y_302_;
goto v___jp_284_;
}
else
{
v___y_285_ = v___x_304_;
v___y_286_ = v___y_301_;
v___y_287_ = v___y_302_;
v___y_288_ = v___y_300_;
goto v___jp_284_;
}
}
v___jp_306_:
{
uint8_t v___x_308_; 
v___x_308_ = l_Std_Http_Internal_Bytes_allBetween___at___00Std_Http_Protocol_H1_Host_isValid_spec__0(v_v_278_, v___x_283_, v___y_307_);
if (v___x_308_ == 0)
{
lean_dec(v___y_307_);
v___y_280_ = v___x_308_;
goto v___jp_279_;
}
else
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_309_ = lean_unsigned_to_nat(1u);
v___x_310_ = lean_nat_sub(v___y_307_, v___x_309_);
v___x_311_ = lean_string_utf8_byte_size(v_v_278_);
v___x_312_ = lean_nat_dec_lt(v___x_310_, v___x_311_);
if (v___x_312_ == 0)
{
uint8_t v___x_313_; 
v___x_313_ = 0;
v___y_300_ = v___x_310_;
v___y_301_ = v___x_309_;
v___y_302_ = v___y_307_;
v___y_303_ = v___x_313_;
goto v___jp_299_;
}
else
{
uint8_t v___x_314_; 
lean_inc(v___x_310_);
v___x_314_ = lean_string_get_byte_fast(v_v_278_, v___x_310_);
v___y_300_ = v___x_310_;
v___y_301_ = v___x_309_;
v___y_302_ = v___y_307_;
v___y_303_ = v___x_314_;
goto v___jp_299_;
}
}
}
v___jp_315_:
{
uint8_t v___x_318_; uint8_t v___x_319_; 
v___x_318_ = 65;
v___x_319_ = lean_uint8_dec_le(v___x_318_, v___y_317_);
if (v___x_319_ == 0)
{
lean_dec(v___y_316_);
v___y_280_ = v___x_319_;
goto v___jp_279_;
}
else
{
uint8_t v___x_320_; uint8_t v___x_321_; 
v___x_320_ = 90;
v___x_321_ = lean_uint8_dec_le(v___y_317_, v___x_320_);
if (v___x_321_ == 0)
{
lean_dec(v___y_316_);
v___y_280_ = v___x_321_;
goto v___jp_279_;
}
else
{
v___y_307_ = v___y_316_;
goto v___jp_306_;
}
}
}
v___jp_322_:
{
uint8_t v___x_324_; lean_object* v_colon_325_; uint8_t v___x_326_; uint8_t v___x_327_; 
v___x_324_ = 58;
v_colon_325_ = l_Std_Http_Internal_Bytes_findByte(v_v_278_, v___x_324_, v___x_283_);
v___x_326_ = 97;
v___x_327_ = lean_uint8_dec_le(v___x_326_, v___y_323_);
if (v___x_327_ == 0)
{
v___y_316_ = v_colon_325_;
v___y_317_ = v___y_323_;
goto v___jp_315_;
}
else
{
uint8_t v___x_328_; uint8_t v___x_329_; 
v___x_328_ = 122;
v___x_329_ = lean_uint8_dec_le(v___y_323_, v___x_328_);
if (v___x_329_ == 0)
{
v___y_316_ = v_colon_325_;
v___y_317_ = v___y_323_;
goto v___jp_315_;
}
else
{
v___y_307_ = v_colon_325_;
goto v___jp_306_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Protocol_H1_Host_isValid___boxed(lean_object* v_v_334_){
_start:
{
uint8_t v_res_335_; lean_object* v_r_336_; 
v_res_335_ = l_Std_Http_Protocol_H1_Host_isValid(v_v_334_);
v_r_336_ = lean_box(v_res_335_);
return v_r_336_;
}
}
lean_object* runtime_initialize_Std_Http_Data(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Protocol_H1_Host(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Protocol_H1_Host(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Std_Http_Data(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Protocol_H1_Host(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Std_Http_Data(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Protocol_H1_Host(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Protocol_H1_Host(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Protocol_H1_Host(builtin);
}
#ifdef __cplusplus
}
#endif
