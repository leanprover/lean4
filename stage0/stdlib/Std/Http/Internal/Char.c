// Lean compiler output
// Module: Std.Http.Internal.Char
// Imports: public import Init.Data.Char public import Init.Data.String.Basic public import Init.Data.Int.Basic public import Init.Grind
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
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_uint8_dec_le(uint8_t, uint8_t);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_uint32_to_nat(uint32_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_uint8_dec_lt(uint8_t, uint8_t);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAscii(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAscii___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAsciiByte(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAsciiByte___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isDigitByte(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isDigitByte___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAlphaByte(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAlphaByte___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_tchar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_tchar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_vchar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_vchar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_qdtext(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_qdtext___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_quotedPairChar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_quotedPairChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_quotedStringChar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_quotedStringChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_fieldVchar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_fieldVchar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_fieldContent(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_fieldContent___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_ctext(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_ctext___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_etagc(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_etagc___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_ows(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_ows___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_bws(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_bws___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_rws(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_rws___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_obsText(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_obsText___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_reasonPhraseChar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_reasonPhraseChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isHexDigit(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isHexDigit___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isHexDigitByte(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isHexDigitByte___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAlphaNum(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAlphaNum___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAsciiAlphaNumChar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAsciiAlphaNumChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isValidSchemeChar(uint32_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isValidSchemeChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isUnreserved(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isUnreserved___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isSubDelims(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isSubDelims___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isPChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isPChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isQueryChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isQueryChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isFragmentChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isFragmentChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isRequestTargetChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isRequestTargetChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isUserInfoChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isUserInfoChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isQueryDataChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isQueryDataChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isQueryNameChar(uint8_t);
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isQueryNameChar___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAscii(uint32_t v_c_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; uint8_t v___x_4_; 
v___x_2_ = lean_uint32_to_nat(v_c_1_);
v___x_3_ = lean_unsigned_to_nat(128u);
v___x_4_ = lean_nat_dec_lt(v___x_2_, v___x_3_);
lean_dec(v___x_2_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAscii___boxed(lean_object* v_c_5_){
_start:
{
uint32_t v_c_boxed_6_; uint8_t v_res_7_; lean_object* v_r_8_; 
v_c_boxed_6_ = lean_unbox_uint32(v_c_5_);
lean_dec(v_c_5_);
v_res_7_ = l_Std_Http_Internal_Char_isAscii(v_c_boxed_6_);
v_r_8_ = lean_box(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAsciiByte(uint8_t v_c_9_){
_start:
{
uint8_t v___x_10_; uint8_t v___x_11_; 
v___x_10_ = 128;
v___x_11_ = lean_uint8_dec_lt(v_c_9_, v___x_10_);
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAsciiByte___boxed(lean_object* v_c_12_){
_start:
{
uint8_t v_c_boxed_13_; uint8_t v_res_14_; lean_object* v_r_15_; 
v_c_boxed_13_ = lean_unbox(v_c_12_);
v_res_14_ = l_Std_Http_Internal_Char_isAsciiByte(v_c_boxed_13_);
v_r_15_ = lean_box(v_res_14_);
return v_r_15_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isDigitByte(uint8_t v_c_16_){
_start:
{
uint8_t v___x_17_; uint8_t v___x_18_; 
v___x_17_ = 48;
v___x_18_ = lean_uint8_dec_le(v___x_17_, v_c_16_);
if (v___x_18_ == 0)
{
return v___x_18_;
}
else
{
uint8_t v___x_19_; uint8_t v___x_20_; 
v___x_19_ = 57;
v___x_20_ = lean_uint8_dec_le(v_c_16_, v___x_19_);
return v___x_20_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isDigitByte___boxed(lean_object* v_c_21_){
_start:
{
uint8_t v_c_boxed_22_; uint8_t v_res_23_; lean_object* v_r_24_; 
v_c_boxed_22_ = lean_unbox(v_c_21_);
v_res_23_ = l_Std_Http_Internal_Char_isDigitByte(v_c_boxed_22_);
v_r_24_ = lean_box(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAlphaByte(uint8_t v_c_25_){
_start:
{
uint8_t v___x_31_; uint8_t v___x_32_; 
v___x_31_ = 65;
v___x_32_ = lean_uint8_dec_le(v___x_31_, v_c_25_);
if (v___x_32_ == 0)
{
goto v___jp_26_;
}
else
{
uint8_t v___x_33_; uint8_t v___x_34_; 
v___x_33_ = 90;
v___x_34_ = lean_uint8_dec_le(v_c_25_, v___x_33_);
if (v___x_34_ == 0)
{
goto v___jp_26_;
}
else
{
return v___x_34_;
}
}
v___jp_26_:
{
uint8_t v___x_27_; uint8_t v___x_28_; 
v___x_27_ = 97;
v___x_28_ = lean_uint8_dec_le(v___x_27_, v_c_25_);
if (v___x_28_ == 0)
{
return v___x_28_;
}
else
{
uint8_t v___x_29_; uint8_t v___x_30_; 
v___x_29_ = 122;
v___x_30_ = lean_uint8_dec_le(v_c_25_, v___x_29_);
return v___x_30_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAlphaByte___boxed(lean_object* v_c_35_){
_start:
{
uint8_t v_c_boxed_36_; uint8_t v_res_37_; lean_object* v_r_38_; 
v_c_boxed_36_ = lean_unbox(v_c_35_);
v_res_37_ = l_Std_Http_Internal_Char_isAlphaByte(v_c_boxed_36_);
v_r_38_ = lean_box(v_res_37_);
return v_r_38_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_tchar(uint32_t v_c_39_){
_start:
{
uint32_t v___x_50_; uint8_t v___x_51_; 
v___x_50_ = 33;
v___x_51_ = lean_uint32_dec_eq(v_c_39_, v___x_50_);
if (v___x_51_ == 0)
{
uint32_t v___x_52_; uint8_t v___x_53_; 
v___x_52_ = 35;
v___x_53_ = lean_uint32_dec_eq(v_c_39_, v___x_52_);
if (v___x_53_ == 0)
{
uint32_t v___x_54_; uint8_t v___x_55_; 
v___x_54_ = 36;
v___x_55_ = lean_uint32_dec_eq(v_c_39_, v___x_54_);
if (v___x_55_ == 0)
{
uint32_t v___x_56_; uint8_t v___x_57_; 
v___x_56_ = 37;
v___x_57_ = lean_uint32_dec_eq(v_c_39_, v___x_56_);
if (v___x_57_ == 0)
{
uint32_t v___x_58_; uint8_t v___x_59_; 
v___x_58_ = 38;
v___x_59_ = lean_uint32_dec_eq(v_c_39_, v___x_58_);
if (v___x_59_ == 0)
{
uint32_t v___x_60_; uint8_t v___x_61_; 
v___x_60_ = 39;
v___x_61_ = lean_uint32_dec_eq(v_c_39_, v___x_60_);
if (v___x_61_ == 0)
{
uint32_t v___x_62_; uint8_t v___x_63_; 
v___x_62_ = 42;
v___x_63_ = lean_uint32_dec_eq(v_c_39_, v___x_62_);
if (v___x_63_ == 0)
{
uint32_t v___x_64_; uint8_t v___x_65_; 
v___x_64_ = 43;
v___x_65_ = lean_uint32_dec_eq(v_c_39_, v___x_64_);
if (v___x_65_ == 0)
{
uint32_t v___x_66_; uint8_t v___x_67_; 
v___x_66_ = 45;
v___x_67_ = lean_uint32_dec_eq(v_c_39_, v___x_66_);
if (v___x_67_ == 0)
{
uint32_t v___x_68_; uint8_t v___x_69_; 
v___x_68_ = 46;
v___x_69_ = lean_uint32_dec_eq(v_c_39_, v___x_68_);
if (v___x_69_ == 0)
{
uint32_t v___x_70_; uint8_t v___x_71_; 
v___x_70_ = 94;
v___x_71_ = lean_uint32_dec_eq(v_c_39_, v___x_70_);
if (v___x_71_ == 0)
{
uint32_t v___x_72_; uint8_t v___x_73_; 
v___x_72_ = 95;
v___x_73_ = lean_uint32_dec_eq(v_c_39_, v___x_72_);
if (v___x_73_ == 0)
{
uint32_t v___x_74_; uint8_t v___x_75_; 
v___x_74_ = 96;
v___x_75_ = lean_uint32_dec_eq(v_c_39_, v___x_74_);
if (v___x_75_ == 0)
{
uint32_t v___x_76_; uint8_t v___x_77_; 
v___x_76_ = 124;
v___x_77_ = lean_uint32_dec_eq(v_c_39_, v___x_76_);
if (v___x_77_ == 0)
{
uint32_t v___x_78_; uint8_t v___x_79_; 
v___x_78_ = 126;
v___x_79_ = lean_uint32_dec_eq(v_c_39_, v___x_78_);
if (v___x_79_ == 0)
{
uint32_t v___x_80_; uint8_t v___x_81_; 
v___x_80_ = 48;
v___x_81_ = lean_uint32_dec_le(v___x_80_, v_c_39_);
if (v___x_81_ == 0)
{
goto v___jp_45_;
}
else
{
uint32_t v___x_82_; uint8_t v___x_83_; 
v___x_82_ = 57;
v___x_83_ = lean_uint32_dec_le(v_c_39_, v___x_82_);
if (v___x_83_ == 0)
{
goto v___jp_45_;
}
else
{
return v___x_83_;
}
}
}
else
{
return v___x_79_;
}
}
else
{
return v___x_77_;
}
}
else
{
return v___x_75_;
}
}
else
{
return v___x_73_;
}
}
else
{
return v___x_71_;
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
v___jp_40_:
{
uint32_t v___x_41_; uint8_t v___x_42_; 
v___x_41_ = 97;
v___x_42_ = lean_uint32_dec_le(v___x_41_, v_c_39_);
if (v___x_42_ == 0)
{
return v___x_42_;
}
else
{
uint32_t v___x_43_; uint8_t v___x_44_; 
v___x_43_ = 122;
v___x_44_ = lean_uint32_dec_le(v_c_39_, v___x_43_);
return v___x_44_;
}
}
v___jp_45_:
{
uint32_t v___x_46_; uint8_t v___x_47_; 
v___x_46_ = 65;
v___x_47_ = lean_uint32_dec_le(v___x_46_, v_c_39_);
if (v___x_47_ == 0)
{
goto v___jp_40_;
}
else
{
uint32_t v___x_48_; uint8_t v___x_49_; 
v___x_48_ = 90;
v___x_49_ = lean_uint32_dec_le(v_c_39_, v___x_48_);
if (v___x_49_ == 0)
{
goto v___jp_40_;
}
else
{
return v___x_49_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_tchar___boxed(lean_object* v_c_84_){
_start:
{
uint32_t v_c_boxed_85_; uint8_t v_res_86_; lean_object* v_r_87_; 
v_c_boxed_85_ = lean_unbox_uint32(v_c_84_);
lean_dec(v_c_84_);
v_res_86_ = l_Std_Http_Internal_Char_tchar(v_c_boxed_85_);
v_r_87_ = lean_box(v_res_86_);
return v_r_87_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_vchar(uint32_t v_c_88_){
_start:
{
uint32_t v___x_89_; uint8_t v___x_90_; 
v___x_89_ = 33;
v___x_90_ = lean_uint32_dec_le(v___x_89_, v_c_88_);
if (v___x_90_ == 0)
{
return v___x_90_;
}
else
{
uint32_t v___x_91_; uint8_t v___x_92_; 
v___x_91_ = 126;
v___x_92_ = lean_uint32_dec_le(v_c_88_, v___x_91_);
return v___x_92_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_vchar___boxed(lean_object* v_c_93_){
_start:
{
uint32_t v_c_boxed_94_; uint8_t v_res_95_; lean_object* v_r_96_; 
v_c_boxed_94_ = lean_unbox_uint32(v_c_93_);
lean_dec(v_c_93_);
v_res_95_ = l_Std_Http_Internal_Char_vchar(v_c_boxed_94_);
v_r_96_ = lean_box(v_res_95_);
return v_r_96_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_qdtext(uint32_t v_c_97_){
_start:
{
uint32_t v___x_103_; uint8_t v___x_104_; 
v___x_103_ = 9;
v___x_104_ = lean_uint32_dec_eq(v_c_97_, v___x_103_);
if (v___x_104_ == 0)
{
uint32_t v___x_105_; uint8_t v___x_106_; 
v___x_105_ = 32;
v___x_106_ = lean_uint32_dec_eq(v_c_97_, v___x_105_);
if (v___x_106_ == 0)
{
uint32_t v___x_107_; uint8_t v___x_108_; 
v___x_107_ = 33;
v___x_108_ = lean_uint32_dec_eq(v_c_97_, v___x_107_);
if (v___x_108_ == 0)
{
uint32_t v___x_109_; uint8_t v___x_110_; 
v___x_109_ = 35;
v___x_110_ = lean_uint32_dec_le(v___x_109_, v_c_97_);
if (v___x_110_ == 0)
{
goto v___jp_98_;
}
else
{
uint32_t v___x_111_; uint8_t v___x_112_; 
v___x_111_ = 91;
v___x_112_ = lean_uint32_dec_le(v_c_97_, v___x_111_);
if (v___x_112_ == 0)
{
goto v___jp_98_;
}
else
{
return v___x_112_;
}
}
}
else
{
return v___x_108_;
}
}
else
{
return v___x_106_;
}
}
else
{
return v___x_104_;
}
v___jp_98_:
{
uint32_t v___x_99_; uint8_t v___x_100_; 
v___x_99_ = 93;
v___x_100_ = lean_uint32_dec_le(v___x_99_, v_c_97_);
if (v___x_100_ == 0)
{
return v___x_100_;
}
else
{
uint32_t v___x_101_; uint8_t v___x_102_; 
v___x_101_ = 126;
v___x_102_ = lean_uint32_dec_le(v_c_97_, v___x_101_);
return v___x_102_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_qdtext___boxed(lean_object* v_c_113_){
_start:
{
uint32_t v_c_boxed_114_; uint8_t v_res_115_; lean_object* v_r_116_; 
v_c_boxed_114_ = lean_unbox_uint32(v_c_113_);
lean_dec(v_c_113_);
v_res_115_ = l_Std_Http_Internal_Char_qdtext(v_c_boxed_114_);
v_r_116_ = lean_box(v_res_115_);
return v_r_116_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_quotedPairChar(uint32_t v_c_117_){
_start:
{
uint32_t v___x_118_; uint8_t v___x_119_; 
v___x_118_ = 9;
v___x_119_ = lean_uint32_dec_eq(v_c_117_, v___x_118_);
if (v___x_119_ == 0)
{
uint32_t v___x_120_; uint8_t v___x_121_; 
v___x_120_ = 32;
v___x_121_ = lean_uint32_dec_eq(v_c_117_, v___x_120_);
if (v___x_121_ == 0)
{
uint32_t v___x_122_; uint8_t v___x_123_; 
v___x_122_ = 33;
v___x_123_ = lean_uint32_dec_le(v___x_122_, v_c_117_);
if (v___x_123_ == 0)
{
return v___x_123_;
}
else
{
uint32_t v___x_124_; uint8_t v___x_125_; 
v___x_124_ = 126;
v___x_125_ = lean_uint32_dec_le(v_c_117_, v___x_124_);
return v___x_125_;
}
}
else
{
return v___x_121_;
}
}
else
{
return v___x_119_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_quotedPairChar___boxed(lean_object* v_c_126_){
_start:
{
uint32_t v_c_boxed_127_; uint8_t v_res_128_; lean_object* v_r_129_; 
v_c_boxed_127_ = lean_unbox_uint32(v_c_126_);
lean_dec(v_c_126_);
v_res_128_ = l_Std_Http_Internal_Char_quotedPairChar(v_c_boxed_127_);
v_r_129_ = lean_box(v_res_128_);
return v_r_129_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_quotedStringChar(uint32_t v_c_130_){
_start:
{
uint32_t v___x_145_; uint8_t v___x_146_; 
v___x_145_ = 9;
v___x_146_ = lean_uint32_dec_eq(v_c_130_, v___x_145_);
if (v___x_146_ == 0)
{
uint32_t v___x_147_; uint8_t v___x_148_; 
v___x_147_ = 32;
v___x_148_ = lean_uint32_dec_eq(v_c_130_, v___x_147_);
if (v___x_148_ == 0)
{
uint32_t v___x_149_; uint8_t v___x_150_; 
v___x_149_ = 33;
v___x_150_ = lean_uint32_dec_eq(v_c_130_, v___x_149_);
if (v___x_150_ == 0)
{
uint32_t v___x_151_; uint8_t v___x_152_; 
v___x_151_ = 35;
v___x_152_ = lean_uint32_dec_le(v___x_151_, v_c_130_);
if (v___x_152_ == 0)
{
goto v___jp_140_;
}
else
{
uint32_t v___x_153_; uint8_t v___x_154_; 
v___x_153_ = 91;
v___x_154_ = lean_uint32_dec_le(v_c_130_, v___x_153_);
if (v___x_154_ == 0)
{
goto v___jp_140_;
}
else
{
return v___x_154_;
}
}
}
else
{
return v___x_150_;
}
}
else
{
return v___x_148_;
}
}
else
{
return v___x_146_;
}
v___jp_131_:
{
uint32_t v___x_132_; uint8_t v___x_133_; 
v___x_132_ = 9;
v___x_133_ = lean_uint32_dec_eq(v_c_130_, v___x_132_);
if (v___x_133_ == 0)
{
uint32_t v___x_134_; uint8_t v___x_135_; 
v___x_134_ = 32;
v___x_135_ = lean_uint32_dec_eq(v_c_130_, v___x_134_);
if (v___x_135_ == 0)
{
uint32_t v___x_136_; uint8_t v___x_137_; 
v___x_136_ = 33;
v___x_137_ = lean_uint32_dec_le(v___x_136_, v_c_130_);
if (v___x_137_ == 0)
{
return v___x_137_;
}
else
{
uint32_t v___x_138_; uint8_t v___x_139_; 
v___x_138_ = 126;
v___x_139_ = lean_uint32_dec_le(v_c_130_, v___x_138_);
return v___x_139_;
}
}
else
{
return v___x_135_;
}
}
else
{
return v___x_133_;
}
}
v___jp_140_:
{
uint32_t v___x_141_; uint8_t v___x_142_; 
v___x_141_ = 93;
v___x_142_ = lean_uint32_dec_le(v___x_141_, v_c_130_);
if (v___x_142_ == 0)
{
goto v___jp_131_;
}
else
{
uint32_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 126;
v___x_144_ = lean_uint32_dec_le(v_c_130_, v___x_143_);
if (v___x_144_ == 0)
{
goto v___jp_131_;
}
else
{
return v___x_144_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_quotedStringChar___boxed(lean_object* v_c_155_){
_start:
{
uint32_t v_c_boxed_156_; uint8_t v_res_157_; lean_object* v_r_158_; 
v_c_boxed_156_ = lean_unbox_uint32(v_c_155_);
lean_dec(v_c_155_);
v_res_157_ = l_Std_Http_Internal_Char_quotedStringChar(v_c_boxed_156_);
v_r_158_ = lean_box(v_res_157_);
return v_r_158_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_fieldVchar(uint32_t v_c_159_){
_start:
{
uint32_t v___x_163_; uint8_t v___x_164_; 
v___x_163_ = 33;
v___x_164_ = lean_uint32_dec_le(v___x_163_, v_c_159_);
if (v___x_164_ == 0)
{
goto v___jp_160_;
}
else
{
uint32_t v___x_165_; uint8_t v___x_166_; 
v___x_165_ = 126;
v___x_166_ = lean_uint32_dec_le(v_c_159_, v___x_165_);
if (v___x_166_ == 0)
{
goto v___jp_160_;
}
else
{
return v___x_166_;
}
}
v___jp_160_:
{
uint32_t v___x_161_; uint8_t v___x_162_; 
v___x_161_ = 128;
v___x_162_ = lean_uint32_dec_le(v___x_161_, v_c_159_);
return v___x_162_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_fieldVchar___boxed(lean_object* v_c_167_){
_start:
{
uint32_t v_c_boxed_168_; uint8_t v_res_169_; lean_object* v_r_170_; 
v_c_boxed_168_ = lean_unbox_uint32(v_c_167_);
lean_dec(v_c_167_);
v_res_169_ = l_Std_Http_Internal_Char_fieldVchar(v_c_boxed_168_);
v_r_170_ = lean_box(v_res_169_);
return v_r_170_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_fieldContent(uint32_t v_c_171_){
_start:
{
uint32_t v___x_179_; uint8_t v___x_180_; 
v___x_179_ = 33;
v___x_180_ = lean_uint32_dec_le(v___x_179_, v_c_171_);
if (v___x_180_ == 0)
{
goto v___jp_172_;
}
else
{
uint32_t v___x_181_; uint8_t v___x_182_; 
v___x_181_ = 126;
v___x_182_ = lean_uint32_dec_le(v_c_171_, v___x_181_);
if (v___x_182_ == 0)
{
goto v___jp_172_;
}
else
{
return v___x_182_;
}
}
v___jp_172_:
{
uint32_t v___x_173_; uint8_t v___x_174_; 
v___x_173_ = 128;
v___x_174_ = lean_uint32_dec_le(v___x_173_, v_c_171_);
if (v___x_174_ == 0)
{
uint32_t v___x_175_; uint8_t v___x_176_; 
v___x_175_ = 32;
v___x_176_ = lean_uint32_dec_eq(v_c_171_, v___x_175_);
if (v___x_176_ == 0)
{
uint32_t v___x_177_; uint8_t v___x_178_; 
v___x_177_ = 9;
v___x_178_ = lean_uint32_dec_eq(v_c_171_, v___x_177_);
return v___x_178_;
}
else
{
return v___x_176_;
}
}
else
{
return v___x_174_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_fieldContent___boxed(lean_object* v_c_183_){
_start:
{
uint32_t v_c_boxed_184_; uint8_t v_res_185_; lean_object* v_r_186_; 
v_c_boxed_184_ = lean_unbox_uint32(v_c_183_);
lean_dec(v_c_183_);
v_res_185_ = l_Std_Http_Internal_Char_fieldContent(v_c_boxed_184_);
v_r_186_ = lean_box(v_res_185_);
return v_r_186_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_ctext(uint32_t v_c_187_){
_start:
{
uint32_t v___x_198_; uint8_t v___x_199_; 
v___x_198_ = 9;
v___x_199_ = lean_uint32_dec_eq(v_c_187_, v___x_198_);
if (v___x_199_ == 0)
{
uint32_t v___x_200_; uint8_t v___x_201_; 
v___x_200_ = 32;
v___x_201_ = lean_uint32_dec_eq(v_c_187_, v___x_200_);
if (v___x_201_ == 0)
{
uint32_t v___x_202_; uint8_t v___x_203_; 
v___x_202_ = 33;
v___x_203_ = lean_uint32_dec_le(v___x_202_, v_c_187_);
if (v___x_203_ == 0)
{
goto v___jp_193_;
}
else
{
uint32_t v___x_204_; uint8_t v___x_205_; 
v___x_204_ = 39;
v___x_205_ = lean_uint32_dec_le(v_c_187_, v___x_204_);
if (v___x_205_ == 0)
{
goto v___jp_193_;
}
else
{
return v___x_205_;
}
}
}
else
{
return v___x_201_;
}
}
else
{
return v___x_199_;
}
v___jp_188_:
{
uint32_t v___x_189_; uint8_t v___x_190_; 
v___x_189_ = 93;
v___x_190_ = lean_uint32_dec_le(v___x_189_, v_c_187_);
if (v___x_190_ == 0)
{
return v___x_190_;
}
else
{
uint32_t v___x_191_; uint8_t v___x_192_; 
v___x_191_ = 126;
v___x_192_ = lean_uint32_dec_le(v_c_187_, v___x_191_);
return v___x_192_;
}
}
v___jp_193_:
{
uint32_t v___x_194_; uint8_t v___x_195_; 
v___x_194_ = 42;
v___x_195_ = lean_uint32_dec_le(v___x_194_, v_c_187_);
if (v___x_195_ == 0)
{
goto v___jp_188_;
}
else
{
uint32_t v___x_196_; uint8_t v___x_197_; 
v___x_196_ = 91;
v___x_197_ = lean_uint32_dec_le(v_c_187_, v___x_196_);
if (v___x_197_ == 0)
{
goto v___jp_188_;
}
else
{
return v___x_197_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_ctext___boxed(lean_object* v_c_206_){
_start:
{
uint32_t v_c_boxed_207_; uint8_t v_res_208_; lean_object* v_r_209_; 
v_c_boxed_207_ = lean_unbox_uint32(v_c_206_);
lean_dec(v_c_206_);
v_res_208_ = l_Std_Http_Internal_Char_ctext(v_c_boxed_207_);
v_r_209_ = lean_box(v_res_208_);
return v_r_209_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_etagc(uint32_t v_c_210_){
_start:
{
uint32_t v___x_211_; uint8_t v___x_212_; 
v___x_211_ = 33;
v___x_212_ = lean_uint32_dec_eq(v_c_210_, v___x_211_);
if (v___x_212_ == 0)
{
uint32_t v___x_213_; uint8_t v___x_214_; 
v___x_213_ = 35;
v___x_214_ = lean_uint32_dec_le(v___x_213_, v_c_210_);
if (v___x_214_ == 0)
{
return v___x_214_;
}
else
{
uint32_t v___x_215_; uint8_t v___x_216_; 
v___x_215_ = 126;
v___x_216_ = lean_uint32_dec_le(v_c_210_, v___x_215_);
return v___x_216_;
}
}
else
{
return v___x_212_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_etagc___boxed(lean_object* v_c_217_){
_start:
{
uint32_t v_c_boxed_218_; uint8_t v_res_219_; lean_object* v_r_220_; 
v_c_boxed_218_ = lean_unbox_uint32(v_c_217_);
lean_dec(v_c_217_);
v_res_219_ = l_Std_Http_Internal_Char_etagc(v_c_boxed_218_);
v_r_220_ = lean_box(v_res_219_);
return v_r_220_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_ows(uint32_t v_c_221_){
_start:
{
uint32_t v___x_222_; uint8_t v___x_223_; 
v___x_222_ = 32;
v___x_223_ = lean_uint32_dec_eq(v_c_221_, v___x_222_);
if (v___x_223_ == 0)
{
uint32_t v___x_224_; uint8_t v___x_225_; 
v___x_224_ = 9;
v___x_225_ = lean_uint32_dec_eq(v_c_221_, v___x_224_);
return v___x_225_;
}
else
{
return v___x_223_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_ows___boxed(lean_object* v_c_226_){
_start:
{
uint32_t v_c_boxed_227_; uint8_t v_res_228_; lean_object* v_r_229_; 
v_c_boxed_227_ = lean_unbox_uint32(v_c_226_);
lean_dec(v_c_226_);
v_res_228_ = l_Std_Http_Internal_Char_ows(v_c_boxed_227_);
v_r_229_ = lean_box(v_res_228_);
return v_r_229_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_bws(uint32_t v_c_230_){
_start:
{
uint32_t v___x_231_; uint8_t v___x_232_; 
v___x_231_ = 32;
v___x_232_ = lean_uint32_dec_eq(v_c_230_, v___x_231_);
if (v___x_232_ == 0)
{
uint32_t v___x_233_; uint8_t v___x_234_; 
v___x_233_ = 9;
v___x_234_ = lean_uint32_dec_eq(v_c_230_, v___x_233_);
return v___x_234_;
}
else
{
return v___x_232_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_bws___boxed(lean_object* v_c_235_){
_start:
{
uint32_t v_c_boxed_236_; uint8_t v_res_237_; lean_object* v_r_238_; 
v_c_boxed_236_ = lean_unbox_uint32(v_c_235_);
lean_dec(v_c_235_);
v_res_237_ = l_Std_Http_Internal_Char_bws(v_c_boxed_236_);
v_r_238_ = lean_box(v_res_237_);
return v_r_238_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_rws(uint32_t v_c_239_){
_start:
{
uint32_t v___x_240_; uint8_t v___x_241_; 
v___x_240_ = 32;
v___x_241_ = lean_uint32_dec_eq(v_c_239_, v___x_240_);
if (v___x_241_ == 0)
{
uint32_t v___x_242_; uint8_t v___x_243_; 
v___x_242_ = 9;
v___x_243_ = lean_uint32_dec_eq(v_c_239_, v___x_242_);
return v___x_243_;
}
else
{
return v___x_241_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_rws___boxed(lean_object* v_c_244_){
_start:
{
uint32_t v_c_boxed_245_; uint8_t v_res_246_; lean_object* v_r_247_; 
v_c_boxed_245_ = lean_unbox_uint32(v_c_244_);
lean_dec(v_c_244_);
v_res_246_ = l_Std_Http_Internal_Char_rws(v_c_boxed_245_);
v_r_247_ = lean_box(v_res_246_);
return v_r_247_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_obsText(uint32_t v_c_248_){
_start:
{
lean_object* v___x_249_; lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_249_ = lean_unsigned_to_nat(128u);
v___x_250_ = lean_uint32_to_nat(v_c_248_);
v___x_251_ = lean_nat_dec_le(v___x_249_, v___x_250_);
lean_dec(v___x_250_);
return v___x_251_;
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_obsText___boxed(lean_object* v_c_252_){
_start:
{
uint32_t v_c_boxed_253_; uint8_t v_res_254_; lean_object* v_r_255_; 
v_c_boxed_253_ = lean_unbox_uint32(v_c_252_);
lean_dec(v_c_252_);
v_res_254_ = l_Std_Http_Internal_Char_obsText(v_c_boxed_253_);
v_r_255_ = lean_box(v_res_254_);
return v_r_255_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_reasonPhraseChar(uint32_t v_c_256_){
_start:
{
uint32_t v___x_260_; uint8_t v___x_261_; 
v___x_260_ = 9;
v___x_261_ = lean_uint32_dec_eq(v_c_256_, v___x_260_);
if (v___x_261_ == 0)
{
uint32_t v___x_262_; uint8_t v___x_263_; 
v___x_262_ = 32;
v___x_263_ = lean_uint32_dec_eq(v_c_256_, v___x_262_);
if (v___x_263_ == 0)
{
uint32_t v___x_264_; uint8_t v___x_265_; 
v___x_264_ = 33;
v___x_265_ = lean_uint32_dec_le(v___x_264_, v_c_256_);
if (v___x_265_ == 0)
{
goto v___jp_257_;
}
else
{
uint32_t v___x_266_; uint8_t v___x_267_; 
v___x_266_ = 126;
v___x_267_ = lean_uint32_dec_le(v_c_256_, v___x_266_);
if (v___x_267_ == 0)
{
goto v___jp_257_;
}
else
{
return v___x_267_;
}
}
}
else
{
return v___x_263_;
}
}
else
{
return v___x_261_;
}
v___jp_257_:
{
uint32_t v___x_258_; uint8_t v___x_259_; 
v___x_258_ = 128;
v___x_259_ = lean_uint32_dec_le(v___x_258_, v_c_256_);
return v___x_259_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_reasonPhraseChar___boxed(lean_object* v_c_268_){
_start:
{
uint32_t v_c_boxed_269_; uint8_t v_res_270_; lean_object* v_r_271_; 
v_c_boxed_269_ = lean_unbox_uint32(v_c_268_);
lean_dec(v_c_268_);
v_res_270_ = l_Std_Http_Internal_Char_reasonPhraseChar(v_c_boxed_269_);
v_r_271_ = lean_box(v_res_270_);
return v_r_271_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isHexDigit(uint32_t v_c_272_){
_start:
{
uint32_t v___x_273_; uint8_t v___x_274_; 
v___x_273_ = 97;
v___x_274_ = lean_uint32_dec_eq(v_c_272_, v___x_273_);
if (v___x_274_ == 0)
{
uint32_t v___x_275_; uint8_t v___x_276_; 
v___x_275_ = 98;
v___x_276_ = lean_uint32_dec_eq(v_c_272_, v___x_275_);
if (v___x_276_ == 0)
{
uint32_t v___x_277_; uint8_t v___x_278_; 
v___x_277_ = 99;
v___x_278_ = lean_uint32_dec_eq(v_c_272_, v___x_277_);
if (v___x_278_ == 0)
{
uint32_t v___x_279_; uint8_t v___x_280_; 
v___x_279_ = 100;
v___x_280_ = lean_uint32_dec_eq(v_c_272_, v___x_279_);
if (v___x_280_ == 0)
{
uint32_t v___x_281_; uint8_t v___x_282_; 
v___x_281_ = 101;
v___x_282_ = lean_uint32_dec_eq(v_c_272_, v___x_281_);
if (v___x_282_ == 0)
{
uint32_t v___x_283_; uint8_t v___x_284_; 
v___x_283_ = 102;
v___x_284_ = lean_uint32_dec_eq(v_c_272_, v___x_283_);
if (v___x_284_ == 0)
{
uint32_t v___x_285_; uint8_t v___x_286_; 
v___x_285_ = 65;
v___x_286_ = lean_uint32_dec_eq(v_c_272_, v___x_285_);
if (v___x_286_ == 0)
{
uint32_t v___x_287_; uint8_t v___x_288_; 
v___x_287_ = 66;
v___x_288_ = lean_uint32_dec_eq(v_c_272_, v___x_287_);
if (v___x_288_ == 0)
{
uint32_t v___x_289_; uint8_t v___x_290_; 
v___x_289_ = 67;
v___x_290_ = lean_uint32_dec_eq(v_c_272_, v___x_289_);
if (v___x_290_ == 0)
{
uint32_t v___x_291_; uint8_t v___x_292_; 
v___x_291_ = 68;
v___x_292_ = lean_uint32_dec_eq(v_c_272_, v___x_291_);
if (v___x_292_ == 0)
{
uint32_t v___x_293_; uint8_t v___x_294_; 
v___x_293_ = 69;
v___x_294_ = lean_uint32_dec_eq(v_c_272_, v___x_293_);
if (v___x_294_ == 0)
{
uint32_t v___x_295_; uint8_t v___x_296_; 
v___x_295_ = 70;
v___x_296_ = lean_uint32_dec_eq(v_c_272_, v___x_295_);
if (v___x_296_ == 0)
{
uint32_t v___x_297_; uint8_t v___x_298_; 
v___x_297_ = 48;
v___x_298_ = lean_uint32_dec_le(v___x_297_, v_c_272_);
if (v___x_298_ == 0)
{
return v___x_298_;
}
else
{
uint32_t v___x_299_; uint8_t v___x_300_; 
v___x_299_ = 57;
v___x_300_ = lean_uint32_dec_le(v_c_272_, v___x_299_);
return v___x_300_;
}
}
else
{
return v___x_296_;
}
}
else
{
return v___x_294_;
}
}
else
{
return v___x_292_;
}
}
else
{
return v___x_290_;
}
}
else
{
return v___x_288_;
}
}
else
{
return v___x_286_;
}
}
else
{
return v___x_284_;
}
}
else
{
return v___x_282_;
}
}
else
{
return v___x_280_;
}
}
else
{
return v___x_278_;
}
}
else
{
return v___x_276_;
}
}
else
{
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isHexDigit___boxed(lean_object* v_c_301_){
_start:
{
uint32_t v_c_boxed_302_; uint8_t v_res_303_; lean_object* v_r_304_; 
v_c_boxed_302_ = lean_unbox_uint32(v_c_301_);
lean_dec(v_c_301_);
v_res_303_ = l_Std_Http_Internal_Char_isHexDigit(v_c_boxed_302_);
v_r_304_ = lean_box(v_res_303_);
return v_r_304_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isHexDigitByte(uint8_t v_c_305_){
_start:
{
uint8_t v___x_316_; uint8_t v___x_317_; 
v___x_316_ = 48;
v___x_317_ = lean_uint8_dec_le(v___x_316_, v_c_305_);
if (v___x_317_ == 0)
{
goto v___jp_311_;
}
else
{
uint8_t v___x_318_; uint8_t v___x_319_; 
v___x_318_ = 57;
v___x_319_ = lean_uint8_dec_le(v_c_305_, v___x_318_);
if (v___x_319_ == 0)
{
goto v___jp_311_;
}
else
{
return v___x_319_;
}
}
v___jp_306_:
{
uint8_t v___x_307_; uint8_t v___x_308_; 
v___x_307_ = 65;
v___x_308_ = lean_uint8_dec_le(v___x_307_, v_c_305_);
if (v___x_308_ == 0)
{
return v___x_308_;
}
else
{
uint8_t v___x_309_; uint8_t v___x_310_; 
v___x_309_ = 70;
v___x_310_ = lean_uint8_dec_le(v_c_305_, v___x_309_);
return v___x_310_;
}
}
v___jp_311_:
{
uint8_t v___x_312_; uint8_t v___x_313_; 
v___x_312_ = 97;
v___x_313_ = lean_uint8_dec_le(v___x_312_, v_c_305_);
if (v___x_313_ == 0)
{
goto v___jp_306_;
}
else
{
uint8_t v___x_314_; uint8_t v___x_315_; 
v___x_314_ = 102;
v___x_315_ = lean_uint8_dec_le(v_c_305_, v___x_314_);
if (v___x_315_ == 0)
{
goto v___jp_306_;
}
else
{
return v___x_315_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isHexDigitByte___boxed(lean_object* v_c_320_){
_start:
{
uint8_t v_c_boxed_321_; uint8_t v_res_322_; lean_object* v_r_323_; 
v_c_boxed_321_ = lean_unbox(v_c_320_);
v_res_322_ = l_Std_Http_Internal_Char_isHexDigitByte(v_c_boxed_321_);
v_r_323_ = lean_box(v_res_322_);
return v_r_323_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAlphaNum(uint8_t v_c_324_){
_start:
{
uint8_t v___x_335_; uint8_t v___x_336_; 
v___x_335_ = 48;
v___x_336_ = lean_uint8_dec_le(v___x_335_, v_c_324_);
if (v___x_336_ == 0)
{
goto v___jp_330_;
}
else
{
uint8_t v___x_337_; uint8_t v___x_338_; 
v___x_337_ = 57;
v___x_338_ = lean_uint8_dec_le(v_c_324_, v___x_337_);
if (v___x_338_ == 0)
{
goto v___jp_330_;
}
else
{
return v___x_338_;
}
}
v___jp_325_:
{
uint8_t v___x_326_; uint8_t v___x_327_; 
v___x_326_ = 65;
v___x_327_ = lean_uint8_dec_le(v___x_326_, v_c_324_);
if (v___x_327_ == 0)
{
return v___x_327_;
}
else
{
uint8_t v___x_328_; uint8_t v___x_329_; 
v___x_328_ = 90;
v___x_329_ = lean_uint8_dec_le(v_c_324_, v___x_328_);
return v___x_329_;
}
}
v___jp_330_:
{
uint8_t v___x_331_; uint8_t v___x_332_; 
v___x_331_ = 97;
v___x_332_ = lean_uint8_dec_le(v___x_331_, v_c_324_);
if (v___x_332_ == 0)
{
goto v___jp_325_;
}
else
{
uint8_t v___x_333_; uint8_t v___x_334_; 
v___x_333_ = 122;
v___x_334_ = lean_uint8_dec_le(v_c_324_, v___x_333_);
if (v___x_334_ == 0)
{
goto v___jp_325_;
}
else
{
return v___x_334_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAlphaNum___boxed(lean_object* v_c_339_){
_start:
{
uint8_t v_c_boxed_340_; uint8_t v_res_341_; lean_object* v_r_342_; 
v_c_boxed_340_ = lean_unbox(v_c_339_);
v_res_341_ = l_Std_Http_Internal_Char_isAlphaNum(v_c_boxed_340_);
v_r_342_ = lean_box(v_res_341_);
return v_r_342_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isAsciiAlphaNumChar(uint32_t v_c_343_){
_start:
{
lean_object* v___x_354_; lean_object* v___x_355_; uint8_t v___x_356_; 
v___x_354_ = lean_uint32_to_nat(v_c_343_);
v___x_355_ = lean_unsigned_to_nat(128u);
v___x_356_ = lean_nat_dec_lt(v___x_354_, v___x_355_);
lean_dec(v___x_354_);
if (v___x_356_ == 0)
{
return v___x_356_;
}
else
{
uint32_t v___x_357_; uint8_t v___x_358_; 
v___x_357_ = 48;
v___x_358_ = lean_uint32_dec_le(v___x_357_, v_c_343_);
if (v___x_358_ == 0)
{
goto v___jp_349_;
}
else
{
uint32_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = 57;
v___x_360_ = lean_uint32_dec_le(v_c_343_, v___x_359_);
if (v___x_360_ == 0)
{
goto v___jp_349_;
}
else
{
return v___x_360_;
}
}
}
v___jp_344_:
{
uint32_t v___x_345_; uint8_t v___x_346_; 
v___x_345_ = 97;
v___x_346_ = lean_uint32_dec_le(v___x_345_, v_c_343_);
if (v___x_346_ == 0)
{
return v___x_346_;
}
else
{
uint32_t v___x_347_; uint8_t v___x_348_; 
v___x_347_ = 122;
v___x_348_ = lean_uint32_dec_le(v_c_343_, v___x_347_);
return v___x_348_;
}
}
v___jp_349_:
{
uint32_t v___x_350_; uint8_t v___x_351_; 
v___x_350_ = 65;
v___x_351_ = lean_uint32_dec_le(v___x_350_, v_c_343_);
if (v___x_351_ == 0)
{
goto v___jp_344_;
}
else
{
uint32_t v___x_352_; uint8_t v___x_353_; 
v___x_352_ = 90;
v___x_353_ = lean_uint32_dec_le(v_c_343_, v___x_352_);
if (v___x_353_ == 0)
{
goto v___jp_344_;
}
else
{
return v___x_353_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isAsciiAlphaNumChar___boxed(lean_object* v_c_361_){
_start:
{
uint32_t v_c_boxed_362_; uint8_t v_res_363_; lean_object* v_r_364_; 
v_c_boxed_362_ = lean_unbox_uint32(v_c_361_);
lean_dec(v_c_361_);
v_res_363_ = l_Std_Http_Internal_Char_isAsciiAlphaNumChar(v_c_boxed_362_);
v_r_364_ = lean_box(v_res_363_);
return v_r_364_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isValidSchemeChar(uint32_t v_c_365_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; uint8_t v___x_385_; 
v___x_383_ = lean_uint32_to_nat(v_c_365_);
v___x_384_ = lean_unsigned_to_nat(128u);
v___x_385_ = lean_nat_dec_lt(v___x_383_, v___x_384_);
lean_dec(v___x_383_);
if (v___x_385_ == 0)
{
goto v___jp_366_;
}
else
{
uint32_t v___x_386_; uint8_t v___x_387_; 
v___x_386_ = 48;
v___x_387_ = lean_uint32_dec_le(v___x_386_, v_c_365_);
if (v___x_387_ == 0)
{
goto v___jp_378_;
}
else
{
uint32_t v___x_388_; uint8_t v___x_389_; 
v___x_388_ = 57;
v___x_389_ = lean_uint32_dec_le(v_c_365_, v___x_388_);
if (v___x_389_ == 0)
{
goto v___jp_378_;
}
else
{
return v___x_389_;
}
}
}
v___jp_366_:
{
uint32_t v___x_367_; uint8_t v___x_368_; 
v___x_367_ = 43;
v___x_368_ = lean_uint32_dec_eq(v_c_365_, v___x_367_);
if (v___x_368_ == 0)
{
uint32_t v___x_369_; uint8_t v___x_370_; 
v___x_369_ = 45;
v___x_370_ = lean_uint32_dec_eq(v_c_365_, v___x_369_);
if (v___x_370_ == 0)
{
uint32_t v___x_371_; uint8_t v___x_372_; 
v___x_371_ = 46;
v___x_372_ = lean_uint32_dec_eq(v_c_365_, v___x_371_);
return v___x_372_;
}
else
{
return v___x_370_;
}
}
else
{
return v___x_368_;
}
}
v___jp_373_:
{
uint32_t v___x_374_; uint8_t v___x_375_; 
v___x_374_ = 97;
v___x_375_ = lean_uint32_dec_le(v___x_374_, v_c_365_);
if (v___x_375_ == 0)
{
goto v___jp_366_;
}
else
{
uint32_t v___x_376_; uint8_t v___x_377_; 
v___x_376_ = 122;
v___x_377_ = lean_uint32_dec_le(v_c_365_, v___x_376_);
if (v___x_377_ == 0)
{
goto v___jp_366_;
}
else
{
return v___x_377_;
}
}
}
v___jp_378_:
{
uint32_t v___x_379_; uint8_t v___x_380_; 
v___x_379_ = 65;
v___x_380_ = lean_uint32_dec_le(v___x_379_, v_c_365_);
if (v___x_380_ == 0)
{
goto v___jp_373_;
}
else
{
uint32_t v___x_381_; uint8_t v___x_382_; 
v___x_381_ = 90;
v___x_382_ = lean_uint32_dec_le(v_c_365_, v___x_381_);
if (v___x_382_ == 0)
{
goto v___jp_373_;
}
else
{
return v___x_382_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isValidSchemeChar___boxed(lean_object* v_c_390_){
_start:
{
uint32_t v_c_boxed_391_; uint8_t v_res_392_; lean_object* v_r_393_; 
v_c_boxed_391_ = lean_unbox_uint32(v_c_390_);
lean_dec(v_c_390_);
v_res_392_ = l_Std_Http_Internal_Char_isValidSchemeChar(v_c_boxed_391_);
v_r_393_ = lean_box(v_res_392_);
return v_r_393_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isUnreserved(uint8_t v_c_394_){
_start:
{
uint8_t v___x_414_; uint8_t v___x_415_; 
v___x_414_ = 48;
v___x_415_ = lean_uint8_dec_le(v___x_414_, v_c_394_);
if (v___x_415_ == 0)
{
goto v___jp_409_;
}
else
{
uint8_t v___x_416_; uint8_t v___x_417_; 
v___x_416_ = 57;
v___x_417_ = lean_uint8_dec_le(v_c_394_, v___x_416_);
if (v___x_417_ == 0)
{
goto v___jp_409_;
}
else
{
return v___x_417_;
}
}
v___jp_395_:
{
uint8_t v___x_396_; uint8_t v___x_397_; 
v___x_396_ = 45;
v___x_397_ = lean_uint8_dec_eq(v_c_394_, v___x_396_);
if (v___x_397_ == 0)
{
uint8_t v___x_398_; uint8_t v___x_399_; 
v___x_398_ = 46;
v___x_399_ = lean_uint8_dec_eq(v_c_394_, v___x_398_);
if (v___x_399_ == 0)
{
uint8_t v___x_400_; uint8_t v___x_401_; 
v___x_400_ = 95;
v___x_401_ = lean_uint8_dec_eq(v_c_394_, v___x_400_);
if (v___x_401_ == 0)
{
uint8_t v___x_402_; uint8_t v___x_403_; 
v___x_402_ = 126;
v___x_403_ = lean_uint8_dec_eq(v_c_394_, v___x_402_);
return v___x_403_;
}
else
{
return v___x_401_;
}
}
else
{
return v___x_399_;
}
}
else
{
return v___x_397_;
}
}
v___jp_404_:
{
uint8_t v___x_405_; uint8_t v___x_406_; 
v___x_405_ = 65;
v___x_406_ = lean_uint8_dec_le(v___x_405_, v_c_394_);
if (v___x_406_ == 0)
{
goto v___jp_395_;
}
else
{
uint8_t v___x_407_; uint8_t v___x_408_; 
v___x_407_ = 90;
v___x_408_ = lean_uint8_dec_le(v_c_394_, v___x_407_);
if (v___x_408_ == 0)
{
goto v___jp_395_;
}
else
{
return v___x_408_;
}
}
}
v___jp_409_:
{
uint8_t v___x_410_; uint8_t v___x_411_; 
v___x_410_ = 97;
v___x_411_ = lean_uint8_dec_le(v___x_410_, v_c_394_);
if (v___x_411_ == 0)
{
goto v___jp_404_;
}
else
{
uint8_t v___x_412_; uint8_t v___x_413_; 
v___x_412_ = 122;
v___x_413_ = lean_uint8_dec_le(v_c_394_, v___x_412_);
if (v___x_413_ == 0)
{
goto v___jp_404_;
}
else
{
return v___x_413_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isUnreserved___boxed(lean_object* v_c_418_){
_start:
{
uint8_t v_c_boxed_419_; uint8_t v_res_420_; lean_object* v_r_421_; 
v_c_boxed_419_ = lean_unbox(v_c_418_);
v_res_420_ = l_Std_Http_Internal_Char_isUnreserved(v_c_boxed_419_);
v_r_421_ = lean_box(v_res_420_);
return v_r_421_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isSubDelims(uint8_t v_c_422_){
_start:
{
uint8_t v___x_423_; uint8_t v___x_424_; 
v___x_423_ = 33;
v___x_424_ = lean_uint8_dec_eq(v_c_422_, v___x_423_);
if (v___x_424_ == 0)
{
uint8_t v___x_425_; uint8_t v___x_426_; 
v___x_425_ = 36;
v___x_426_ = lean_uint8_dec_eq(v_c_422_, v___x_425_);
if (v___x_426_ == 0)
{
uint8_t v___x_427_; uint8_t v___x_428_; 
v___x_427_ = 38;
v___x_428_ = lean_uint8_dec_eq(v_c_422_, v___x_427_);
if (v___x_428_ == 0)
{
uint8_t v___x_429_; uint8_t v___x_430_; 
v___x_429_ = 39;
v___x_430_ = lean_uint8_dec_eq(v_c_422_, v___x_429_);
if (v___x_430_ == 0)
{
uint8_t v___x_431_; uint8_t v___x_432_; 
v___x_431_ = 40;
v___x_432_ = lean_uint8_dec_eq(v_c_422_, v___x_431_);
if (v___x_432_ == 0)
{
uint8_t v___x_433_; uint8_t v___x_434_; 
v___x_433_ = 41;
v___x_434_ = lean_uint8_dec_eq(v_c_422_, v___x_433_);
if (v___x_434_ == 0)
{
uint8_t v___x_435_; uint8_t v___x_436_; 
v___x_435_ = 42;
v___x_436_ = lean_uint8_dec_eq(v_c_422_, v___x_435_);
if (v___x_436_ == 0)
{
uint8_t v___x_437_; uint8_t v___x_438_; 
v___x_437_ = 43;
v___x_438_ = lean_uint8_dec_eq(v_c_422_, v___x_437_);
if (v___x_438_ == 0)
{
uint8_t v___x_439_; uint8_t v___x_440_; 
v___x_439_ = 44;
v___x_440_ = lean_uint8_dec_eq(v_c_422_, v___x_439_);
if (v___x_440_ == 0)
{
uint8_t v___x_441_; uint8_t v___x_442_; 
v___x_441_ = 59;
v___x_442_ = lean_uint8_dec_eq(v_c_422_, v___x_441_);
if (v___x_442_ == 0)
{
uint8_t v___x_443_; uint8_t v___x_444_; 
v___x_443_ = 61;
v___x_444_ = lean_uint8_dec_eq(v_c_422_, v___x_443_);
return v___x_444_;
}
else
{
return v___x_442_;
}
}
else
{
return v___x_440_;
}
}
else
{
return v___x_438_;
}
}
else
{
return v___x_436_;
}
}
else
{
return v___x_434_;
}
}
else
{
return v___x_432_;
}
}
else
{
return v___x_430_;
}
}
else
{
return v___x_428_;
}
}
else
{
return v___x_426_;
}
}
else
{
return v___x_424_;
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isSubDelims___boxed(lean_object* v_c_445_){
_start:
{
uint8_t v_c_boxed_446_; uint8_t v_res_447_; lean_object* v_r_448_; 
v_c_boxed_446_ = lean_unbox(v_c_445_);
v_res_447_ = l_Std_Http_Internal_Char_isSubDelims(v_c_boxed_446_);
v_r_448_ = lean_box(v_res_447_);
return v_r_448_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isPChar(uint8_t v_c_449_){
_start:
{
uint8_t v___x_495_; uint8_t v___x_496_; 
v___x_495_ = 48;
v___x_496_ = lean_uint8_dec_le(v___x_495_, v_c_449_);
if (v___x_496_ == 0)
{
goto v___jp_490_;
}
else
{
uint8_t v___x_497_; uint8_t v___x_498_; 
v___x_497_ = 57;
v___x_498_ = lean_uint8_dec_le(v_c_449_, v___x_497_);
if (v___x_498_ == 0)
{
goto v___jp_490_;
}
else
{
return v___x_498_;
}
}
v___jp_450_:
{
uint8_t v___x_451_; uint8_t v___x_452_; 
v___x_451_ = 45;
v___x_452_ = lean_uint8_dec_eq(v_c_449_, v___x_451_);
if (v___x_452_ == 0)
{
uint8_t v___x_453_; uint8_t v___x_454_; 
v___x_453_ = 46;
v___x_454_ = lean_uint8_dec_eq(v_c_449_, v___x_453_);
if (v___x_454_ == 0)
{
uint8_t v___x_455_; uint8_t v___x_456_; 
v___x_455_ = 95;
v___x_456_ = lean_uint8_dec_eq(v_c_449_, v___x_455_);
if (v___x_456_ == 0)
{
uint8_t v___x_457_; uint8_t v___x_458_; 
v___x_457_ = 126;
v___x_458_ = lean_uint8_dec_eq(v_c_449_, v___x_457_);
if (v___x_458_ == 0)
{
uint8_t v___x_459_; uint8_t v___x_460_; 
v___x_459_ = 33;
v___x_460_ = lean_uint8_dec_eq(v_c_449_, v___x_459_);
if (v___x_460_ == 0)
{
uint8_t v___x_461_; uint8_t v___x_462_; 
v___x_461_ = 36;
v___x_462_ = lean_uint8_dec_eq(v_c_449_, v___x_461_);
if (v___x_462_ == 0)
{
uint8_t v___x_463_; uint8_t v___x_464_; 
v___x_463_ = 38;
v___x_464_ = lean_uint8_dec_eq(v_c_449_, v___x_463_);
if (v___x_464_ == 0)
{
uint8_t v___x_465_; uint8_t v___x_466_; 
v___x_465_ = 39;
v___x_466_ = lean_uint8_dec_eq(v_c_449_, v___x_465_);
if (v___x_466_ == 0)
{
uint8_t v___x_467_; uint8_t v___x_468_; 
v___x_467_ = 40;
v___x_468_ = lean_uint8_dec_eq(v_c_449_, v___x_467_);
if (v___x_468_ == 0)
{
uint8_t v___x_469_; uint8_t v___x_470_; 
v___x_469_ = 41;
v___x_470_ = lean_uint8_dec_eq(v_c_449_, v___x_469_);
if (v___x_470_ == 0)
{
uint8_t v___x_471_; uint8_t v___x_472_; 
v___x_471_ = 42;
v___x_472_ = lean_uint8_dec_eq(v_c_449_, v___x_471_);
if (v___x_472_ == 0)
{
uint8_t v___x_473_; uint8_t v___x_474_; 
v___x_473_ = 43;
v___x_474_ = lean_uint8_dec_eq(v_c_449_, v___x_473_);
if (v___x_474_ == 0)
{
uint8_t v___x_475_; uint8_t v___x_476_; 
v___x_475_ = 44;
v___x_476_ = lean_uint8_dec_eq(v_c_449_, v___x_475_);
if (v___x_476_ == 0)
{
uint8_t v___x_477_; uint8_t v___x_478_; 
v___x_477_ = 59;
v___x_478_ = lean_uint8_dec_eq(v_c_449_, v___x_477_);
if (v___x_478_ == 0)
{
uint8_t v___x_479_; uint8_t v___x_480_; 
v___x_479_ = 61;
v___x_480_ = lean_uint8_dec_eq(v_c_449_, v___x_479_);
if (v___x_480_ == 0)
{
uint8_t v___x_481_; uint8_t v___x_482_; 
v___x_481_ = 58;
v___x_482_ = lean_uint8_dec_eq(v_c_449_, v___x_481_);
if (v___x_482_ == 0)
{
uint8_t v___x_483_; uint8_t v___x_484_; 
v___x_483_ = 64;
v___x_484_ = lean_uint8_dec_eq(v_c_449_, v___x_483_);
return v___x_484_;
}
else
{
return v___x_482_;
}
}
else
{
return v___x_480_;
}
}
else
{
return v___x_478_;
}
}
else
{
return v___x_476_;
}
}
else
{
return v___x_474_;
}
}
else
{
return v___x_472_;
}
}
else
{
return v___x_470_;
}
}
else
{
return v___x_468_;
}
}
else
{
return v___x_466_;
}
}
else
{
return v___x_464_;
}
}
else
{
return v___x_462_;
}
}
else
{
return v___x_460_;
}
}
else
{
return v___x_458_;
}
}
else
{
return v___x_456_;
}
}
else
{
return v___x_454_;
}
}
else
{
return v___x_452_;
}
}
v___jp_485_:
{
uint8_t v___x_486_; uint8_t v___x_487_; 
v___x_486_ = 65;
v___x_487_ = lean_uint8_dec_le(v___x_486_, v_c_449_);
if (v___x_487_ == 0)
{
goto v___jp_450_;
}
else
{
uint8_t v___x_488_; uint8_t v___x_489_; 
v___x_488_ = 90;
v___x_489_ = lean_uint8_dec_le(v_c_449_, v___x_488_);
if (v___x_489_ == 0)
{
goto v___jp_450_;
}
else
{
return v___x_489_;
}
}
}
v___jp_490_:
{
uint8_t v___x_491_; uint8_t v___x_492_; 
v___x_491_ = 97;
v___x_492_ = lean_uint8_dec_le(v___x_491_, v_c_449_);
if (v___x_492_ == 0)
{
goto v___jp_485_;
}
else
{
uint8_t v___x_493_; uint8_t v___x_494_; 
v___x_493_ = 122;
v___x_494_ = lean_uint8_dec_le(v_c_449_, v___x_493_);
if (v___x_494_ == 0)
{
goto v___jp_485_;
}
else
{
return v___x_494_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isPChar___boxed(lean_object* v_c_499_){
_start:
{
uint8_t v_c_boxed_500_; uint8_t v_res_501_; lean_object* v_r_502_; 
v_c_boxed_500_ = lean_unbox(v_c_499_);
v_res_501_ = l_Std_Http_Internal_Char_isPChar(v_c_boxed_500_);
v_r_502_ = lean_box(v_res_501_);
return v_r_502_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isQueryChar(uint8_t v_c_503_){
_start:
{
uint8_t v___x_553_; uint8_t v___x_554_; 
v___x_553_ = 48;
v___x_554_ = lean_uint8_dec_le(v___x_553_, v_c_503_);
if (v___x_554_ == 0)
{
goto v___jp_548_;
}
else
{
uint8_t v___x_555_; uint8_t v___x_556_; 
v___x_555_ = 57;
v___x_556_ = lean_uint8_dec_le(v_c_503_, v___x_555_);
if (v___x_556_ == 0)
{
goto v___jp_548_;
}
else
{
return v___x_556_;
}
}
v___jp_504_:
{
uint8_t v___x_505_; uint8_t v___x_506_; 
v___x_505_ = 45;
v___x_506_ = lean_uint8_dec_eq(v_c_503_, v___x_505_);
if (v___x_506_ == 0)
{
uint8_t v___x_507_; uint8_t v___x_508_; 
v___x_507_ = 46;
v___x_508_ = lean_uint8_dec_eq(v_c_503_, v___x_507_);
if (v___x_508_ == 0)
{
uint8_t v___x_509_; uint8_t v___x_510_; 
v___x_509_ = 95;
v___x_510_ = lean_uint8_dec_eq(v_c_503_, v___x_509_);
if (v___x_510_ == 0)
{
uint8_t v___x_511_; uint8_t v___x_512_; 
v___x_511_ = 126;
v___x_512_ = lean_uint8_dec_eq(v_c_503_, v___x_511_);
if (v___x_512_ == 0)
{
uint8_t v___x_513_; uint8_t v___x_514_; 
v___x_513_ = 33;
v___x_514_ = lean_uint8_dec_eq(v_c_503_, v___x_513_);
if (v___x_514_ == 0)
{
uint8_t v___x_515_; uint8_t v___x_516_; 
v___x_515_ = 36;
v___x_516_ = lean_uint8_dec_eq(v_c_503_, v___x_515_);
if (v___x_516_ == 0)
{
uint8_t v___x_517_; uint8_t v___x_518_; 
v___x_517_ = 38;
v___x_518_ = lean_uint8_dec_eq(v_c_503_, v___x_517_);
if (v___x_518_ == 0)
{
uint8_t v___x_519_; uint8_t v___x_520_; 
v___x_519_ = 39;
v___x_520_ = lean_uint8_dec_eq(v_c_503_, v___x_519_);
if (v___x_520_ == 0)
{
uint8_t v___x_521_; uint8_t v___x_522_; 
v___x_521_ = 40;
v___x_522_ = lean_uint8_dec_eq(v_c_503_, v___x_521_);
if (v___x_522_ == 0)
{
uint8_t v___x_523_; uint8_t v___x_524_; 
v___x_523_ = 41;
v___x_524_ = lean_uint8_dec_eq(v_c_503_, v___x_523_);
if (v___x_524_ == 0)
{
uint8_t v___x_525_; uint8_t v___x_526_; 
v___x_525_ = 42;
v___x_526_ = lean_uint8_dec_eq(v_c_503_, v___x_525_);
if (v___x_526_ == 0)
{
uint8_t v___x_527_; uint8_t v___x_528_; 
v___x_527_ = 43;
v___x_528_ = lean_uint8_dec_eq(v_c_503_, v___x_527_);
if (v___x_528_ == 0)
{
uint8_t v___x_529_; uint8_t v___x_530_; 
v___x_529_ = 44;
v___x_530_ = lean_uint8_dec_eq(v_c_503_, v___x_529_);
if (v___x_530_ == 0)
{
uint8_t v___x_531_; uint8_t v___x_532_; 
v___x_531_ = 59;
v___x_532_ = lean_uint8_dec_eq(v_c_503_, v___x_531_);
if (v___x_532_ == 0)
{
uint8_t v___x_533_; uint8_t v___x_534_; 
v___x_533_ = 61;
v___x_534_ = lean_uint8_dec_eq(v_c_503_, v___x_533_);
if (v___x_534_ == 0)
{
uint8_t v___x_535_; uint8_t v___x_536_; 
v___x_535_ = 58;
v___x_536_ = lean_uint8_dec_eq(v_c_503_, v___x_535_);
if (v___x_536_ == 0)
{
uint8_t v___x_537_; uint8_t v___x_538_; 
v___x_537_ = 64;
v___x_538_ = lean_uint8_dec_eq(v_c_503_, v___x_537_);
if (v___x_538_ == 0)
{
uint8_t v___x_539_; uint8_t v___x_540_; 
v___x_539_ = 47;
v___x_540_ = lean_uint8_dec_eq(v_c_503_, v___x_539_);
if (v___x_540_ == 0)
{
uint8_t v___x_541_; uint8_t v___x_542_; 
v___x_541_ = 63;
v___x_542_ = lean_uint8_dec_eq(v_c_503_, v___x_541_);
return v___x_542_;
}
else
{
return v___x_540_;
}
}
else
{
return v___x_538_;
}
}
else
{
return v___x_536_;
}
}
else
{
return v___x_534_;
}
}
else
{
return v___x_532_;
}
}
else
{
return v___x_530_;
}
}
else
{
return v___x_528_;
}
}
else
{
return v___x_526_;
}
}
else
{
return v___x_524_;
}
}
else
{
return v___x_522_;
}
}
else
{
return v___x_520_;
}
}
else
{
return v___x_518_;
}
}
else
{
return v___x_516_;
}
}
else
{
return v___x_514_;
}
}
else
{
return v___x_512_;
}
}
else
{
return v___x_510_;
}
}
else
{
return v___x_508_;
}
}
else
{
return v___x_506_;
}
}
v___jp_543_:
{
uint8_t v___x_544_; uint8_t v___x_545_; 
v___x_544_ = 65;
v___x_545_ = lean_uint8_dec_le(v___x_544_, v_c_503_);
if (v___x_545_ == 0)
{
goto v___jp_504_;
}
else
{
uint8_t v___x_546_; uint8_t v___x_547_; 
v___x_546_ = 90;
v___x_547_ = lean_uint8_dec_le(v_c_503_, v___x_546_);
if (v___x_547_ == 0)
{
goto v___jp_504_;
}
else
{
return v___x_547_;
}
}
}
v___jp_548_:
{
uint8_t v___x_549_; uint8_t v___x_550_; 
v___x_549_ = 97;
v___x_550_ = lean_uint8_dec_le(v___x_549_, v_c_503_);
if (v___x_550_ == 0)
{
goto v___jp_543_;
}
else
{
uint8_t v___x_551_; uint8_t v___x_552_; 
v___x_551_ = 122;
v___x_552_ = lean_uint8_dec_le(v_c_503_, v___x_551_);
if (v___x_552_ == 0)
{
goto v___jp_543_;
}
else
{
return v___x_552_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isQueryChar___boxed(lean_object* v_c_557_){
_start:
{
uint8_t v_c_boxed_558_; uint8_t v_res_559_; lean_object* v_r_560_; 
v_c_boxed_558_ = lean_unbox(v_c_557_);
v_res_559_ = l_Std_Http_Internal_Char_isQueryChar(v_c_boxed_558_);
v_r_560_ = lean_box(v_res_559_);
return v_r_560_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isFragmentChar(uint8_t v_c_561_){
_start:
{
uint8_t v___x_611_; uint8_t v___x_612_; 
v___x_611_ = 48;
v___x_612_ = lean_uint8_dec_le(v___x_611_, v_c_561_);
if (v___x_612_ == 0)
{
goto v___jp_606_;
}
else
{
uint8_t v___x_613_; uint8_t v___x_614_; 
v___x_613_ = 57;
v___x_614_ = lean_uint8_dec_le(v_c_561_, v___x_613_);
if (v___x_614_ == 0)
{
goto v___jp_606_;
}
else
{
return v___x_614_;
}
}
v___jp_562_:
{
uint8_t v___x_563_; uint8_t v___x_564_; 
v___x_563_ = 45;
v___x_564_ = lean_uint8_dec_eq(v_c_561_, v___x_563_);
if (v___x_564_ == 0)
{
uint8_t v___x_565_; uint8_t v___x_566_; 
v___x_565_ = 46;
v___x_566_ = lean_uint8_dec_eq(v_c_561_, v___x_565_);
if (v___x_566_ == 0)
{
uint8_t v___x_567_; uint8_t v___x_568_; 
v___x_567_ = 95;
v___x_568_ = lean_uint8_dec_eq(v_c_561_, v___x_567_);
if (v___x_568_ == 0)
{
uint8_t v___x_569_; uint8_t v___x_570_; 
v___x_569_ = 126;
v___x_570_ = lean_uint8_dec_eq(v_c_561_, v___x_569_);
if (v___x_570_ == 0)
{
uint8_t v___x_571_; uint8_t v___x_572_; 
v___x_571_ = 33;
v___x_572_ = lean_uint8_dec_eq(v_c_561_, v___x_571_);
if (v___x_572_ == 0)
{
uint8_t v___x_573_; uint8_t v___x_574_; 
v___x_573_ = 36;
v___x_574_ = lean_uint8_dec_eq(v_c_561_, v___x_573_);
if (v___x_574_ == 0)
{
uint8_t v___x_575_; uint8_t v___x_576_; 
v___x_575_ = 38;
v___x_576_ = lean_uint8_dec_eq(v_c_561_, v___x_575_);
if (v___x_576_ == 0)
{
uint8_t v___x_577_; uint8_t v___x_578_; 
v___x_577_ = 39;
v___x_578_ = lean_uint8_dec_eq(v_c_561_, v___x_577_);
if (v___x_578_ == 0)
{
uint8_t v___x_579_; uint8_t v___x_580_; 
v___x_579_ = 40;
v___x_580_ = lean_uint8_dec_eq(v_c_561_, v___x_579_);
if (v___x_580_ == 0)
{
uint8_t v___x_581_; uint8_t v___x_582_; 
v___x_581_ = 41;
v___x_582_ = lean_uint8_dec_eq(v_c_561_, v___x_581_);
if (v___x_582_ == 0)
{
uint8_t v___x_583_; uint8_t v___x_584_; 
v___x_583_ = 42;
v___x_584_ = lean_uint8_dec_eq(v_c_561_, v___x_583_);
if (v___x_584_ == 0)
{
uint8_t v___x_585_; uint8_t v___x_586_; 
v___x_585_ = 43;
v___x_586_ = lean_uint8_dec_eq(v_c_561_, v___x_585_);
if (v___x_586_ == 0)
{
uint8_t v___x_587_; uint8_t v___x_588_; 
v___x_587_ = 44;
v___x_588_ = lean_uint8_dec_eq(v_c_561_, v___x_587_);
if (v___x_588_ == 0)
{
uint8_t v___x_589_; uint8_t v___x_590_; 
v___x_589_ = 59;
v___x_590_ = lean_uint8_dec_eq(v_c_561_, v___x_589_);
if (v___x_590_ == 0)
{
uint8_t v___x_591_; uint8_t v___x_592_; 
v___x_591_ = 61;
v___x_592_ = lean_uint8_dec_eq(v_c_561_, v___x_591_);
if (v___x_592_ == 0)
{
uint8_t v___x_593_; uint8_t v___x_594_; 
v___x_593_ = 58;
v___x_594_ = lean_uint8_dec_eq(v_c_561_, v___x_593_);
if (v___x_594_ == 0)
{
uint8_t v___x_595_; uint8_t v___x_596_; 
v___x_595_ = 64;
v___x_596_ = lean_uint8_dec_eq(v_c_561_, v___x_595_);
if (v___x_596_ == 0)
{
uint8_t v___x_597_; uint8_t v___x_598_; 
v___x_597_ = 47;
v___x_598_ = lean_uint8_dec_eq(v_c_561_, v___x_597_);
if (v___x_598_ == 0)
{
uint8_t v___x_599_; uint8_t v___x_600_; 
v___x_599_ = 63;
v___x_600_ = lean_uint8_dec_eq(v_c_561_, v___x_599_);
return v___x_600_;
}
else
{
return v___x_598_;
}
}
else
{
return v___x_596_;
}
}
else
{
return v___x_594_;
}
}
else
{
return v___x_592_;
}
}
else
{
return v___x_590_;
}
}
else
{
return v___x_588_;
}
}
else
{
return v___x_586_;
}
}
else
{
return v___x_584_;
}
}
else
{
return v___x_582_;
}
}
else
{
return v___x_580_;
}
}
else
{
return v___x_578_;
}
}
else
{
return v___x_576_;
}
}
else
{
return v___x_574_;
}
}
else
{
return v___x_572_;
}
}
else
{
return v___x_570_;
}
}
else
{
return v___x_568_;
}
}
else
{
return v___x_566_;
}
}
else
{
return v___x_564_;
}
}
v___jp_601_:
{
uint8_t v___x_602_; uint8_t v___x_603_; 
v___x_602_ = 65;
v___x_603_ = lean_uint8_dec_le(v___x_602_, v_c_561_);
if (v___x_603_ == 0)
{
goto v___jp_562_;
}
else
{
uint8_t v___x_604_; uint8_t v___x_605_; 
v___x_604_ = 90;
v___x_605_ = lean_uint8_dec_le(v_c_561_, v___x_604_);
if (v___x_605_ == 0)
{
goto v___jp_562_;
}
else
{
return v___x_605_;
}
}
}
v___jp_606_:
{
uint8_t v___x_607_; uint8_t v___x_608_; 
v___x_607_ = 97;
v___x_608_ = lean_uint8_dec_le(v___x_607_, v_c_561_);
if (v___x_608_ == 0)
{
goto v___jp_601_;
}
else
{
uint8_t v___x_609_; uint8_t v___x_610_; 
v___x_609_ = 122;
v___x_610_ = lean_uint8_dec_le(v_c_561_, v___x_609_);
if (v___x_610_ == 0)
{
goto v___jp_601_;
}
else
{
return v___x_610_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isFragmentChar___boxed(lean_object* v_c_615_){
_start:
{
uint8_t v_c_boxed_616_; uint8_t v_res_617_; lean_object* v_r_618_; 
v_c_boxed_616_ = lean_unbox(v_c_615_);
v_res_617_ = l_Std_Http_Internal_Char_isFragmentChar(v_c_boxed_616_);
v_r_618_ = lean_box(v_res_617_);
return v_r_618_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isRequestTargetChar(uint8_t v_c_619_){
_start:
{
uint8_t v___x_675_; uint8_t v___x_676_; 
v___x_675_ = 48;
v___x_676_ = lean_uint8_dec_le(v___x_675_, v_c_619_);
if (v___x_676_ == 0)
{
goto v___jp_670_;
}
else
{
uint8_t v___x_677_; uint8_t v___x_678_; 
v___x_677_ = 57;
v___x_678_ = lean_uint8_dec_le(v_c_619_, v___x_677_);
if (v___x_678_ == 0)
{
goto v___jp_670_;
}
else
{
return v___x_678_;
}
}
v___jp_620_:
{
uint8_t v___x_621_; uint8_t v___x_622_; 
v___x_621_ = 45;
v___x_622_ = lean_uint8_dec_eq(v_c_619_, v___x_621_);
if (v___x_622_ == 0)
{
uint8_t v___x_623_; uint8_t v___x_624_; 
v___x_623_ = 46;
v___x_624_ = lean_uint8_dec_eq(v_c_619_, v___x_623_);
if (v___x_624_ == 0)
{
uint8_t v___x_625_; uint8_t v___x_626_; 
v___x_625_ = 95;
v___x_626_ = lean_uint8_dec_eq(v_c_619_, v___x_625_);
if (v___x_626_ == 0)
{
uint8_t v___x_627_; uint8_t v___x_628_; 
v___x_627_ = 126;
v___x_628_ = lean_uint8_dec_eq(v_c_619_, v___x_627_);
if (v___x_628_ == 0)
{
uint8_t v___x_629_; uint8_t v___x_630_; 
v___x_629_ = 33;
v___x_630_ = lean_uint8_dec_eq(v_c_619_, v___x_629_);
if (v___x_630_ == 0)
{
uint8_t v___x_631_; uint8_t v___x_632_; 
v___x_631_ = 36;
v___x_632_ = lean_uint8_dec_eq(v_c_619_, v___x_631_);
if (v___x_632_ == 0)
{
uint8_t v___x_633_; uint8_t v___x_634_; 
v___x_633_ = 38;
v___x_634_ = lean_uint8_dec_eq(v_c_619_, v___x_633_);
if (v___x_634_ == 0)
{
uint8_t v___x_635_; uint8_t v___x_636_; 
v___x_635_ = 39;
v___x_636_ = lean_uint8_dec_eq(v_c_619_, v___x_635_);
if (v___x_636_ == 0)
{
uint8_t v___x_637_; uint8_t v___x_638_; 
v___x_637_ = 40;
v___x_638_ = lean_uint8_dec_eq(v_c_619_, v___x_637_);
if (v___x_638_ == 0)
{
uint8_t v___x_639_; uint8_t v___x_640_; 
v___x_639_ = 41;
v___x_640_ = lean_uint8_dec_eq(v_c_619_, v___x_639_);
if (v___x_640_ == 0)
{
uint8_t v___x_641_; uint8_t v___x_642_; 
v___x_641_ = 42;
v___x_642_ = lean_uint8_dec_eq(v_c_619_, v___x_641_);
if (v___x_642_ == 0)
{
uint8_t v___x_643_; uint8_t v___x_644_; 
v___x_643_ = 43;
v___x_644_ = lean_uint8_dec_eq(v_c_619_, v___x_643_);
if (v___x_644_ == 0)
{
uint8_t v___x_645_; uint8_t v___x_646_; 
v___x_645_ = 44;
v___x_646_ = lean_uint8_dec_eq(v_c_619_, v___x_645_);
if (v___x_646_ == 0)
{
uint8_t v___x_647_; uint8_t v___x_648_; 
v___x_647_ = 59;
v___x_648_ = lean_uint8_dec_eq(v_c_619_, v___x_647_);
if (v___x_648_ == 0)
{
uint8_t v___x_649_; uint8_t v___x_650_; 
v___x_649_ = 61;
v___x_650_ = lean_uint8_dec_eq(v_c_619_, v___x_649_);
if (v___x_650_ == 0)
{
uint8_t v___x_651_; uint8_t v___x_652_; 
v___x_651_ = 58;
v___x_652_ = lean_uint8_dec_eq(v_c_619_, v___x_651_);
if (v___x_652_ == 0)
{
uint8_t v___x_653_; uint8_t v___x_654_; 
v___x_653_ = 64;
v___x_654_ = lean_uint8_dec_eq(v_c_619_, v___x_653_);
if (v___x_654_ == 0)
{
uint8_t v___x_655_; uint8_t v___x_656_; 
v___x_655_ = 47;
v___x_656_ = lean_uint8_dec_eq(v_c_619_, v___x_655_);
if (v___x_656_ == 0)
{
uint8_t v___x_657_; uint8_t v___x_658_; 
v___x_657_ = 63;
v___x_658_ = lean_uint8_dec_eq(v_c_619_, v___x_657_);
if (v___x_658_ == 0)
{
uint8_t v___x_659_; uint8_t v___x_660_; 
v___x_659_ = 37;
v___x_660_ = lean_uint8_dec_eq(v_c_619_, v___x_659_);
if (v___x_660_ == 0)
{
uint8_t v___x_661_; uint8_t v___x_662_; 
v___x_661_ = 91;
v___x_662_ = lean_uint8_dec_eq(v_c_619_, v___x_661_);
if (v___x_662_ == 0)
{
uint8_t v___x_663_; uint8_t v___x_664_; 
v___x_663_ = 93;
v___x_664_ = lean_uint8_dec_eq(v_c_619_, v___x_663_);
return v___x_664_;
}
else
{
return v___x_662_;
}
}
else
{
return v___x_660_;
}
}
else
{
return v___x_658_;
}
}
else
{
return v___x_656_;
}
}
else
{
return v___x_654_;
}
}
else
{
return v___x_652_;
}
}
else
{
return v___x_650_;
}
}
else
{
return v___x_648_;
}
}
else
{
return v___x_646_;
}
}
else
{
return v___x_644_;
}
}
else
{
return v___x_642_;
}
}
else
{
return v___x_640_;
}
}
else
{
return v___x_638_;
}
}
else
{
return v___x_636_;
}
}
else
{
return v___x_634_;
}
}
else
{
return v___x_632_;
}
}
else
{
return v___x_630_;
}
}
else
{
return v___x_628_;
}
}
else
{
return v___x_626_;
}
}
else
{
return v___x_624_;
}
}
else
{
return v___x_622_;
}
}
v___jp_665_:
{
uint8_t v___x_666_; uint8_t v___x_667_; 
v___x_666_ = 65;
v___x_667_ = lean_uint8_dec_le(v___x_666_, v_c_619_);
if (v___x_667_ == 0)
{
goto v___jp_620_;
}
else
{
uint8_t v___x_668_; uint8_t v___x_669_; 
v___x_668_ = 90;
v___x_669_ = lean_uint8_dec_le(v_c_619_, v___x_668_);
if (v___x_669_ == 0)
{
goto v___jp_620_;
}
else
{
return v___x_669_;
}
}
}
v___jp_670_:
{
uint8_t v___x_671_; uint8_t v___x_672_; 
v___x_671_ = 97;
v___x_672_ = lean_uint8_dec_le(v___x_671_, v_c_619_);
if (v___x_672_ == 0)
{
goto v___jp_665_;
}
else
{
uint8_t v___x_673_; uint8_t v___x_674_; 
v___x_673_ = 122;
v___x_674_ = lean_uint8_dec_le(v_c_619_, v___x_673_);
if (v___x_674_ == 0)
{
goto v___jp_665_;
}
else
{
return v___x_674_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isRequestTargetChar___boxed(lean_object* v_c_679_){
_start:
{
uint8_t v_c_boxed_680_; uint8_t v_res_681_; lean_object* v_r_682_; 
v_c_boxed_680_ = lean_unbox(v_c_679_);
v_res_681_ = l_Std_Http_Internal_Char_isRequestTargetChar(v_c_boxed_680_);
v_r_682_ = lean_box(v_res_681_);
return v_r_682_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isUserInfoChar(uint8_t v_c_683_){
_start:
{
uint8_t v___x_727_; uint8_t v___x_728_; 
v___x_727_ = 48;
v___x_728_ = lean_uint8_dec_le(v___x_727_, v_c_683_);
if (v___x_728_ == 0)
{
goto v___jp_722_;
}
else
{
uint8_t v___x_729_; uint8_t v___x_730_; 
v___x_729_ = 57;
v___x_730_ = lean_uint8_dec_le(v_c_683_, v___x_729_);
if (v___x_730_ == 0)
{
goto v___jp_722_;
}
else
{
return v___x_730_;
}
}
v___jp_684_:
{
uint8_t v___x_685_; uint8_t v___x_686_; 
v___x_685_ = 45;
v___x_686_ = lean_uint8_dec_eq(v_c_683_, v___x_685_);
if (v___x_686_ == 0)
{
uint8_t v___x_687_; uint8_t v___x_688_; 
v___x_687_ = 46;
v___x_688_ = lean_uint8_dec_eq(v_c_683_, v___x_687_);
if (v___x_688_ == 0)
{
uint8_t v___x_689_; uint8_t v___x_690_; 
v___x_689_ = 95;
v___x_690_ = lean_uint8_dec_eq(v_c_683_, v___x_689_);
if (v___x_690_ == 0)
{
uint8_t v___x_691_; uint8_t v___x_692_; 
v___x_691_ = 126;
v___x_692_ = lean_uint8_dec_eq(v_c_683_, v___x_691_);
if (v___x_692_ == 0)
{
uint8_t v___x_693_; uint8_t v___x_694_; 
v___x_693_ = 33;
v___x_694_ = lean_uint8_dec_eq(v_c_683_, v___x_693_);
if (v___x_694_ == 0)
{
uint8_t v___x_695_; uint8_t v___x_696_; 
v___x_695_ = 36;
v___x_696_ = lean_uint8_dec_eq(v_c_683_, v___x_695_);
if (v___x_696_ == 0)
{
uint8_t v___x_697_; uint8_t v___x_698_; 
v___x_697_ = 38;
v___x_698_ = lean_uint8_dec_eq(v_c_683_, v___x_697_);
if (v___x_698_ == 0)
{
uint8_t v___x_699_; uint8_t v___x_700_; 
v___x_699_ = 39;
v___x_700_ = lean_uint8_dec_eq(v_c_683_, v___x_699_);
if (v___x_700_ == 0)
{
uint8_t v___x_701_; uint8_t v___x_702_; 
v___x_701_ = 40;
v___x_702_ = lean_uint8_dec_eq(v_c_683_, v___x_701_);
if (v___x_702_ == 0)
{
uint8_t v___x_703_; uint8_t v___x_704_; 
v___x_703_ = 41;
v___x_704_ = lean_uint8_dec_eq(v_c_683_, v___x_703_);
if (v___x_704_ == 0)
{
uint8_t v___x_705_; uint8_t v___x_706_; 
v___x_705_ = 42;
v___x_706_ = lean_uint8_dec_eq(v_c_683_, v___x_705_);
if (v___x_706_ == 0)
{
uint8_t v___x_707_; uint8_t v___x_708_; 
v___x_707_ = 43;
v___x_708_ = lean_uint8_dec_eq(v_c_683_, v___x_707_);
if (v___x_708_ == 0)
{
uint8_t v___x_709_; uint8_t v___x_710_; 
v___x_709_ = 44;
v___x_710_ = lean_uint8_dec_eq(v_c_683_, v___x_709_);
if (v___x_710_ == 0)
{
uint8_t v___x_711_; uint8_t v___x_712_; 
v___x_711_ = 59;
v___x_712_ = lean_uint8_dec_eq(v_c_683_, v___x_711_);
if (v___x_712_ == 0)
{
uint8_t v___x_713_; uint8_t v___x_714_; 
v___x_713_ = 61;
v___x_714_ = lean_uint8_dec_eq(v_c_683_, v___x_713_);
if (v___x_714_ == 0)
{
uint8_t v___x_715_; uint8_t v___x_716_; 
v___x_715_ = 58;
v___x_716_ = lean_uint8_dec_eq(v_c_683_, v___x_715_);
return v___x_716_;
}
else
{
return v___x_714_;
}
}
else
{
return v___x_712_;
}
}
else
{
return v___x_710_;
}
}
else
{
return v___x_708_;
}
}
else
{
return v___x_706_;
}
}
else
{
return v___x_704_;
}
}
else
{
return v___x_702_;
}
}
else
{
return v___x_700_;
}
}
else
{
return v___x_698_;
}
}
else
{
return v___x_696_;
}
}
else
{
return v___x_694_;
}
}
else
{
return v___x_692_;
}
}
else
{
return v___x_690_;
}
}
else
{
return v___x_688_;
}
}
else
{
return v___x_686_;
}
}
v___jp_717_:
{
uint8_t v___x_718_; uint8_t v___x_719_; 
v___x_718_ = 65;
v___x_719_ = lean_uint8_dec_le(v___x_718_, v_c_683_);
if (v___x_719_ == 0)
{
goto v___jp_684_;
}
else
{
uint8_t v___x_720_; uint8_t v___x_721_; 
v___x_720_ = 90;
v___x_721_ = lean_uint8_dec_le(v_c_683_, v___x_720_);
if (v___x_721_ == 0)
{
goto v___jp_684_;
}
else
{
return v___x_721_;
}
}
}
v___jp_722_:
{
uint8_t v___x_723_; uint8_t v___x_724_; 
v___x_723_ = 97;
v___x_724_ = lean_uint8_dec_le(v___x_723_, v_c_683_);
if (v___x_724_ == 0)
{
goto v___jp_717_;
}
else
{
uint8_t v___x_725_; uint8_t v___x_726_; 
v___x_725_ = 122;
v___x_726_ = lean_uint8_dec_le(v_c_683_, v___x_725_);
if (v___x_726_ == 0)
{
goto v___jp_717_;
}
else
{
return v___x_726_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isUserInfoChar___boxed(lean_object* v_c_731_){
_start:
{
uint8_t v_c_boxed_732_; uint8_t v_res_733_; lean_object* v_r_734_; 
v_c_boxed_732_ = lean_unbox(v_c_731_);
v_res_733_ = l_Std_Http_Internal_Char_isUserInfoChar(v_c_boxed_732_);
v_r_734_ = lean_box(v_res_733_);
return v_r_734_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isQueryDataChar(uint8_t v_c_735_){
_start:
{
uint8_t v___x_790_; uint8_t v___x_791_; 
v___x_790_ = 48;
v___x_791_ = lean_uint8_dec_le(v___x_790_, v_c_735_);
if (v___x_791_ == 0)
{
goto v___jp_785_;
}
else
{
uint8_t v___x_792_; uint8_t v___x_793_; 
v___x_792_ = 57;
v___x_793_ = lean_uint8_dec_le(v_c_735_, v___x_792_);
if (v___x_793_ == 0)
{
goto v___jp_785_;
}
else
{
goto v___jp_736_;
}
}
v___jp_736_:
{
uint8_t v___x_737_; uint8_t v___x_738_; 
v___x_737_ = 38;
v___x_738_ = lean_uint8_dec_eq(v_c_735_, v___x_737_);
if (v___x_738_ == 0)
{
uint8_t v___x_739_; 
v___x_739_ = 1;
return v___x_739_;
}
else
{
uint8_t v___x_740_; 
v___x_740_ = 0;
return v___x_740_;
}
}
v___jp_741_:
{
uint8_t v___x_742_; uint8_t v___x_743_; 
v___x_742_ = 45;
v___x_743_ = lean_uint8_dec_eq(v_c_735_, v___x_742_);
if (v___x_743_ == 0)
{
uint8_t v___x_744_; uint8_t v___x_745_; 
v___x_744_ = 46;
v___x_745_ = lean_uint8_dec_eq(v_c_735_, v___x_744_);
if (v___x_745_ == 0)
{
uint8_t v___x_746_; uint8_t v___x_747_; 
v___x_746_ = 95;
v___x_747_ = lean_uint8_dec_eq(v_c_735_, v___x_746_);
if (v___x_747_ == 0)
{
uint8_t v___x_748_; uint8_t v___x_749_; 
v___x_748_ = 126;
v___x_749_ = lean_uint8_dec_eq(v_c_735_, v___x_748_);
if (v___x_749_ == 0)
{
uint8_t v___x_750_; uint8_t v___x_751_; 
v___x_750_ = 33;
v___x_751_ = lean_uint8_dec_eq(v_c_735_, v___x_750_);
if (v___x_751_ == 0)
{
uint8_t v___x_752_; uint8_t v___x_753_; 
v___x_752_ = 36;
v___x_753_ = lean_uint8_dec_eq(v_c_735_, v___x_752_);
if (v___x_753_ == 0)
{
uint8_t v___x_754_; uint8_t v___x_755_; 
v___x_754_ = 38;
v___x_755_ = lean_uint8_dec_eq(v_c_735_, v___x_754_);
if (v___x_755_ == 0)
{
uint8_t v___x_756_; uint8_t v___x_757_; 
v___x_756_ = 39;
v___x_757_ = lean_uint8_dec_eq(v_c_735_, v___x_756_);
if (v___x_757_ == 0)
{
uint8_t v___x_758_; uint8_t v___x_759_; 
v___x_758_ = 40;
v___x_759_ = lean_uint8_dec_eq(v_c_735_, v___x_758_);
if (v___x_759_ == 0)
{
uint8_t v___x_760_; uint8_t v___x_761_; 
v___x_760_ = 41;
v___x_761_ = lean_uint8_dec_eq(v_c_735_, v___x_760_);
if (v___x_761_ == 0)
{
uint8_t v___x_762_; uint8_t v___x_763_; 
v___x_762_ = 42;
v___x_763_ = lean_uint8_dec_eq(v_c_735_, v___x_762_);
if (v___x_763_ == 0)
{
uint8_t v___x_764_; uint8_t v___x_765_; 
v___x_764_ = 43;
v___x_765_ = lean_uint8_dec_eq(v_c_735_, v___x_764_);
if (v___x_765_ == 0)
{
uint8_t v___x_766_; uint8_t v___x_767_; 
v___x_766_ = 44;
v___x_767_ = lean_uint8_dec_eq(v_c_735_, v___x_766_);
if (v___x_767_ == 0)
{
uint8_t v___x_768_; uint8_t v___x_769_; 
v___x_768_ = 59;
v___x_769_ = lean_uint8_dec_eq(v_c_735_, v___x_768_);
if (v___x_769_ == 0)
{
uint8_t v___x_770_; uint8_t v___x_771_; 
v___x_770_ = 61;
v___x_771_ = lean_uint8_dec_eq(v_c_735_, v___x_770_);
if (v___x_771_ == 0)
{
uint8_t v___x_772_; uint8_t v___x_773_; 
v___x_772_ = 58;
v___x_773_ = lean_uint8_dec_eq(v_c_735_, v___x_772_);
if (v___x_773_ == 0)
{
uint8_t v___x_774_; uint8_t v___x_775_; 
v___x_774_ = 64;
v___x_775_ = lean_uint8_dec_eq(v_c_735_, v___x_774_);
if (v___x_775_ == 0)
{
uint8_t v___x_776_; uint8_t v___x_777_; 
v___x_776_ = 47;
v___x_777_ = lean_uint8_dec_eq(v_c_735_, v___x_776_);
if (v___x_777_ == 0)
{
uint8_t v___x_778_; uint8_t v___x_779_; 
v___x_778_ = 63;
v___x_779_ = lean_uint8_dec_eq(v_c_735_, v___x_778_);
if (v___x_779_ == 0)
{
return v___x_779_;
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
else
{
goto v___jp_736_;
}
}
v___jp_780_:
{
uint8_t v___x_781_; uint8_t v___x_782_; 
v___x_781_ = 65;
v___x_782_ = lean_uint8_dec_le(v___x_781_, v_c_735_);
if (v___x_782_ == 0)
{
goto v___jp_741_;
}
else
{
uint8_t v___x_783_; uint8_t v___x_784_; 
v___x_783_ = 90;
v___x_784_ = lean_uint8_dec_le(v_c_735_, v___x_783_);
if (v___x_784_ == 0)
{
goto v___jp_741_;
}
else
{
goto v___jp_736_;
}
}
}
v___jp_785_:
{
uint8_t v___x_786_; uint8_t v___x_787_; 
v___x_786_ = 97;
v___x_787_ = lean_uint8_dec_le(v___x_786_, v_c_735_);
if (v___x_787_ == 0)
{
goto v___jp_780_;
}
else
{
uint8_t v___x_788_; uint8_t v___x_789_; 
v___x_788_ = 122;
v___x_789_ = lean_uint8_dec_le(v_c_735_, v___x_788_);
if (v___x_789_ == 0)
{
goto v___jp_780_;
}
else
{
goto v___jp_736_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isQueryDataChar___boxed(lean_object* v_c_794_){
_start:
{
uint8_t v_c_boxed_795_; uint8_t v_res_796_; lean_object* v_r_797_; 
v_c_boxed_795_ = lean_unbox(v_c_794_);
v_res_796_ = l_Std_Http_Internal_Char_isQueryDataChar(v_c_boxed_795_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
LEAN_EXPORT uint8_t l_Std_Http_Internal_Char_isQueryNameChar(uint8_t v_c_798_){
_start:
{
uint8_t v___x_855_; uint8_t v___x_856_; 
v___x_855_ = 48;
v___x_856_ = lean_uint8_dec_le(v___x_855_, v_c_798_);
if (v___x_856_ == 0)
{
goto v___jp_850_;
}
else
{
uint8_t v___x_857_; uint8_t v___x_858_; 
v___x_857_ = 57;
v___x_858_ = lean_uint8_dec_le(v_c_798_, v___x_857_);
if (v___x_858_ == 0)
{
goto v___jp_850_;
}
else
{
goto v___jp_799_;
}
}
v___jp_799_:
{
uint8_t v___x_800_; uint8_t v___x_801_; 
v___x_800_ = 38;
v___x_801_ = lean_uint8_dec_eq(v_c_798_, v___x_800_);
if (v___x_801_ == 0)
{
uint8_t v___x_802_; uint8_t v___x_803_; 
v___x_802_ = 61;
v___x_803_ = lean_uint8_dec_eq(v_c_798_, v___x_802_);
if (v___x_803_ == 0)
{
uint8_t v___x_804_; 
v___x_804_ = 1;
return v___x_804_;
}
else
{
return v___x_801_;
}
}
else
{
uint8_t v___x_805_; 
v___x_805_ = 0;
return v___x_805_;
}
}
v___jp_806_:
{
uint8_t v___x_807_; uint8_t v___x_808_; 
v___x_807_ = 45;
v___x_808_ = lean_uint8_dec_eq(v_c_798_, v___x_807_);
if (v___x_808_ == 0)
{
uint8_t v___x_809_; uint8_t v___x_810_; 
v___x_809_ = 46;
v___x_810_ = lean_uint8_dec_eq(v_c_798_, v___x_809_);
if (v___x_810_ == 0)
{
uint8_t v___x_811_; uint8_t v___x_812_; 
v___x_811_ = 95;
v___x_812_ = lean_uint8_dec_eq(v_c_798_, v___x_811_);
if (v___x_812_ == 0)
{
uint8_t v___x_813_; uint8_t v___x_814_; 
v___x_813_ = 126;
v___x_814_ = lean_uint8_dec_eq(v_c_798_, v___x_813_);
if (v___x_814_ == 0)
{
uint8_t v___x_815_; uint8_t v___x_816_; 
v___x_815_ = 33;
v___x_816_ = lean_uint8_dec_eq(v_c_798_, v___x_815_);
if (v___x_816_ == 0)
{
uint8_t v___x_817_; uint8_t v___x_818_; 
v___x_817_ = 36;
v___x_818_ = lean_uint8_dec_eq(v_c_798_, v___x_817_);
if (v___x_818_ == 0)
{
uint8_t v___x_819_; uint8_t v___x_820_; 
v___x_819_ = 38;
v___x_820_ = lean_uint8_dec_eq(v_c_798_, v___x_819_);
if (v___x_820_ == 0)
{
uint8_t v___x_821_; uint8_t v___x_822_; 
v___x_821_ = 39;
v___x_822_ = lean_uint8_dec_eq(v_c_798_, v___x_821_);
if (v___x_822_ == 0)
{
uint8_t v___x_823_; uint8_t v___x_824_; 
v___x_823_ = 40;
v___x_824_ = lean_uint8_dec_eq(v_c_798_, v___x_823_);
if (v___x_824_ == 0)
{
uint8_t v___x_825_; uint8_t v___x_826_; 
v___x_825_ = 41;
v___x_826_ = lean_uint8_dec_eq(v_c_798_, v___x_825_);
if (v___x_826_ == 0)
{
uint8_t v___x_827_; uint8_t v___x_828_; 
v___x_827_ = 42;
v___x_828_ = lean_uint8_dec_eq(v_c_798_, v___x_827_);
if (v___x_828_ == 0)
{
uint8_t v___x_829_; uint8_t v___x_830_; 
v___x_829_ = 43;
v___x_830_ = lean_uint8_dec_eq(v_c_798_, v___x_829_);
if (v___x_830_ == 0)
{
uint8_t v___x_831_; uint8_t v___x_832_; 
v___x_831_ = 44;
v___x_832_ = lean_uint8_dec_eq(v_c_798_, v___x_831_);
if (v___x_832_ == 0)
{
uint8_t v___x_833_; uint8_t v___x_834_; 
v___x_833_ = 59;
v___x_834_ = lean_uint8_dec_eq(v_c_798_, v___x_833_);
if (v___x_834_ == 0)
{
uint8_t v___x_835_; uint8_t v___x_836_; 
v___x_835_ = 61;
v___x_836_ = lean_uint8_dec_eq(v_c_798_, v___x_835_);
if (v___x_836_ == 0)
{
uint8_t v___x_837_; uint8_t v___x_838_; 
v___x_837_ = 58;
v___x_838_ = lean_uint8_dec_eq(v_c_798_, v___x_837_);
if (v___x_838_ == 0)
{
uint8_t v___x_839_; uint8_t v___x_840_; 
v___x_839_ = 64;
v___x_840_ = lean_uint8_dec_eq(v_c_798_, v___x_839_);
if (v___x_840_ == 0)
{
uint8_t v___x_841_; uint8_t v___x_842_; 
v___x_841_ = 47;
v___x_842_ = lean_uint8_dec_eq(v_c_798_, v___x_841_);
if (v___x_842_ == 0)
{
uint8_t v___x_843_; uint8_t v___x_844_; 
v___x_843_ = 63;
v___x_844_ = lean_uint8_dec_eq(v_c_798_, v___x_843_);
if (v___x_844_ == 0)
{
return v___x_844_;
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
else
{
goto v___jp_799_;
}
}
v___jp_845_:
{
uint8_t v___x_846_; uint8_t v___x_847_; 
v___x_846_ = 65;
v___x_847_ = lean_uint8_dec_le(v___x_846_, v_c_798_);
if (v___x_847_ == 0)
{
goto v___jp_806_;
}
else
{
uint8_t v___x_848_; uint8_t v___x_849_; 
v___x_848_ = 90;
v___x_849_ = lean_uint8_dec_le(v_c_798_, v___x_848_);
if (v___x_849_ == 0)
{
goto v___jp_806_;
}
else
{
goto v___jp_799_;
}
}
}
v___jp_850_:
{
uint8_t v___x_851_; uint8_t v___x_852_; 
v___x_851_ = 97;
v___x_852_ = lean_uint8_dec_le(v___x_851_, v_c_798_);
if (v___x_852_ == 0)
{
goto v___jp_845_;
}
else
{
uint8_t v___x_853_; uint8_t v___x_854_; 
v___x_853_ = 122;
v___x_854_ = lean_uint8_dec_le(v_c_798_, v___x_853_);
if (v___x_854_ == 0)
{
goto v___jp_845_;
}
else
{
goto v___jp_799_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_Http_Internal_Char_isQueryNameChar___boxed(lean_object* v_c_859_){
_start:
{
uint8_t v_c_boxed_860_; uint8_t v_res_861_; lean_object* v_r_862_; 
v_c_boxed_860_ = lean_unbox(v_c_859_);
v_res_861_ = l_Std_Http_Internal_Char_isQueryNameChar(v_c_boxed_860_);
v_r_862_ = lean_box(v_res_861_);
return v_r_862_;
}
}
lean_object* runtime_initialize_Init_Data_Char(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Std_Http_Internal_Char(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Std_Http_Internal_Char(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Char(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_Int_Basic(uint8_t builtin);
lean_object* initialize_Init_Grind(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Std_Http_Internal_Char(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Int_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Std_Http_Internal_Char(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Std_Http_Internal_Char(builtin);
}
#ifdef __cplusplus
}
#endif
