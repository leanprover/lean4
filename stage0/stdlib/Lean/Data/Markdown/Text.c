// Lean compiler output
// Module: Lean.Data.Markdown.Text
// Imports: public import Init.Prelude import Init.While import Init.Data.String.Basic import Init.Data.String.Slice.Basic import Init.Data.String.Length public import Init.Data.String.Subslice import Lean.Data.Html.CharRef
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
uint32_t l_Char_ofNat(lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Html_numericCharacterReference_x3f(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Html_namedCharacterReference_x3f(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_le(uint32_t, uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_isAsciiControl(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_isAsciiControl___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_isAsciiPunctuation(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_isAsciiPunctuation___boxed(lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Markdown_characterReference_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Markdown_characterReference_x3f_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_Markdown_characterReference_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_Markdown_characterReference_x3f___closed__0 = (const lean_object*)&l_Lean_Markdown_characterReference_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_characterReference_x3f___closed__1___boxed__const__1;
static lean_once_cell_t l_Lean_Markdown_characterReference_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Markdown_characterReference_x3f___closed__1;
LEAN_EXPORT lean_object* l_Lean_Markdown_characterReference_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_characterReference_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_isCharacterReferenceChar(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_isCharacterReferenceChar___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_Text_0__Lean_Markdown_maxCharacterReferenceLength;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_decodeCharacterReference_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Markdown_decodeText___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Markdown_characterReference_x3f___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Markdown_decodeText___closed__0 = (const lean_object*)&l_Lean_Markdown_decodeText___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_decodeText(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_isAsciiControl(uint32_t v_c_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; uint8_t v___x_4_; 
v___x_2_ = lean_uint32_to_nat(v_c_1_);
v___x_3_ = lean_unsigned_to_nat(32u);
v___x_4_ = lean_nat_dec_lt(v___x_2_, v___x_3_);
if (v___x_4_ == 0)
{
lean_object* v___x_5_; uint8_t v___x_6_; 
v___x_5_ = lean_unsigned_to_nat(127u);
v___x_6_ = lean_nat_dec_eq(v___x_2_, v___x_5_);
lean_dec(v___x_2_);
return v___x_6_;
}
else
{
lean_dec(v___x_2_);
return v___x_4_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isAsciiControl___boxed(lean_object* v_c_7_){
_start:
{
uint32_t v_c_boxed_8_; uint8_t v_res_9_; lean_object* v_r_10_; 
v_c_boxed_8_ = lean_unbox_uint32(v_c_7_);
lean_dec(v_c_7_);
v_res_9_ = l_Lean_Markdown_isAsciiControl(v_c_boxed_8_);
v_r_10_ = lean_box(v_res_9_);
return v_r_10_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_isAsciiPunctuation(uint32_t v_c_11_){
_start:
{
lean_object* v_n_12_; lean_object* v___x_28_; uint8_t v___x_29_; 
v_n_12_ = lean_uint32_to_nat(v_c_11_);
v___x_28_ = lean_unsigned_to_nat(33u);
v___x_29_ = lean_nat_dec_le(v___x_28_, v_n_12_);
if (v___x_29_ == 0)
{
goto v___jp_23_;
}
else
{
lean_object* v___x_30_; uint8_t v___x_31_; 
v___x_30_ = lean_unsigned_to_nat(47u);
v___x_31_ = lean_nat_dec_le(v_n_12_, v___x_30_);
if (v___x_31_ == 0)
{
goto v___jp_23_;
}
else
{
lean_dec(v_n_12_);
return v___x_31_;
}
}
v___jp_13_:
{
lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_14_ = lean_unsigned_to_nat(123u);
v___x_15_ = lean_nat_dec_le(v___x_14_, v_n_12_);
if (v___x_15_ == 0)
{
lean_dec(v_n_12_);
return v___x_15_;
}
else
{
lean_object* v___x_16_; uint8_t v___x_17_; 
v___x_16_ = lean_unsigned_to_nat(126u);
v___x_17_ = lean_nat_dec_le(v_n_12_, v___x_16_);
lean_dec(v_n_12_);
return v___x_17_;
}
}
v___jp_18_:
{
lean_object* v___x_19_; uint8_t v___x_20_; 
v___x_19_ = lean_unsigned_to_nat(91u);
v___x_20_ = lean_nat_dec_le(v___x_19_, v_n_12_);
if (v___x_20_ == 0)
{
goto v___jp_13_;
}
else
{
lean_object* v___x_21_; uint8_t v___x_22_; 
v___x_21_ = lean_unsigned_to_nat(96u);
v___x_22_ = lean_nat_dec_le(v_n_12_, v___x_21_);
if (v___x_22_ == 0)
{
goto v___jp_13_;
}
else
{
lean_dec(v_n_12_);
return v___x_22_;
}
}
}
v___jp_23_:
{
lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_24_ = lean_unsigned_to_nat(58u);
v___x_25_ = lean_nat_dec_le(v___x_24_, v_n_12_);
if (v___x_25_ == 0)
{
goto v___jp_18_;
}
else
{
lean_object* v___x_26_; uint8_t v___x_27_; 
v___x_26_ = lean_unsigned_to_nat(64u);
v___x_27_ = lean_nat_dec_le(v_n_12_, v___x_26_);
if (v___x_27_ == 0)
{
goto v___jp_18_;
}
else
{
lean_dec(v_n_12_);
return v___x_27_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isAsciiPunctuation___boxed(lean_object* v_c_32_){
_start:
{
uint32_t v_c_boxed_33_; uint8_t v_res_34_; lean_object* v_r_35_; 
v_c_boxed_33_ = lean_unbox_uint32(v_c_32_);
lean_dec(v_c_32_);
v_res_34_ = l_Lean_Markdown_isAsciiPunctuation(v_c_boxed_33_);
v_r_35_ = lean_box(v_res_34_);
return v_r_35_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Markdown_characterReference_x3f_spec__0(lean_object* v_x_36_, lean_object* v_x_37_){
_start:
{
if (lean_obj_tag(v_x_36_) == 0)
{
if (lean_obj_tag(v_x_37_) == 0)
{
uint8_t v___x_38_; 
v___x_38_ = 1;
return v___x_38_;
}
else
{
uint8_t v___x_39_; 
v___x_39_ = 0;
return v___x_39_;
}
}
else
{
if (lean_obj_tag(v_x_37_) == 0)
{
uint8_t v___x_40_; 
v___x_40_ = 0;
return v___x_40_;
}
else
{
lean_object* v_val_41_; lean_object* v_val_42_; uint32_t v___x_43_; uint32_t v___x_44_; uint8_t v___x_45_; 
v_val_41_ = lean_ctor_get(v_x_36_, 0);
v_val_42_ = lean_ctor_get(v_x_37_, 0);
v___x_43_ = lean_unbox_uint32(v_val_41_);
v___x_44_ = lean_unbox_uint32(v_val_42_);
v___x_45_ = lean_uint32_dec_eq(v___x_43_, v___x_44_);
return v___x_45_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Markdown_characterReference_x3f_spec__0___boxed(lean_object* v_x_46_, lean_object* v_x_47_){
_start:
{
uint8_t v_res_48_; lean_object* v_r_49_; 
v_res_48_ = l_instBEqOption_beq___at___00Lean_Markdown_characterReference_x3f_spec__0(v_x_46_, v_x_47_);
lean_dec(v_x_47_);
lean_dec(v_x_46_);
v_r_49_ = lean_box(v_res_48_);
return v_r_49_;
}
}
static lean_object* _init_l_Lean_Markdown_characterReference_x3f___closed__1___boxed__const__1(void){
_start:
{
uint32_t v___x_51_; lean_object* v___x_52_; 
v___x_51_ = 35;
v___x_52_ = lean_box_uint32(v___x_51_);
return v___x_52_;
}
}
static lean_object* _init_l_Lean_Markdown_characterReference_x3f___closed__1(void){
_start:
{
lean_object* v___x_53_; lean_object* v___x_54_; 
v___x_53_ = l_Lean_Markdown_characterReference_x3f___closed__1___boxed__const__1;
v___x_54_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_54_, 0, v___x_53_);
return v___x_54_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_characterReference_x3f(lean_object* v_s_55_, lean_object* v_body_56_){
_start:
{
lean_object* v___y_58_; lean_object* v_startInclusive_65_; lean_object* v_endExclusive_66_; lean_object* v_str_67_; lean_object* v_startInclusive_68_; lean_object* v___x_70_; uint8_t v_isShared_71_; uint8_t v_isSharedCheck_131_; 
v_startInclusive_65_ = lean_ctor_get(v_body_56_, 0);
v_endExclusive_66_ = lean_ctor_get(v_body_56_, 1);
v_str_67_ = lean_ctor_get(v_s_55_, 0);
v_startInclusive_68_ = lean_ctor_get(v_s_55_, 1);
v_isSharedCheck_131_ = !lean_is_exclusive(v_s_55_);
if (v_isSharedCheck_131_ == 0)
{
lean_object* v_unused_132_; 
v_unused_132_ = lean_ctor_get(v_s_55_, 2);
lean_dec(v_unused_132_);
v___x_70_ = v_s_55_;
v_isShared_71_ = v_isSharedCheck_131_;
goto v_resetjp_69_;
}
else
{
lean_inc(v_startInclusive_68_);
lean_inc(v_str_67_);
lean_dec(v_s_55_);
v___x_70_ = lean_box(0);
v_isShared_71_ = v_isSharedCheck_131_;
goto v_resetjp_69_;
}
v___jp_57_:
{
uint32_t v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_59_ = l_Char_ofNat(v___y_58_);
lean_dec(v___y_58_);
v___x_60_ = ((lean_object*)(l_Lean_Markdown_characterReference_x3f___closed__0));
v___x_61_ = lean_string_push(v___x_60_, v___x_59_);
v___x_62_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_62_, 0, v___x_61_);
return v___x_62_;
}
v___jp_63_:
{
lean_object* v___x_64_; 
v___x_64_ = lean_unsigned_to_nat(65533u);
v___y_58_ = v___x_64_;
goto v___jp_57_;
}
v_resetjp_69_:
{
lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v_text_75_; 
v___x_72_ = lean_nat_add(v_startInclusive_68_, v_startInclusive_65_);
v___x_73_ = lean_nat_add(v_startInclusive_68_, v_endExclusive_66_);
lean_dec(v_startInclusive_68_);
lean_inc(v___x_73_);
lean_inc(v___x_72_);
lean_inc_ref(v_str_67_);
if (v_isShared_71_ == 0)
{
lean_ctor_set(v___x_70_, 2, v___x_73_);
lean_ctor_set(v___x_70_, 1, v___x_72_);
v_text_75_ = v___x_70_;
goto v_reusejp_74_;
}
else
{
lean_object* v_reuseFailAlloc_130_; 
v_reuseFailAlloc_130_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_130_, 0, v_str_67_);
lean_ctor_set(v_reuseFailAlloc_130_, 1, v___x_72_);
lean_ctor_set(v_reuseFailAlloc_130_, 2, v___x_73_);
v_text_75_ = v_reuseFailAlloc_130_;
goto v_reusejp_74_;
}
v_reusejp_74_:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; uint8_t v_decide_81_; 
v___x_76_ = lean_unsigned_to_nat(31u);
v___x_77_ = lean_unsigned_to_nat(0u);
v___x_78_ = l_String_Slice_Pos_nextn(v_text_75_, v___x_77_, v___x_76_);
v___x_79_ = lean_nat_add(v___x_72_, v___x_78_);
lean_dec(v___x_78_);
v___x_80_ = lean_nat_sub(v___x_73_, v___x_79_);
lean_dec(v___x_79_);
v_decide_81_ = lean_nat_dec_eq(v___x_77_, v___x_80_);
lean_dec(v___x_80_);
if (v_decide_81_ == 0)
{
lean_object* v___x_82_; 
lean_dec_ref(v_text_75_);
lean_dec(v___x_73_);
lean_dec(v___x_72_);
lean_dec_ref(v_str_67_);
v___x_82_ = lean_box(0);
return v___x_82_;
}
else
{
lean_object* v___x_83_; lean_object* v___y_85_; lean_object* v___y_86_; lean_object* v___y_105_; lean_object* v___y_110_; lean_object* v___x_124_; uint8_t v_decide_125_; 
v___x_83_ = lean_string_utf8_extract_fast(v_str_67_, v___x_72_, v___x_73_);
v___x_124_ = lean_nat_sub(v___x_73_, v___x_72_);
v_decide_125_ = lean_nat_dec_eq(v___x_77_, v___x_124_);
lean_dec(v___x_124_);
if (v_decide_125_ == 0)
{
uint32_t v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; 
v___x_126_ = lean_string_utf8_get_fast(v_str_67_, v___x_72_);
v___x_127_ = lean_box_uint32(v___x_126_);
v___x_128_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_128_, 0, v___x_127_);
v___y_110_ = v___x_128_;
goto v___jp_109_;
}
else
{
lean_object* v___x_129_; 
v___x_129_ = lean_box(0);
v___y_110_ = v___x_129_;
goto v___jp_109_;
}
v___jp_84_:
{
uint8_t v___x_87_; 
v___x_87_ = lean_nat_dec_le(v___y_85_, v___y_86_);
lean_dec(v___y_85_);
if (v___x_87_ == 0)
{
lean_object* v___x_88_; 
lean_dec_ref(v___x_83_);
v___x_88_ = lean_box(0);
return v___x_88_;
}
else
{
lean_object* v___x_89_; 
v___x_89_ = l_Lean_Html_numericCharacterReference_x3f(v___x_83_);
lean_dec_ref(v___x_83_);
if (lean_obj_tag(v___x_89_) == 0)
{
lean_object* v___x_90_; 
v___x_90_ = lean_box(0);
return v___x_90_;
}
else
{
lean_object* v_val_91_; uint8_t v___x_92_; 
v_val_91_ = lean_ctor_get(v___x_89_, 0);
lean_inc(v_val_91_);
lean_dec_ref_known(v___x_89_, 1);
v___x_92_ = lean_nat_dec_eq(v_val_91_, v___x_77_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = lean_unsigned_to_nat(55296u);
v___x_94_ = lean_nat_dec_lt(v_val_91_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(57343u);
v___x_96_ = lean_nat_dec_lt(v___x_95_, v_val_91_);
if (v___x_96_ == 0)
{
lean_dec(v_val_91_);
goto v___jp_63_;
}
else
{
lean_object* v___x_97_; uint8_t v___x_98_; 
v___x_97_ = lean_unsigned_to_nat(1114112u);
v___x_98_ = lean_nat_dec_lt(v_val_91_, v___x_97_);
if (v___x_98_ == 0)
{
lean_dec(v_val_91_);
goto v___jp_63_;
}
else
{
v___y_58_ = v_val_91_;
goto v___jp_57_;
}
}
}
else
{
v___y_58_ = v_val_91_;
goto v___jp_57_;
}
}
else
{
lean_dec(v_val_91_);
goto v___jp_63_;
}
}
}
}
v___jp_99_:
{
lean_object* v___x_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; 
v___x_100_ = lean_string_length(v___x_83_);
v___x_101_ = lean_unsigned_to_nat(2u);
v___x_102_ = lean_nat_sub(v___x_100_, v___x_101_);
v___x_103_ = lean_unsigned_to_nat(6u);
v___y_85_ = v___x_102_;
v___y_86_ = v___x_103_;
goto v___jp_84_;
}
v___jp_104_:
{
lean_object* v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = lean_string_length(v___x_83_);
v___x_107_ = lean_nat_sub(v___x_106_, v___y_105_);
lean_dec(v___y_105_);
v___x_108_ = lean_unsigned_to_nat(7u);
v___y_85_ = v___x_107_;
v___y_86_ = v___x_108_;
goto v___jp_84_;
}
v___jp_109_:
{
lean_object* v___x_111_; uint8_t v___x_112_; 
v___x_111_ = lean_obj_once(&l_Lean_Markdown_characterReference_x3f___closed__1, &l_Lean_Markdown_characterReference_x3f___closed__1_once, _init_l_Lean_Markdown_characterReference_x3f___closed__1);
v___x_112_ = l_instBEqOption_beq___at___00Lean_Markdown_characterReference_x3f_spec__0(v___y_110_, v___x_111_);
lean_dec(v___y_110_);
if (v___x_112_ == 0)
{
lean_object* v___x_113_; 
lean_dec_ref(v_text_75_);
lean_dec(v___x_73_);
lean_dec(v___x_72_);
lean_dec_ref(v_str_67_);
v___x_113_ = l_Lean_Html_namedCharacterReference_x3f(v___x_83_);
return v___x_113_;
}
else
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v_decide_118_; 
v___x_114_ = lean_unsigned_to_nat(1u);
v___x_115_ = l_String_Slice_Pos_nextn(v_text_75_, v___x_77_, v___x_114_);
lean_dec_ref(v_text_75_);
v___x_116_ = lean_nat_add(v___x_72_, v___x_115_);
lean_dec(v___x_115_);
lean_dec(v___x_72_);
v___x_117_ = lean_nat_sub(v___x_73_, v___x_116_);
lean_dec(v___x_73_);
v_decide_118_ = lean_nat_dec_eq(v___x_77_, v___x_117_);
lean_dec(v___x_117_);
if (v_decide_118_ == 0)
{
uint32_t v___x_119_; uint32_t v___x_120_; uint8_t v___x_121_; 
v___x_119_ = lean_string_utf8_get_fast(v_str_67_, v___x_116_);
lean_dec(v___x_116_);
lean_dec_ref(v_str_67_);
v___x_120_ = 120;
v___x_121_ = lean_uint32_dec_eq(v___x_119_, v___x_120_);
if (v___x_121_ == 0)
{
uint32_t v___x_122_; uint8_t v___x_123_; 
v___x_122_ = 88;
v___x_123_ = lean_uint32_dec_eq(v___x_119_, v___x_122_);
if (v___x_123_ == 0)
{
v___y_105_ = v___x_114_;
goto v___jp_104_;
}
else
{
goto v___jp_99_;
}
}
else
{
goto v___jp_99_;
}
}
else
{
lean_dec(v___x_116_);
lean_dec_ref(v_str_67_);
v___y_105_ = v___x_114_;
goto v___jp_104_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_characterReference_x3f___boxed(lean_object* v_s_133_, lean_object* v_body_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l_Lean_Markdown_characterReference_x3f(v_s_133_, v_body_134_);
lean_dec_ref(v_body_134_);
return v_res_135_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_isCharacterReferenceChar(uint32_t v_c_136_){
_start:
{
uint32_t v___x_150_; uint8_t v___x_151_; 
v___x_150_ = 65;
v___x_151_ = lean_uint32_dec_le(v___x_150_, v_c_136_);
if (v___x_151_ == 0)
{
goto v___jp_145_;
}
else
{
uint32_t v___x_152_; uint8_t v___x_153_; 
v___x_152_ = 90;
v___x_153_ = lean_uint32_dec_le(v_c_136_, v___x_152_);
if (v___x_153_ == 0)
{
goto v___jp_145_;
}
else
{
return v___x_153_;
}
}
v___jp_137_:
{
uint32_t v___x_138_; uint8_t v___x_139_; 
v___x_138_ = 35;
v___x_139_ = lean_uint32_dec_eq(v_c_136_, v___x_138_);
return v___x_139_;
}
v___jp_140_:
{
uint32_t v___x_141_; uint8_t v___x_142_; 
v___x_141_ = 48;
v___x_142_ = lean_uint32_dec_le(v___x_141_, v_c_136_);
if (v___x_142_ == 0)
{
goto v___jp_137_;
}
else
{
uint32_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 57;
v___x_144_ = lean_uint32_dec_le(v_c_136_, v___x_143_);
if (v___x_144_ == 0)
{
goto v___jp_137_;
}
else
{
return v___x_144_;
}
}
}
v___jp_145_:
{
uint32_t v___x_146_; uint8_t v___x_147_; 
v___x_146_ = 97;
v___x_147_ = lean_uint32_dec_le(v___x_146_, v_c_136_);
if (v___x_147_ == 0)
{
goto v___jp_140_;
}
else
{
uint32_t v___x_148_; uint8_t v___x_149_; 
v___x_148_ = 122;
v___x_149_ = lean_uint32_dec_le(v_c_136_, v___x_148_);
if (v___x_149_ == 0)
{
goto v___jp_140_;
}
else
{
return v___x_149_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_isCharacterReferenceChar___boxed(lean_object* v_c_154_){
_start:
{
uint32_t v_c_boxed_155_; uint8_t v_res_156_; lean_object* v_r_157_; 
v_c_boxed_155_ = lean_unbox_uint32(v_c_154_);
lean_dec(v_c_154_);
v_res_156_ = l_Lean_Markdown_isCharacterReferenceChar(v_c_boxed_155_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
static lean_object* _init_l___private_Lean_Data_Markdown_Text_0__Lean_Markdown_maxCharacterReferenceLength(void){
_start:
{
lean_object* v___x_158_; 
v___x_158_ = lean_unsigned_to_nat(31u);
return v___x_158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg(lean_object* v_s_161_, lean_object* v_i_162_, lean_object* v_a_163_){
_start:
{
lean_object* v_snd_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_228_; 
v_snd_164_ = lean_ctor_get(v_a_163_, 1);
v_isSharedCheck_228_ = !lean_is_exclusive(v_a_163_);
if (v_isSharedCheck_228_ == 0)
{
lean_object* v_unused_229_; 
v_unused_229_ = lean_ctor_get(v_a_163_, 0);
lean_dec(v_unused_229_);
v___x_166_ = v_a_163_;
v_isShared_167_ = v_isSharedCheck_228_;
goto v_resetjp_165_;
}
else
{
lean_inc(v_snd_164_);
lean_dec(v_a_163_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_228_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v_fst_168_; lean_object* v_snd_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_227_; 
v_fst_168_ = lean_ctor_get(v_snd_164_, 0);
v_snd_169_ = lean_ctor_get(v_snd_164_, 1);
v_isSharedCheck_227_ = !lean_is_exclusive(v_snd_164_);
if (v_isSharedCheck_227_ == 0)
{
v___x_171_ = v_snd_164_;
v_isShared_172_ = v_isSharedCheck_227_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_snd_169_);
lean_inc(v_fst_168_);
lean_dec(v_snd_164_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_227_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v_str_181_; lean_object* v_startInclusive_182_; lean_object* v_endExclusive_183_; lean_object* v___y_185_; lean_object* v___x_205_; lean_object* v___x_206_; uint8_t v_decide_207_; 
v_str_181_ = lean_ctor_get(v_s_161_, 0);
v_startInclusive_182_ = lean_ctor_get(v_s_161_, 1);
v_endExclusive_183_ = lean_ctor_get(v_s_161_, 2);
v___x_205_ = lean_box(0);
v___x_206_ = lean_nat_sub(v_endExclusive_183_, v_startInclusive_182_);
v_decide_207_ = lean_nat_dec_eq(v_fst_168_, v___x_206_);
lean_dec(v___x_206_);
if (v_decide_207_ == 0)
{
lean_object* v___x_208_; uint32_t v___x_209_; uint32_t v___x_210_; uint8_t v___x_211_; 
v___x_208_ = lean_nat_add(v_startInclusive_182_, v_fst_168_);
v___x_209_ = lean_string_utf8_get_fast(v_str_181_, v___x_208_);
v___x_210_ = 59;
v___x_211_ = lean_uint32_dec_eq(v___x_209_, v___x_210_);
if (v___x_211_ == 0)
{
uint8_t v___x_212_; 
v___x_212_ = l_Lean_Markdown_isCharacterReferenceChar(v___x_209_);
if (v___x_212_ == 0)
{
lean_dec(v___x_208_);
lean_dec(v_i_162_);
lean_dec_ref(v_s_161_);
goto v___jp_173_;
}
else
{
lean_object* v___x_213_; uint8_t v___x_214_; 
v___x_213_ = lean_unsigned_to_nat(31u);
v___x_214_ = lean_nat_dec_le(v___x_213_, v_snd_169_);
if (v___x_214_ == 0)
{
lean_object* v___x_215_; lean_object* v___x_216_; lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; 
lean_del_object(v___x_171_);
lean_dec(v_fst_168_);
lean_del_object(v___x_166_);
v___x_215_ = lean_unsigned_to_nat(1u);
v___x_216_ = lean_nat_add(v_snd_169_, v___x_215_);
lean_dec(v_snd_169_);
v___x_217_ = lean_string_utf8_next_fast(v_str_181_, v___x_208_);
lean_dec(v___x_208_);
v___x_218_ = lean_nat_sub(v___x_217_, v_startInclusive_182_);
v___x_219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_219_, 0, v___x_218_);
lean_ctor_set(v___x_219_, 1, v___x_216_);
v___x_220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_220_, 0, v___x_205_);
lean_ctor_set(v___x_220_, 1, v___x_219_);
v_a_163_ = v___x_220_;
goto _start;
}
else
{
lean_dec(v___x_208_);
lean_dec(v_i_162_);
lean_dec_ref(v_s_161_);
goto v___jp_173_;
}
}
}
else
{
uint8_t v___x_222_; 
lean_inc(v_startInclusive_182_);
lean_inc_ref(v_str_181_);
lean_dec(v___x_208_);
lean_del_object(v___x_171_);
lean_del_object(v___x_166_);
v___x_222_ = lean_nat_dec_le(v_i_162_, v_fst_168_);
if (v___x_222_ == 0)
{
lean_object* v___x_223_; 
lean_inc(v_i_162_);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v_i_162_);
lean_ctor_set(v___x_223_, 1, v_i_162_);
v___y_185_ = v___x_223_;
goto v___jp_184_;
}
else
{
lean_object* v___x_224_; 
lean_inc(v_fst_168_);
v___x_224_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_224_, 0, v_i_162_);
lean_ctor_set(v___x_224_, 1, v_fst_168_);
v___y_185_ = v___x_224_;
goto v___jp_184_;
}
}
}
else
{
lean_object* v___x_225_; lean_object* v___x_226_; 
lean_del_object(v___x_171_);
lean_del_object(v___x_166_);
lean_dec(v_i_162_);
lean_dec_ref(v_s_161_);
v___x_225_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_225_, 0, v_fst_168_);
lean_ctor_set(v___x_225_, 1, v_snd_169_);
v___x_226_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_226_, 0, v___x_205_);
lean_ctor_set(v___x_226_, 1, v___x_225_);
return v___x_226_;
}
v___jp_173_:
{
lean_object* v___x_174_; lean_object* v___x_176_; 
v___x_174_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg___closed__0));
if (v_isShared_172_ == 0)
{
v___x_176_ = v___x_171_;
goto v_reusejp_175_;
}
else
{
lean_object* v_reuseFailAlloc_180_; 
v_reuseFailAlloc_180_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_180_, 0, v_fst_168_);
lean_ctor_set(v_reuseFailAlloc_180_, 1, v_snd_169_);
v___x_176_ = v_reuseFailAlloc_180_;
goto v_reusejp_175_;
}
v_reusejp_175_:
{
lean_object* v___x_178_; 
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v___x_176_);
lean_ctor_set(v___x_166_, 0, v___x_174_);
v___x_178_ = v___x_166_;
goto v_reusejp_177_;
}
else
{
lean_object* v_reuseFailAlloc_179_; 
v_reuseFailAlloc_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_179_, 0, v___x_174_);
lean_ctor_set(v_reuseFailAlloc_179_, 1, v___x_176_);
v___x_178_ = v_reuseFailAlloc_179_;
goto v_reusejp_177_;
}
v_reusejp_177_:
{
return v___x_178_;
}
}
}
v___jp_184_:
{
lean_object* v___x_186_; 
v___x_186_ = l_Lean_Markdown_characterReference_x3f(v_s_161_, v___y_185_);
lean_dec_ref(v___y_185_);
if (lean_obj_tag(v___x_186_) == 0)
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; 
lean_dec(v_startInclusive_182_);
lean_dec_ref(v_str_181_);
v___x_187_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg___closed__0));
v___x_188_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_188_, 0, v_fst_168_);
lean_ctor_set(v___x_188_, 1, v_snd_169_);
v___x_189_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_189_, 0, v___x_187_);
lean_ctor_set(v___x_189_, 1, v___x_188_);
return v___x_189_;
}
else
{
lean_object* v_val_190_; lean_object* v___x_192_; uint8_t v_isShared_193_; uint8_t v_isSharedCheck_204_; 
v_val_190_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_204_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_204_ == 0)
{
v___x_192_ = v___x_186_;
v_isShared_193_ = v_isSharedCheck_204_;
goto v_resetjp_191_;
}
else
{
lean_inc(v_val_190_);
lean_dec(v___x_186_);
v___x_192_ = lean_box(0);
v_isShared_193_ = v_isSharedCheck_204_;
goto v_resetjp_191_;
}
v_resetjp_191_:
{
lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_196_; lean_object* v___x_197_; lean_object* v___x_199_; 
v___x_194_ = lean_nat_add(v_startInclusive_182_, v_fst_168_);
v___x_195_ = lean_string_utf8_next_fast(v_str_181_, v___x_194_);
lean_dec(v___x_194_);
lean_dec_ref(v_str_181_);
v___x_196_ = lean_nat_sub(v___x_195_, v_startInclusive_182_);
lean_dec(v_startInclusive_182_);
v___x_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_197_, 0, v_val_190_);
lean_ctor_set(v___x_197_, 1, v___x_196_);
if (v_isShared_193_ == 0)
{
lean_ctor_set(v___x_192_, 0, v___x_197_);
v___x_199_ = v___x_192_;
goto v_reusejp_198_;
}
else
{
lean_object* v_reuseFailAlloc_203_; 
v_reuseFailAlloc_203_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_203_, 0, v___x_197_);
v___x_199_ = v_reuseFailAlloc_203_;
goto v_reusejp_198_;
}
v_reusejp_198_:
{
lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_202_; 
v___x_200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_200_, 0, v___x_199_);
v___x_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_201_, 0, v_fst_168_);
lean_ctor_set(v___x_201_, 1, v_snd_169_);
v___x_202_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_202_, 0, v___x_200_);
lean_ctor_set(v___x_202_, 1, v___x_201_);
return v___x_202_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_decodeCharacterReference_x3f(lean_object* v_s_230_, lean_object* v_i_231_){
_start:
{
lean_object* v_len_232_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; lean_object* v_fst_237_; 
v_len_232_ = lean_unsigned_to_nat(0u);
v___x_233_ = lean_box(0);
lean_inc(v_i_231_);
v___x_234_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_234_, 0, v_i_231_);
lean_ctor_set(v___x_234_, 1, v_len_232_);
v___x_235_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_235_, 0, v___x_233_);
lean_ctor_set(v___x_235_, 1, v___x_234_);
v___x_236_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg(v_s_230_, v_i_231_, v___x_235_);
v_fst_237_ = lean_ctor_get(v___x_236_, 0);
lean_inc(v_fst_237_);
lean_dec_ref(v___x_236_);
if (lean_obj_tag(v_fst_237_) == 0)
{
return v___x_233_;
}
else
{
lean_object* v_val_238_; 
v_val_238_ = lean_ctor_get(v_fst_237_, 0);
lean_inc(v_val_238_);
lean_dec_ref_known(v_fst_237_, 1);
return v_val_238_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0(lean_object* v_s_239_, lean_object* v_i_240_, lean_object* v_inst_241_, lean_object* v_a_242_){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeCharacterReference_x3f_spec__0___redArg(v_s_239_, v_i_240_, v_a_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg(lean_object* v_s_244_, lean_object* v_text_245_, lean_object* v_a_246_){
_start:
{
lean_object* v_fst_247_; lean_object* v_snd_248_; lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_307_; 
v_fst_247_ = lean_ctor_get(v_a_246_, 0);
v_snd_248_ = lean_ctor_get(v_a_246_, 1);
v_isSharedCheck_307_ = !lean_is_exclusive(v_a_246_);
if (v_isSharedCheck_307_ == 0)
{
v___x_250_ = v_a_246_;
v_isShared_251_ = v_isSharedCheck_307_;
goto v_resetjp_249_;
}
else
{
lean_inc(v_snd_248_);
lean_inc(v_fst_247_);
lean_dec(v_a_246_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_307_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_startInclusive_252_; lean_object* v_endExclusive_253_; lean_object* v___x_254_; uint8_t v_decide_255_; 
v_startInclusive_252_ = lean_ctor_get(v_s_244_, 1);
v_endExclusive_253_ = lean_ctor_get(v_s_244_, 2);
v___x_254_ = lean_nat_sub(v_endExclusive_253_, v_startInclusive_252_);
v_decide_255_ = lean_nat_dec_eq(v_snd_248_, v___x_254_);
if (v_decide_255_ == 0)
{
uint32_t v___x_256_; lean_object* v___x_257_; uint32_t v___x_258_; uint8_t v___x_259_; 
v___x_256_ = lean_string_utf8_get_fast(v_text_245_, v_snd_248_);
v___x_257_ = lean_string_utf8_next_fast(v_text_245_, v_snd_248_);
lean_dec(v_snd_248_);
v___x_258_ = 92;
v___x_259_ = lean_uint32_dec_eq(v___x_256_, v___x_258_);
if (v___x_259_ == 0)
{
uint32_t v___x_260_; uint8_t v___x_261_; 
lean_dec(v___x_254_);
v___x_260_ = 38;
v___x_261_ = lean_uint32_dec_eq(v___x_256_, v___x_260_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_264_; 
v___x_262_ = lean_string_push(v_fst_247_, v___x_256_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v___x_257_);
lean_ctor_set(v___x_250_, 0, v___x_262_);
v___x_264_ = v___x_250_;
goto v_reusejp_263_;
}
else
{
lean_object* v_reuseFailAlloc_266_; 
v_reuseFailAlloc_266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_266_, 0, v___x_262_);
lean_ctor_set(v_reuseFailAlloc_266_, 1, v___x_257_);
v___x_264_ = v_reuseFailAlloc_266_;
goto v_reusejp_263_;
}
v_reusejp_263_:
{
v_a_246_ = v___x_264_;
goto _start;
}
}
else
{
lean_object* v___x_267_; 
lean_inc_ref(v_s_244_);
v___x_267_ = l_Lean_Markdown_decodeCharacterReference_x3f(v_s_244_, v___x_257_);
if (lean_obj_tag(v___x_267_) == 0)
{
lean_object* v___x_268_; lean_object* v___x_270_; 
v___x_268_ = lean_string_push(v_fst_247_, v___x_256_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v___x_257_);
lean_ctor_set(v___x_250_, 0, v___x_268_);
v___x_270_ = v___x_250_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_272_; 
v_reuseFailAlloc_272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_272_, 0, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_272_, 1, v___x_257_);
v___x_270_ = v_reuseFailAlloc_272_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
v_a_246_ = v___x_270_;
goto _start;
}
}
else
{
lean_object* v_val_273_; lean_object* v_fst_274_; lean_object* v_snd_275_; lean_object* v___x_277_; uint8_t v_isShared_278_; uint8_t v_isSharedCheck_284_; 
lean_del_object(v___x_250_);
v_val_273_ = lean_ctor_get(v___x_267_, 0);
lean_inc(v_val_273_);
lean_dec_ref_known(v___x_267_, 1);
v_fst_274_ = lean_ctor_get(v_val_273_, 0);
v_snd_275_ = lean_ctor_get(v_val_273_, 1);
v_isSharedCheck_284_ = !lean_is_exclusive(v_val_273_);
if (v_isSharedCheck_284_ == 0)
{
v___x_277_ = v_val_273_;
v_isShared_278_ = v_isSharedCheck_284_;
goto v_resetjp_276_;
}
else
{
lean_inc(v_snd_275_);
lean_inc(v_fst_274_);
lean_dec(v_val_273_);
v___x_277_ = lean_box(0);
v_isShared_278_ = v_isSharedCheck_284_;
goto v_resetjp_276_;
}
v_resetjp_276_:
{
lean_object* v___x_279_; lean_object* v___x_281_; 
v___x_279_ = lean_string_append(v_fst_247_, v_fst_274_);
lean_dec(v_fst_274_);
if (v_isShared_278_ == 0)
{
lean_ctor_set(v___x_277_, 0, v___x_279_);
v___x_281_ = v___x_277_;
goto v_reusejp_280_;
}
else
{
lean_object* v_reuseFailAlloc_283_; 
v_reuseFailAlloc_283_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_283_, 0, v___x_279_);
lean_ctor_set(v_reuseFailAlloc_283_, 1, v_snd_275_);
v___x_281_ = v_reuseFailAlloc_283_;
goto v_reusejp_280_;
}
v_reusejp_280_:
{
v_a_246_ = v___x_281_;
goto _start;
}
}
}
}
}
else
{
uint8_t v_decide_285_; 
v_decide_285_ = lean_nat_dec_eq(v___x_257_, v___x_254_);
lean_dec(v___x_254_);
if (v_decide_285_ == 0)
{
uint32_t v___x_286_; uint8_t v___x_287_; 
v___x_286_ = lean_string_utf8_get_fast(v_text_245_, v___x_257_);
v___x_287_ = l_Lean_Markdown_isAsciiPunctuation(v___x_286_);
if (v___x_287_ == 0)
{
lean_object* v___x_288_; lean_object* v___x_290_; 
v___x_288_ = lean_string_push(v_fst_247_, v___x_256_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v___x_257_);
lean_ctor_set(v___x_250_, 0, v___x_288_);
v___x_290_ = v___x_250_;
goto v_reusejp_289_;
}
else
{
lean_object* v_reuseFailAlloc_292_; 
v_reuseFailAlloc_292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_292_, 0, v___x_288_);
lean_ctor_set(v_reuseFailAlloc_292_, 1, v___x_257_);
v___x_290_ = v_reuseFailAlloc_292_;
goto v_reusejp_289_;
}
v_reusejp_289_:
{
v_a_246_ = v___x_290_;
goto _start;
}
}
else
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_296_; 
v___x_293_ = lean_string_push(v_fst_247_, v___x_286_);
v___x_294_ = lean_string_utf8_next_fast(v_text_245_, v___x_257_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v___x_294_);
lean_ctor_set(v___x_250_, 0, v___x_293_);
v___x_296_ = v___x_250_;
goto v_reusejp_295_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_293_);
lean_ctor_set(v_reuseFailAlloc_298_, 1, v___x_294_);
v___x_296_ = v_reuseFailAlloc_298_;
goto v_reusejp_295_;
}
v_reusejp_295_:
{
v_a_246_ = v___x_296_;
goto _start;
}
}
}
else
{
lean_object* v___x_299_; lean_object* v___x_301_; 
v___x_299_ = lean_string_push(v_fst_247_, v___x_256_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 1, v___x_257_);
lean_ctor_set(v___x_250_, 0, v___x_299_);
v___x_301_ = v___x_250_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_303_; 
v_reuseFailAlloc_303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_303_, 0, v___x_299_);
lean_ctor_set(v_reuseFailAlloc_303_, 1, v___x_257_);
v___x_301_ = v_reuseFailAlloc_303_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
v_a_246_ = v___x_301_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_305_; 
lean_dec(v___x_254_);
lean_dec_ref(v_s_244_);
if (v_isShared_251_ == 0)
{
v___x_305_ = v___x_250_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v_fst_247_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v_snd_248_);
v___x_305_ = v_reuseFailAlloc_306_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
return v___x_305_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg___boxed(lean_object* v_s_308_, lean_object* v_text_309_, lean_object* v_a_310_){
_start:
{
lean_object* v_res_311_; 
v_res_311_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg(v_s_308_, v_text_309_, v_a_310_);
lean_dec_ref(v_text_309_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_decodeText(lean_object* v_text_315_){
_start:
{
lean_object* v_i_316_; lean_object* v___x_317_; lean_object* v_s_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v_fst_321_; 
v_i_316_ = lean_unsigned_to_nat(0u);
v___x_317_ = lean_string_utf8_byte_size(v_text_315_);
lean_inc_ref(v_text_315_);
v_s_318_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_s_318_, 0, v_text_315_);
lean_ctor_set(v_s_318_, 1, v_i_316_);
lean_ctor_set(v_s_318_, 2, v___x_317_);
v___x_319_ = ((lean_object*)(l_Lean_Markdown_decodeText___closed__0));
v___x_320_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg(v_s_318_, v_text_315_, v___x_319_);
lean_dec_ref(v_text_315_);
v_fst_321_ = lean_ctor_get(v___x_320_, 0);
lean_inc(v_fst_321_);
lean_dec_ref(v___x_320_);
return v_fst_321_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0(lean_object* v_s_322_, lean_object* v_text_323_, lean_object* v_inst_324_, lean_object* v_a_325_){
_start:
{
lean_object* v___x_326_; 
v___x_326_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___redArg(v_s_322_, v_text_323_, v_a_325_);
return v___x_326_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0___boxed(lean_object* v_s_327_, lean_object* v_text_328_, lean_object* v_inst_329_, lean_object* v_a_330_){
_start:
{
lean_object* v_res_331_; 
v_res_331_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_decodeText_spec__0(v_s_327_, v_text_328_, v_inst_329_, v_a_330_);
lean_dec_ref(v_text_328_);
return v_res_331_;
}
}
lean_object* runtime_initialize_Init_Prelude(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Slice_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Html_CharRef(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Text(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Prelude(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Slice_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Html_CharRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Markdown_characterReference_x3f___closed__1___boxed__const__1 = _init_l_Lean_Markdown_characterReference_x3f___closed__1___boxed__const__1();
lean_mark_persistent(l_Lean_Markdown_characterReference_x3f___closed__1___boxed__const__1);
l___private_Lean_Data_Markdown_Text_0__Lean_Markdown_maxCharacterReferenceLength = _init_l___private_Lean_Data_Markdown_Text_0__Lean_Markdown_maxCharacterReferenceLength();
lean_mark_persistent(l___private_Lean_Data_Markdown_Text_0__Lean_Markdown_maxCharacterReferenceLength);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Text(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Prelude(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Slice_Basic(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
lean_object* initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* initialize_Lean_Data_Html_CharRef(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Text(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Prelude(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Slice_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Html_CharRef(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Text(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Text(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Text(builtin);
}
#ifdef __cplusplus
}
#endif
