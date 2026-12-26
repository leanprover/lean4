// Lean compiler output
// Module: Lean.Data.Markdown.InlineCursor
// Imports: public import Init.Data.Array.Basic public import Init.While import Init.Omega import Init.Data.String.OrderInstances public import Lean.Data.Markdown.Inline public import Lean.Data.Markdown.InlineSource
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_parseLineEnding_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor_default(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor_default___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_cursor___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_cursor(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_cursor___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineCursor_isEmpty___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_isEmpty___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineCursor_isEmpty(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_isEmpty___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lean_Markdown_InlineCursor_front(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_charSubslice_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_charSubslice_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_drop1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_drop1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseChar_x3f(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseChar_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(lean_object*, uint32_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_takeSequence(lean_object*, uint32_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_takeSequence___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor_default(lean_object* v_s_1_){
_start:
{
lean_object* v_startInclusive_2_; lean_object* v_endExclusive_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v_startInclusive_2_ = lean_ctor_get(v_s_1_, 1);
v_endExclusive_3_ = lean_ctor_get(v_s_1_, 2);
v___x_4_ = lean_nat_sub(v_endExclusive_3_, v_startInclusive_2_);
lean_inc(v___x_4_);
v___x_5_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5_, 0, v___x_4_);
lean_ctor_set(v___x_5_, 1, v___x_4_);
v___x_6_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_5_);
v___x_7_ = l_Lean_Markdown_InlineSource_ofLines(v_s_1_, v___x_6_);
v___x_8_ = lean_unsigned_to_nat(0u);
v___x_9_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_9_, 0, v___x_7_);
lean_ctor_set(v___x_9_, 1, v___x_8_);
lean_ctor_set(v___x_9_, 2, v___x_8_);
lean_ctor_set(v___x_9_, 3, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor_default___boxed(lean_object* v_s_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = l_Lean_Markdown_instInhabitedInlineCursor_default(v_s_10_);
lean_dec_ref(v_s_10_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor(lean_object* v_a_12_){
_start:
{
lean_object* v___x_13_; 
v___x_13_ = l_Lean_Markdown_instInhabitedInlineCursor_default(v_a_12_);
return v___x_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_instInhabitedInlineCursor___boxed(lean_object* v_a_14_){
_start:
{
lean_object* v_res_15_; 
v_res_15_ = l_Lean_Markdown_instInhabitedInlineCursor(v_a_14_);
lean_dec_ref(v_a_14_);
return v_res_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_cursor___redArg(lean_object* v_src_16_, lean_object* v_startPos_17_, lean_object* v_stopPos_18_){
_start:
{
lean_object* v___x_19_; lean_object* v___x_20_; 
v___x_19_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_16_, v_startPos_17_);
v___x_20_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_20_, 0, v_src_16_);
lean_ctor_set(v___x_20_, 1, v___x_19_);
lean_ctor_set(v___x_20_, 2, v_startPos_17_);
lean_ctor_set(v___x_20_, 3, v_stopPos_18_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_cursor(lean_object* v_s_21_, lean_object* v_src_22_, lean_object* v_startPos_23_, lean_object* v_stopPos_24_){
_start:
{
lean_object* v___x_25_; 
v___x_25_ = l_Lean_Markdown_InlineSource_cursor___redArg(v_src_22_, v_startPos_23_, v_stopPos_24_);
return v___x_25_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_cursor___boxed(lean_object* v_s_26_, lean_object* v_src_27_, lean_object* v_startPos_28_, lean_object* v_stopPos_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = l_Lean_Markdown_InlineSource_cursor(v_s_26_, v_src_27_, v_startPos_28_, v_stopPos_29_);
lean_dec_ref(v_s_26_);
return v_res_30_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineCursor_isEmpty___redArg(lean_object* v_cur_31_){
_start:
{
lean_object* v_startPos_32_; lean_object* v_stopPos_33_; uint8_t v___x_34_; 
v_startPos_32_ = lean_ctor_get(v_cur_31_, 2);
v_stopPos_33_ = lean_ctor_get(v_cur_31_, 3);
v___x_34_ = lean_nat_dec_le(v_stopPos_33_, v_startPos_32_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_isEmpty___redArg___boxed(lean_object* v_cur_35_){
_start:
{
uint8_t v_res_36_; lean_object* v_r_37_; 
v_res_36_ = l_Lean_Markdown_InlineCursor_isEmpty___redArg(v_cur_35_);
lean_dec_ref(v_cur_35_);
v_r_37_ = lean_box(v_res_36_);
return v_r_37_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineCursor_isEmpty(lean_object* v_s_38_, lean_object* v_cur_39_){
_start:
{
uint8_t v___x_40_; 
v___x_40_ = l_Lean_Markdown_InlineCursor_isEmpty___redArg(v_cur_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_isEmpty___boxed(lean_object* v_s_41_, lean_object* v_cur_42_){
_start:
{
uint8_t v_res_43_; lean_object* v_r_44_; 
v_res_43_ = l_Lean_Markdown_InlineCursor_isEmpty(v_s_41_, v_cur_42_);
lean_dec_ref(v_cur_42_);
lean_dec_ref(v_s_41_);
v_r_44_ = lean_box(v_res_43_);
return v_r_44_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front_x3f(lean_object* v_s_45_, lean_object* v_cur_46_){
_start:
{
lean_object* v_startPos_47_; lean_object* v_stopPos_48_; lean_object* v___x_49_; lean_object* v___x_50_; uint8_t v___x_51_; 
v_startPos_47_ = lean_ctor_get(v_cur_46_, 2);
v_stopPos_48_ = lean_ctor_get(v_cur_46_, 3);
v___x_49_ = lean_unsigned_to_nat(1u);
v___x_50_ = lean_nat_add(v_startPos_47_, v___x_49_);
v___x_51_ = lean_nat_dec_le(v___x_50_, v_stopPos_48_);
lean_dec(v___x_50_);
if (v___x_51_ == 0)
{
lean_object* v___x_52_; 
v___x_52_ = lean_box(0);
return v___x_52_;
}
else
{
lean_object* v_str_53_; lean_object* v_startInclusive_54_; lean_object* v_endExclusive_55_; lean_object* v___x_56_; uint8_t v_decide_57_; 
v_str_53_ = lean_ctor_get(v_s_45_, 0);
v_startInclusive_54_ = lean_ctor_get(v_s_45_, 1);
v_endExclusive_55_ = lean_ctor_get(v_s_45_, 2);
v___x_56_ = lean_nat_sub(v_endExclusive_55_, v_startInclusive_54_);
v_decide_57_ = lean_nat_dec_eq(v_startPos_47_, v___x_56_);
lean_dec(v___x_56_);
if (v_decide_57_ == 0)
{
lean_object* v___x_58_; uint32_t v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_58_ = lean_nat_add(v_startInclusive_54_, v_startPos_47_);
v___x_59_ = lean_string_utf8_get_fast(v_str_53_, v___x_58_);
lean_dec(v___x_58_);
v___x_60_ = lean_box_uint32(v___x_59_);
v___x_61_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
return v___x_61_;
}
else
{
lean_object* v___x_62_; 
v___x_62_ = lean_box(0);
return v___x_62_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front_x3f___boxed(lean_object* v_s_63_, lean_object* v_cur_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_63_, v_cur_64_);
lean_dec_ref(v_cur_64_);
lean_dec_ref(v_s_63_);
return v_res_65_;
}
}
LEAN_EXPORT uint32_t l_Lean_Markdown_InlineCursor_front(lean_object* v_s_66_, lean_object* v_cur_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_66_, v_cur_67_);
if (lean_obj_tag(v___x_68_) == 0)
{
uint32_t v___x_69_; 
v___x_69_ = 65;
return v___x_69_;
}
else
{
lean_object* v_val_70_; uint32_t v___x_71_; 
v_val_70_ = lean_ctor_get(v___x_68_, 0);
lean_inc(v_val_70_);
lean_dec_ref_known(v___x_68_, 1);
v___x_71_ = lean_unbox_uint32(v_val_70_);
lean_dec(v_val_70_);
return v___x_71_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front___boxed(lean_object* v_s_72_, lean_object* v_cur_73_){
_start:
{
uint32_t v_res_74_; lean_object* v_r_75_; 
v_res_74_ = l_Lean_Markdown_InlineCursor_front(v_s_72_, v_cur_73_);
lean_dec_ref(v_cur_73_);
lean_dec_ref(v_s_72_);
v_r_75_ = lean_box_uint32(v_res_74_);
return v_r_75_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice___redArg(lean_object* v_cur_76_){
_start:
{
lean_object* v_startPos_77_; lean_object* v_stopPos_78_; lean_object* v___x_79_; 
v_startPos_77_ = lean_ctor_get(v_cur_76_, 2);
lean_inc(v_startPos_77_);
v_stopPos_78_ = lean_ctor_get(v_cur_76_, 3);
lean_inc(v_stopPos_78_);
lean_dec_ref(v_cur_76_);
v___x_79_ = l_Lean_Markdown_subsliceClamped___redArg(v_startPos_77_, v_stopPos_78_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice(lean_object* v_s_80_, lean_object* v_cur_81_){
_start:
{
lean_object* v___x_82_; 
v___x_82_ = l_Lean_Markdown_InlineCursor_toSubslice___redArg(v_cur_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice___boxed(lean_object* v_s_83_, lean_object* v_cur_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_Lean_Markdown_InlineCursor_toSubslice(v_s_83_, v_cur_84_);
lean_dec_ref(v_s_83_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_charSubslice_x3f(lean_object* v_s_86_, lean_object* v_cur_87_){
_start:
{
lean_object* v_startPos_88_; lean_object* v_stopPos_89_; lean_object* v___x_90_; lean_object* v___x_91_; uint8_t v___x_92_; 
v_startPos_88_ = lean_ctor_get(v_cur_87_, 2);
v_stopPos_89_ = lean_ctor_get(v_cur_87_, 3);
v___x_90_ = lean_unsigned_to_nat(1u);
v___x_91_ = lean_nat_add(v_startPos_88_, v___x_90_);
v___x_92_ = lean_nat_dec_le(v___x_91_, v_stopPos_89_);
lean_dec(v___x_91_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; 
v___x_93_ = lean_box(0);
return v___x_93_;
}
else
{
lean_object* v_str_94_; lean_object* v_startInclusive_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; 
v_str_94_ = lean_ctor_get(v_s_86_, 0);
v_startInclusive_95_ = lean_ctor_get(v_s_86_, 1);
v___x_96_ = lean_nat_add(v_startInclusive_95_, v_startPos_88_);
v___x_97_ = lean_string_utf8_next_fast(v_str_94_, v___x_96_);
lean_dec(v___x_96_);
v___x_98_ = lean_nat_sub(v___x_97_, v_startInclusive_95_);
lean_inc(v_startPos_88_);
v___x_99_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_99_, 0, v_startPos_88_);
lean_ctor_set(v___x_99_, 1, v___x_98_);
v___x_100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_100_, 0, v___x_99_);
return v___x_100_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_charSubslice_x3f___boxed(lean_object* v_s_101_, lean_object* v_cur_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_Lean_Markdown_InlineCursor_charSubslice_x3f(v_s_101_, v_cur_102_);
lean_dec_ref(v_cur_102_);
lean_dec_ref(v_s_101_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_drop1(lean_object* v_s_104_, lean_object* v_cur_105_){
_start:
{
lean_object* v_source_106_; lean_object* v_line_107_; lean_object* v_startPos_108_; lean_object* v_stopPos_109_; lean_object* v___x_110_; lean_object* v___x_111_; uint8_t v___x_112_; 
v_source_106_ = lean_ctor_get(v_cur_105_, 0);
v_line_107_ = lean_ctor_get(v_cur_105_, 1);
v_startPos_108_ = lean_ctor_get(v_cur_105_, 2);
v_stopPos_109_ = lean_ctor_get(v_cur_105_, 3);
v___x_110_ = lean_unsigned_to_nat(1u);
v___x_111_ = lean_nat_add(v_startPos_108_, v___x_110_);
v___x_112_ = lean_nat_dec_le(v___x_111_, v_stopPos_109_);
lean_dec(v___x_111_);
if (v___x_112_ == 0)
{
return v_cur_105_;
}
else
{
lean_object* v___x_114_; uint8_t v_isShared_115_; uint8_t v_isSharedCheck_143_; 
lean_inc(v_stopPos_109_);
lean_inc(v_startPos_108_);
lean_inc(v_line_107_);
lean_inc_ref(v_source_106_);
v_isSharedCheck_143_ = !lean_is_exclusive(v_cur_105_);
if (v_isSharedCheck_143_ == 0)
{
lean_object* v_unused_144_; lean_object* v_unused_145_; lean_object* v_unused_146_; lean_object* v_unused_147_; 
v_unused_144_ = lean_ctor_get(v_cur_105_, 3);
lean_dec(v_unused_144_);
v_unused_145_ = lean_ctor_get(v_cur_105_, 2);
lean_dec(v_unused_145_);
v_unused_146_ = lean_ctor_get(v_cur_105_, 1);
lean_dec(v_unused_146_);
v_unused_147_ = lean_ctor_get(v_cur_105_, 0);
lean_dec(v_unused_147_);
v___x_114_ = v_cur_105_;
v_isShared_115_ = v_isSharedCheck_143_;
goto v_resetjp_113_;
}
else
{
lean_dec(v_cur_105_);
v___x_114_ = lean_box(0);
v_isShared_115_ = v_isSharedCheck_143_;
goto v_resetjp_113_;
}
v_resetjp_113_:
{
lean_object* v_str_116_; lean_object* v_startInclusive_117_; lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v_q_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_str_116_ = lean_ctor_get(v_s_104_, 0);
v_startInclusive_117_ = lean_ctor_get(v_s_104_, 1);
v___x_118_ = lean_nat_add(v_startInclusive_117_, v_startPos_108_);
lean_dec(v_startPos_108_);
v___x_119_ = lean_string_utf8_next_fast(v_str_116_, v___x_118_);
lean_dec(v___x_118_);
v_q_120_ = lean_nat_sub(v___x_119_, v_startInclusive_117_);
v___x_121_ = lean_array_get_size(v_source_106_);
v___x_122_ = lean_nat_dec_lt(v_line_107_, v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_124_; 
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 2, v_q_120_);
v___x_124_ = v___x_114_;
goto v_reusejp_123_;
}
else
{
lean_object* v_reuseFailAlloc_125_; 
v_reuseFailAlloc_125_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_125_, 0, v_source_106_);
lean_ctor_set(v_reuseFailAlloc_125_, 1, v_line_107_);
lean_ctor_set(v_reuseFailAlloc_125_, 2, v_q_120_);
lean_ctor_set(v_reuseFailAlloc_125_, 3, v_stopPos_109_);
v___x_124_ = v_reuseFailAlloc_125_;
goto v_reusejp_123_;
}
v_reusejp_123_:
{
return v___x_124_;
}
}
else
{
lean_object* v___x_126_; lean_object* v_endExclusive_127_; lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_126_ = lean_array_fget_borrowed(v_source_106_, v_line_107_);
v_endExclusive_127_ = lean_ctor_get(v___x_126_, 1);
v___x_128_ = lean_nat_add(v_q_120_, v___x_110_);
v___x_129_ = lean_nat_dec_le(v___x_128_, v_endExclusive_127_);
lean_dec(v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; uint8_t v___x_131_; 
v___x_130_ = lean_nat_add(v_line_107_, v___x_110_);
lean_dec(v_line_107_);
v___x_131_ = lean_nat_dec_lt(v___x_130_, v___x_121_);
if (v___x_131_ == 0)
{
lean_object* v___x_133_; 
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 2, v_q_120_);
lean_ctor_set(v___x_114_, 1, v___x_130_);
v___x_133_ = v___x_114_;
goto v_reusejp_132_;
}
else
{
lean_object* v_reuseFailAlloc_134_; 
v_reuseFailAlloc_134_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_134_, 0, v_source_106_);
lean_ctor_set(v_reuseFailAlloc_134_, 1, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_134_, 2, v_q_120_);
lean_ctor_set(v_reuseFailAlloc_134_, 3, v_stopPos_109_);
v___x_133_ = v_reuseFailAlloc_134_;
goto v_reusejp_132_;
}
v_reusejp_132_:
{
return v___x_133_;
}
}
else
{
lean_object* v___x_135_; lean_object* v_startInclusive_136_; lean_object* v___x_138_; 
lean_dec(v_q_120_);
v___x_135_ = lean_array_fget_borrowed(v_source_106_, v___x_130_);
v_startInclusive_136_ = lean_ctor_get(v___x_135_, 0);
lean_inc(v_startInclusive_136_);
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 2, v_startInclusive_136_);
lean_ctor_set(v___x_114_, 1, v___x_130_);
v___x_138_ = v___x_114_;
goto v_reusejp_137_;
}
else
{
lean_object* v_reuseFailAlloc_139_; 
v_reuseFailAlloc_139_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_139_, 0, v_source_106_);
lean_ctor_set(v_reuseFailAlloc_139_, 1, v___x_130_);
lean_ctor_set(v_reuseFailAlloc_139_, 2, v_startInclusive_136_);
lean_ctor_set(v_reuseFailAlloc_139_, 3, v_stopPos_109_);
v___x_138_ = v_reuseFailAlloc_139_;
goto v_reusejp_137_;
}
v_reusejp_137_:
{
return v___x_138_;
}
}
}
else
{
lean_object* v___x_141_; 
if (v_isShared_115_ == 0)
{
lean_ctor_set(v___x_114_, 2, v_q_120_);
v___x_141_ = v___x_114_;
goto v_reusejp_140_;
}
else
{
lean_object* v_reuseFailAlloc_142_; 
v_reuseFailAlloc_142_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_142_, 0, v_source_106_);
lean_ctor_set(v_reuseFailAlloc_142_, 1, v_line_107_);
lean_ctor_set(v_reuseFailAlloc_142_, 2, v_q_120_);
lean_ctor_set(v_reuseFailAlloc_142_, 3, v_stopPos_109_);
v___x_141_ = v_reuseFailAlloc_142_;
goto v_reusejp_140_;
}
v_reusejp_140_:
{
return v___x_141_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_drop1___boxed(lean_object* v_s_148_, lean_object* v_cur_149_){
_start:
{
lean_object* v_res_150_; 
v_res_150_ = l_Lean_Markdown_InlineCursor_drop1(v_s_148_, v_cur_149_);
lean_dec_ref(v_s_148_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(lean_object* v_s_151_, lean_object* v_cur_152_){
_start:
{
lean_object* v_startPos_153_; lean_object* v___x_154_; lean_object* v___x_155_; 
v_startPos_153_ = lean_ctor_get(v_cur_152_, 2);
lean_inc(v_startPos_153_);
lean_inc_ref(v_cur_152_);
v___x_154_ = l_Lean_Markdown_InlineCursor_toSubslice___redArg(v_cur_152_);
v___x_155_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_151_, v___x_154_, v_startPos_153_);
lean_dec_ref(v___x_154_);
if (lean_obj_tag(v___x_155_) == 0)
{
lean_object* v___x_156_; 
lean_dec(v_startPos_153_);
lean_dec_ref(v_cur_152_);
v___x_156_ = lean_box(0);
return v___x_156_;
}
else
{
lean_object* v_val_157_; lean_object* v___x_159_; uint8_t v_isShared_160_; uint8_t v_isSharedCheck_174_; 
v_val_157_ = lean_ctor_get(v___x_155_, 0);
v_isSharedCheck_174_ = !lean_is_exclusive(v___x_155_);
if (v_isSharedCheck_174_ == 0)
{
v___x_159_ = v___x_155_;
v_isShared_160_ = v_isSharedCheck_174_;
goto v_resetjp_158_;
}
else
{
lean_inc(v_val_157_);
lean_dec(v___x_155_);
v___x_159_ = lean_box(0);
v_isShared_160_ = v_isSharedCheck_174_;
goto v_resetjp_158_;
}
v_resetjp_158_:
{
lean_object* v_after_162_; lean_object* v___x_168_; lean_object* v_startPos_169_; lean_object* v___x_170_; lean_object* v___x_171_; uint8_t v___x_172_; 
v___x_168_ = l_Lean_Markdown_InlineCursor_drop1(v_s_151_, v_cur_152_);
v_startPos_169_ = lean_ctor_get(v___x_168_, 2);
v___x_170_ = lean_unsigned_to_nat(1u);
v___x_171_ = lean_nat_add(v_startPos_169_, v___x_170_);
v___x_172_ = lean_nat_dec_le(v___x_171_, v_val_157_);
lean_dec(v___x_171_);
if (v___x_172_ == 0)
{
v_after_162_ = v___x_168_;
goto v___jp_161_;
}
else
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Markdown_InlineCursor_drop1(v_s_151_, v___x_168_);
v_after_162_ = v___x_173_;
goto v___jp_161_;
}
v___jp_161_:
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; 
v___x_163_ = l_Lean_Markdown_subsliceClamped___redArg(v_startPos_153_, v_val_157_);
v___x_164_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_164_, 0, v___x_163_);
lean_ctor_set(v___x_164_, 1, v_after_162_);
if (v_isShared_160_ == 0)
{
lean_ctor_set(v___x_159_, 0, v___x_164_);
v___x_166_ = v___x_159_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v___x_164_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f___boxed(lean_object* v_s_175_, lean_object* v_cur_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(v_s_175_, v_cur_176_);
lean_dec_ref(v_s_175_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(lean_object* v_s_178_, lean_object* v_p_179_, lean_object* v_q_180_, lean_object* v_lineEnd_181_){
_start:
{
lean_object* v___x_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v___x_182_ = lean_unsigned_to_nat(1u);
v___x_183_ = lean_nat_add(v_q_180_, v___x_182_);
v___x_184_ = lean_nat_dec_le(v___x_183_, v_lineEnd_181_);
lean_dec(v___x_183_);
if (v___x_184_ == 0)
{
lean_dec_ref(v_p_179_);
return v_q_180_;
}
else
{
lean_object* v_str_185_; lean_object* v_startInclusive_186_; lean_object* v___x_187_; uint32_t v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; uint8_t v___x_191_; 
v_str_185_ = lean_ctor_get(v_s_178_, 0);
v_startInclusive_186_ = lean_ctor_get(v_s_178_, 1);
v___x_187_ = lean_nat_add(v_startInclusive_186_, v_q_180_);
v___x_188_ = lean_string_utf8_get_fast(v_str_185_, v___x_187_);
v___x_189_ = lean_box_uint32(v___x_188_);
lean_inc_ref(v_p_179_);
v___x_190_ = lean_apply_1(v_p_179_, v___x_189_);
v___x_191_ = lean_unbox(v___x_190_);
if (v___x_191_ == 0)
{
lean_dec(v___x_187_);
lean_dec_ref(v_p_179_);
return v_q_180_;
}
else
{
lean_object* v___x_192_; lean_object* v___x_193_; 
lean_dec(v_q_180_);
v___x_192_ = lean_string_utf8_next_fast(v_str_185_, v___x_187_);
lean_dec(v___x_187_);
v___x_193_ = lean_nat_sub(v___x_192_, v_startInclusive_186_);
v_q_180_ = v___x_193_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___boxed(lean_object* v_s_195_, lean_object* v_p_196_, lean_object* v_q_197_, lean_object* v_lineEnd_198_){
_start:
{
lean_object* v_res_199_; 
v_res_199_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(v_s_195_, v_p_196_, v_q_197_, v_lineEnd_198_);
lean_dec(v_lineEnd_198_);
lean_dec_ref(v_s_195_);
return v_res_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile(lean_object* v_s_200_, lean_object* v_cur_201_, lean_object* v_p_202_){
_start:
{
lean_object* v_source_203_; lean_object* v_line_204_; lean_object* v_startPos_205_; lean_object* v_stopPos_206_; lean_object* v___y_208_; lean_object* v___x_251_; uint8_t v___x_252_; 
v_source_203_ = lean_ctor_get(v_cur_201_, 0);
v_line_204_ = lean_ctor_get(v_cur_201_, 1);
v_startPos_205_ = lean_ctor_get(v_cur_201_, 2);
v_stopPos_206_ = lean_ctor_get(v_cur_201_, 3);
v___x_251_ = lean_array_get_size(v_source_203_);
v___x_252_ = lean_nat_dec_lt(v_line_204_, v___x_251_);
if (v___x_252_ == 0)
{
lean_inc(v_stopPos_206_);
v___y_208_ = v_stopPos_206_;
goto v___jp_207_;
}
else
{
lean_object* v___x_253_; lean_object* v_endExclusive_254_; lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; 
v___x_253_ = lean_array_fget_borrowed(v_source_203_, v_line_204_);
v_endExclusive_254_ = lean_ctor_get(v___x_253_, 1);
v___x_255_ = lean_unsigned_to_nat(1u);
v___x_256_ = lean_nat_add(v_endExclusive_254_, v___x_255_);
v___x_257_ = lean_nat_dec_le(v___x_256_, v_stopPos_206_);
lean_dec(v___x_256_);
if (v___x_257_ == 0)
{
lean_inc(v_stopPos_206_);
v___y_208_ = v_stopPos_206_;
goto v___jp_207_;
}
else
{
lean_inc(v_endExclusive_254_);
v___y_208_ = v_endExclusive_254_;
goto v___jp_207_;
}
}
v___jp_207_:
{
lean_object* v_pos_209_; lean_object* v___x_210_; lean_object* v___x_211_; uint8_t v___x_212_; 
lean_inc(v_startPos_205_);
lean_inc_ref(v_p_202_);
v_pos_209_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(v_s_200_, v_p_202_, v_startPos_205_, v___y_208_);
v___x_210_ = lean_unsigned_to_nat(1u);
v___x_211_ = lean_nat_add(v_pos_209_, v___x_210_);
v___x_212_ = lean_nat_dec_le(v___x_211_, v___y_208_);
lean_dec(v___x_211_);
if (v___x_212_ == 0)
{
uint8_t v_decide_213_; 
v_decide_213_ = lean_nat_dec_eq(v___y_208_, v_stopPos_206_);
if (v_decide_213_ == 0)
{
lean_object* v___x_214_; 
lean_dec(v_pos_209_);
v___x_214_ = l_String_Slice_Pos_prev_x3f(v_s_200_, v___y_208_);
lean_dec(v___y_208_);
if (lean_obj_tag(v___x_214_) == 0)
{
lean_dec_ref(v_p_202_);
return v_cur_201_;
}
else
{
lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_224_; 
lean_inc(v_stopPos_206_);
lean_inc(v_line_204_);
lean_inc_ref(v_source_203_);
v_isSharedCheck_224_ = !lean_is_exclusive(v_cur_201_);
if (v_isSharedCheck_224_ == 0)
{
lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; lean_object* v_unused_228_; 
v_unused_225_ = lean_ctor_get(v_cur_201_, 3);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_cur_201_, 2);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_cur_201_, 1);
lean_dec(v_unused_227_);
v_unused_228_ = lean_ctor_get(v_cur_201_, 0);
lean_dec(v_unused_228_);
v___x_216_ = v_cur_201_;
v_isShared_217_ = v_isSharedCheck_224_;
goto v_resetjp_215_;
}
else
{
lean_dec(v_cur_201_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_224_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v_val_218_; lean_object* v___x_220_; 
v_val_218_ = lean_ctor_get(v___x_214_, 0);
lean_inc(v_val_218_);
lean_dec_ref_known(v___x_214_, 1);
if (v_isShared_217_ == 0)
{
lean_ctor_set(v___x_216_, 2, v_val_218_);
v___x_220_ = v___x_216_;
goto v_reusejp_219_;
}
else
{
lean_object* v_reuseFailAlloc_223_; 
v_reuseFailAlloc_223_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_223_, 0, v_source_203_);
lean_ctor_set(v_reuseFailAlloc_223_, 1, v_line_204_);
lean_ctor_set(v_reuseFailAlloc_223_, 2, v_val_218_);
lean_ctor_set(v_reuseFailAlloc_223_, 3, v_stopPos_206_);
v___x_220_ = v_reuseFailAlloc_223_;
goto v_reusejp_219_;
}
v_reusejp_219_:
{
lean_object* v___x_221_; 
v___x_221_ = l_Lean_Markdown_InlineCursor_drop1(v_s_200_, v___x_220_);
v_cur_201_ = v___x_221_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_230_; uint8_t v_isShared_231_; uint8_t v_isSharedCheck_235_; 
lean_inc(v_stopPos_206_);
lean_inc(v_line_204_);
lean_inc_ref(v_source_203_);
lean_dec(v___y_208_);
lean_dec_ref(v_p_202_);
v_isSharedCheck_235_ = !lean_is_exclusive(v_cur_201_);
if (v_isSharedCheck_235_ == 0)
{
lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; lean_object* v_unused_239_; 
v_unused_236_ = lean_ctor_get(v_cur_201_, 3);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_cur_201_, 2);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_cur_201_, 1);
lean_dec(v_unused_238_);
v_unused_239_ = lean_ctor_get(v_cur_201_, 0);
lean_dec(v_unused_239_);
v___x_230_ = v_cur_201_;
v_isShared_231_ = v_isSharedCheck_235_;
goto v_resetjp_229_;
}
else
{
lean_dec(v_cur_201_);
v___x_230_ = lean_box(0);
v_isShared_231_ = v_isSharedCheck_235_;
goto v_resetjp_229_;
}
v_resetjp_229_:
{
lean_object* v___x_233_; 
if (v_isShared_231_ == 0)
{
lean_ctor_set(v___x_230_, 2, v_pos_209_);
v___x_233_ = v___x_230_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_234_; 
v_reuseFailAlloc_234_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_234_, 0, v_source_203_);
lean_ctor_set(v_reuseFailAlloc_234_, 1, v_line_204_);
lean_ctor_set(v_reuseFailAlloc_234_, 2, v_pos_209_);
lean_ctor_set(v_reuseFailAlloc_234_, 3, v_stopPos_206_);
v___x_233_ = v_reuseFailAlloc_234_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
return v___x_233_;
}
}
}
}
else
{
lean_object* v___x_241_; uint8_t v_isShared_242_; uint8_t v_isSharedCheck_246_; 
lean_inc(v_stopPos_206_);
lean_inc(v_line_204_);
lean_inc_ref(v_source_203_);
lean_dec(v___y_208_);
lean_dec_ref(v_p_202_);
v_isSharedCheck_246_ = !lean_is_exclusive(v_cur_201_);
if (v_isSharedCheck_246_ == 0)
{
lean_object* v_unused_247_; lean_object* v_unused_248_; lean_object* v_unused_249_; lean_object* v_unused_250_; 
v_unused_247_ = lean_ctor_get(v_cur_201_, 3);
lean_dec(v_unused_247_);
v_unused_248_ = lean_ctor_get(v_cur_201_, 2);
lean_dec(v_unused_248_);
v_unused_249_ = lean_ctor_get(v_cur_201_, 1);
lean_dec(v_unused_249_);
v_unused_250_ = lean_ctor_get(v_cur_201_, 0);
lean_dec(v_unused_250_);
v___x_241_ = v_cur_201_;
v_isShared_242_ = v_isSharedCheck_246_;
goto v_resetjp_240_;
}
else
{
lean_dec(v_cur_201_);
v___x_241_ = lean_box(0);
v_isShared_242_ = v_isSharedCheck_246_;
goto v_resetjp_240_;
}
v_resetjp_240_:
{
lean_object* v___x_244_; 
if (v_isShared_242_ == 0)
{
lean_ctor_set(v___x_241_, 2, v_pos_209_);
v___x_244_ = v___x_241_;
goto v_reusejp_243_;
}
else
{
lean_object* v_reuseFailAlloc_245_; 
v_reuseFailAlloc_245_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_245_, 0, v_source_203_);
lean_ctor_set(v_reuseFailAlloc_245_, 1, v_line_204_);
lean_ctor_set(v_reuseFailAlloc_245_, 2, v_pos_209_);
lean_ctor_set(v_reuseFailAlloc_245_, 3, v_stopPos_206_);
v___x_244_ = v_reuseFailAlloc_245_;
goto v_reusejp_243_;
}
v_reusejp_243_:
{
return v___x_244_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___boxed(lean_object* v_s_258_, lean_object* v_cur_259_, lean_object* v_p_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l_Lean_Markdown_InlineCursor_skipWhile(v_s_258_, v_cur_259_, v_p_260_);
lean_dec_ref(v_s_258_);
return v_res_261_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(lean_object* v_x_262_, lean_object* v_x_263_){
_start:
{
if (lean_obj_tag(v_x_262_) == 0)
{
if (lean_obj_tag(v_x_263_) == 0)
{
uint8_t v___x_264_; 
v___x_264_ = 1;
return v___x_264_;
}
else
{
uint8_t v___x_265_; 
v___x_265_ = 0;
return v___x_265_;
}
}
else
{
if (lean_obj_tag(v_x_263_) == 0)
{
uint8_t v___x_266_; 
v___x_266_ = 0;
return v___x_266_;
}
else
{
lean_object* v_val_267_; lean_object* v_val_268_; uint32_t v___x_269_; uint32_t v___x_270_; uint8_t v___x_271_; 
v_val_267_ = lean_ctor_get(v_x_262_, 0);
v_val_268_ = lean_ctor_get(v_x_263_, 0);
v___x_269_ = lean_unbox_uint32(v_val_267_);
v___x_270_ = lean_unbox_uint32(v_val_268_);
v___x_271_ = lean_uint32_dec_eq(v___x_269_, v___x_270_);
return v___x_271_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0___boxed(lean_object* v_x_272_, lean_object* v_x_273_){
_start:
{
uint8_t v_res_274_; lean_object* v_r_275_; 
v_res_274_ = l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(v_x_272_, v_x_273_);
lean_dec(v_x_273_);
lean_dec(v_x_272_);
v_r_275_ = lean_box(v_res_274_);
return v_r_275_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseChar_x3f(lean_object* v_s_276_, uint32_t v_c_277_, lean_object* v_cur_278_){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; 
v___x_279_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_276_, v_cur_278_);
v___x_280_ = lean_box_uint32(v_c_277_);
v___x_281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_281_, 0, v___x_280_);
v___x_282_ = l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(v___x_279_, v___x_281_);
lean_dec_ref_known(v___x_281_, 1);
lean_dec(v___x_279_);
if (v___x_282_ == 0)
{
lean_object* v___x_283_; 
lean_dec_ref(v_cur_278_);
v___x_283_ = lean_box(0);
return v___x_283_;
}
else
{
lean_object* v___x_284_; 
v___x_284_ = l_Lean_Markdown_InlineCursor_charSubslice_x3f(v_s_276_, v_cur_278_);
if (lean_obj_tag(v___x_284_) == 0)
{
lean_object* v___x_285_; 
lean_dec_ref(v_cur_278_);
v___x_285_ = lean_box(0);
return v___x_285_;
}
else
{
lean_object* v_val_286_; lean_object* v___x_288_; uint8_t v_isShared_289_; uint8_t v_isSharedCheck_295_; 
v_val_286_ = lean_ctor_get(v___x_284_, 0);
v_isSharedCheck_295_ = !lean_is_exclusive(v___x_284_);
if (v_isSharedCheck_295_ == 0)
{
v___x_288_ = v___x_284_;
v_isShared_289_ = v_isSharedCheck_295_;
goto v_resetjp_287_;
}
else
{
lean_inc(v_val_286_);
lean_dec(v___x_284_);
v___x_288_ = lean_box(0);
v_isShared_289_ = v_isSharedCheck_295_;
goto v_resetjp_287_;
}
v_resetjp_287_:
{
lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_293_; 
v___x_290_ = l_Lean_Markdown_InlineCursor_drop1(v_s_276_, v_cur_278_);
v___x_291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_291_, 0, v_val_286_);
lean_ctor_set(v___x_291_, 1, v___x_290_);
if (v_isShared_289_ == 0)
{
lean_ctor_set(v___x_288_, 0, v___x_291_);
v___x_293_ = v___x_288_;
goto v_reusejp_292_;
}
else
{
lean_object* v_reuseFailAlloc_294_; 
v_reuseFailAlloc_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_294_, 0, v___x_291_);
v___x_293_ = v_reuseFailAlloc_294_;
goto v_reusejp_292_;
}
v_reusejp_292_:
{
return v___x_293_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseChar_x3f___boxed(lean_object* v_s_296_, lean_object* v_c_297_, lean_object* v_cur_298_){
_start:
{
uint32_t v_c_boxed_299_; lean_object* v_res_300_; 
v_c_boxed_299_ = lean_unbox_uint32(v_c_297_);
lean_dec(v_c_297_);
v_res_300_ = l_Lean_Markdown_InlineCursor_parseChar_x3f(v_s_296_, v_c_boxed_299_, v_cur_298_);
lean_dec_ref(v_s_296_);
return v_res_300_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(lean_object* v_s_301_, uint32_t v_c_302_, lean_object* v_cur_303_, lean_object* v_n_304_){
_start:
{
lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; uint8_t v___x_308_; 
v___x_305_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_301_, v_cur_303_);
v___x_306_ = lean_box_uint32(v_c_302_);
v___x_307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_307_, 0, v___x_306_);
v___x_308_ = l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(v___x_305_, v___x_307_);
lean_dec_ref_known(v___x_307_, 1);
lean_dec(v___x_305_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; 
v___x_309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_309_, 0, v_cur_303_);
lean_ctor_set(v___x_309_, 1, v_n_304_);
return v___x_309_;
}
else
{
lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_310_ = l_Lean_Markdown_InlineCursor_drop1(v_s_301_, v_cur_303_);
v___x_311_ = lean_unsigned_to_nat(1u);
v___x_312_ = lean_nat_add(v_n_304_, v___x_311_);
lean_dec(v_n_304_);
v_cur_303_ = v___x_310_;
v_n_304_ = v___x_312_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go___boxed(lean_object* v_s_314_, lean_object* v_c_315_, lean_object* v_cur_316_, lean_object* v_n_317_){
_start:
{
uint32_t v_c_boxed_318_; lean_object* v_res_319_; 
v_c_boxed_318_ = lean_unbox_uint32(v_c_315_);
lean_dec(v_c_315_);
v_res_319_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(v_s_314_, v_c_boxed_318_, v_cur_316_, v_n_317_);
lean_dec_ref(v_s_314_);
return v_res_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_takeSequence(lean_object* v_s_320_, uint32_t v_c_321_, lean_object* v_cur_322_){
_start:
{
lean_object* v___x_323_; lean_object* v___x_324_; 
v___x_323_ = lean_unsigned_to_nat(0u);
v___x_324_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(v_s_320_, v_c_321_, v_cur_322_, v___x_323_);
return v___x_324_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_takeSequence___boxed(lean_object* v_s_325_, lean_object* v_c_326_, lean_object* v_cur_327_){
_start:
{
uint32_t v_c_boxed_328_; lean_object* v_res_329_; 
v_c_boxed_328_ = lean_unbox_uint32(v_c_326_);
lean_dec(v_c_326_);
v_res_329_ = l_Lean_Markdown_InlineCursor_takeSequence(v_s_325_, v_c_boxed_328_, v_cur_327_);
lean_dec_ref(v_s_325_);
return v_res_329_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg___lam__0(lean_object* v_toPure_330_, lean_object* v_a_331_){
_start:
{
lean_object* v_refs_332_; lean_object* v___x_333_; 
v_refs_332_ = lean_ctor_get(v_a_331_, 0);
lean_inc_ref(v_refs_332_);
lean_dec_ref(v_a_331_);
v___x_333_ = lean_apply_2(v_toPure_330_, lean_box(0), v_refs_332_);
return v___x_333_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg(lean_object* v_inst_334_, lean_object* v_a_335_){
_start:
{
lean_object* v_toApplicative_336_; lean_object* v_toBind_337_; lean_object* v_toPure_338_; lean_object* v___f_339_; lean_object* v___x_340_; lean_object* v___x_341_; 
v_toApplicative_336_ = lean_ctor_get(v_inst_334_, 0);
lean_inc_ref(v_toApplicative_336_);
v_toBind_337_ = lean_ctor_get(v_inst_334_, 1);
lean_inc(v_toBind_337_);
lean_dec_ref(v_inst_334_);
v_toPure_338_ = lean_ctor_get(v_toApplicative_336_, 1);
lean_inc_n(v_toPure_338_, 2);
lean_dec_ref(v_toApplicative_336_);
v___f_339_ = lean_alloc_closure((void*)(l_Lean_Markdown_refTable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_339_, 0, v_toPure_338_);
lean_inc_ref(v_a_335_);
v___x_340_ = lean_apply_2(v_toPure_338_, lean_box(0), v_a_335_);
v___x_341_ = lean_apply_4(v_toBind_337_, lean_box(0), lean_box(0), v___x_340_, v___f_339_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg___boxed(lean_object* v_inst_342_, lean_object* v_a_343_){
_start:
{
lean_object* v_res_344_; 
v_res_344_ = l_Lean_Markdown_refTable___redArg(v_inst_342_, v_a_343_);
lean_dec_ref(v_a_343_);
return v_res_344_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable(lean_object* v_s_345_, lean_object* v_m_346_, lean_object* v_inst_347_, lean_object* v_a_348_){
_start:
{
lean_object* v_toApplicative_349_; lean_object* v_toBind_350_; lean_object* v_toPure_351_; lean_object* v___f_352_; lean_object* v___x_353_; lean_object* v___x_354_; 
v_toApplicative_349_ = lean_ctor_get(v_inst_347_, 0);
lean_inc_ref(v_toApplicative_349_);
v_toBind_350_ = lean_ctor_get(v_inst_347_, 1);
lean_inc(v_toBind_350_);
lean_dec_ref(v_inst_347_);
v_toPure_351_ = lean_ctor_get(v_toApplicative_349_, 1);
lean_inc_n(v_toPure_351_, 2);
lean_dec_ref(v_toApplicative_349_);
v___f_352_ = lean_alloc_closure((void*)(l_Lean_Markdown_refTable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_352_, 0, v_toPure_351_);
lean_inc_ref(v_a_348_);
v___x_353_ = lean_apply_2(v_toPure_351_, lean_box(0), v_a_348_);
v___x_354_ = lean_apply_4(v_toBind_350_, lean_box(0), lean_box(0), v___x_353_, v___f_352_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___boxed(lean_object* v_s_355_, lean_object* v_m_356_, lean_object* v_inst_357_, lean_object* v_a_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_Markdown_refTable(v_s_355_, v_m_356_, v_inst_357_, v_a_358_);
lean_dec_ref(v_a_358_);
lean_dec_ref(v_s_355_);
return v_res_359_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg___lam__0(lean_object* v_toPure_360_, lean_object* v_a_361_){
_start:
{
lean_object* v_src_362_; lean_object* v___x_363_; 
v_src_362_ = lean_ctor_get(v_a_361_, 1);
lean_inc_ref(v_src_362_);
lean_dec_ref(v_a_361_);
v___x_363_ = lean_apply_2(v_toPure_360_, lean_box(0), v_src_362_);
return v___x_363_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg(lean_object* v_inst_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_toApplicative_366_; lean_object* v_toBind_367_; lean_object* v_toPure_368_; lean_object* v___f_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v_toApplicative_366_ = lean_ctor_get(v_inst_364_, 0);
lean_inc_ref(v_toApplicative_366_);
v_toBind_367_ = lean_ctor_get(v_inst_364_, 1);
lean_inc(v_toBind_367_);
lean_dec_ref(v_inst_364_);
v_toPure_368_ = lean_ctor_get(v_toApplicative_366_, 1);
lean_inc_n(v_toPure_368_, 2);
lean_dec_ref(v_toApplicative_366_);
v___f_369_ = lean_alloc_closure((void*)(l_Lean_Markdown_inlineSource___redArg___lam__0), 2, 1);
lean_closure_set(v___f_369_, 0, v_toPure_368_);
lean_inc_ref(v_a_365_);
v___x_370_ = lean_apply_2(v_toPure_368_, lean_box(0), v_a_365_);
v___x_371_ = lean_apply_4(v_toBind_367_, lean_box(0), lean_box(0), v___x_370_, v___f_369_);
return v___x_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg___boxed(lean_object* v_inst_372_, lean_object* v_a_373_){
_start:
{
lean_object* v_res_374_; 
v_res_374_ = l_Lean_Markdown_inlineSource___redArg(v_inst_372_, v_a_373_);
lean_dec_ref(v_a_373_);
return v_res_374_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource(lean_object* v_s_375_, lean_object* v_m_376_, lean_object* v_inst_377_, lean_object* v_a_378_){
_start:
{
lean_object* v_toApplicative_379_; lean_object* v_toBind_380_; lean_object* v_toPure_381_; lean_object* v___f_382_; lean_object* v___x_383_; lean_object* v___x_384_; 
v_toApplicative_379_ = lean_ctor_get(v_inst_377_, 0);
lean_inc_ref(v_toApplicative_379_);
v_toBind_380_ = lean_ctor_get(v_inst_377_, 1);
lean_inc(v_toBind_380_);
lean_dec_ref(v_inst_377_);
v_toPure_381_ = lean_ctor_get(v_toApplicative_379_, 1);
lean_inc_n(v_toPure_381_, 2);
lean_dec_ref(v_toApplicative_379_);
v___f_382_ = lean_alloc_closure((void*)(l_Lean_Markdown_inlineSource___redArg___lam__0), 2, 1);
lean_closure_set(v___f_382_, 0, v_toPure_381_);
lean_inc_ref(v_a_378_);
v___x_383_ = lean_apply_2(v_toPure_381_, lean_box(0), v_a_378_);
v___x_384_ = lean_apply_4(v_toBind_380_, lean_box(0), lean_box(0), v___x_383_, v___f_382_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___boxed(lean_object* v_s_385_, lean_object* v_m_386_, lean_object* v_inst_387_, lean_object* v_a_388_){
_start:
{
lean_object* v_res_389_; 
v_res_389_ = l_Lean_Markdown_inlineSource(v_s_385_, v_m_386_, v_inst_387_, v_a_388_);
lean_dec_ref(v_a_388_);
lean_dec_ref(v_s_385_);
return v_res_389_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___lam__0(lean_object* v_toPure_390_, lean_object* v_a_391_){
_start:
{
uint8_t v_extensions_392_; lean_object* v___x_393_; lean_object* v___x_394_; 
v_extensions_392_ = lean_ctor_get_uint8(v_a_391_, sizeof(void*)*2);
v___x_393_ = lean_box(v_extensions_392_);
v___x_394_ = lean_apply_2(v_toPure_390_, lean_box(0), v___x_393_);
return v___x_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___lam__0___boxed(lean_object* v_toPure_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_res_397_; 
v_res_397_ = l_Lean_Markdown_extensions___redArg___lam__0(v_toPure_395_, v_a_396_);
lean_dec_ref(v_a_396_);
return v_res_397_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg(lean_object* v_inst_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_toApplicative_400_; lean_object* v_toBind_401_; lean_object* v_toPure_402_; lean_object* v___f_403_; lean_object* v___x_404_; lean_object* v___x_405_; 
v_toApplicative_400_ = lean_ctor_get(v_inst_398_, 0);
lean_inc_ref(v_toApplicative_400_);
v_toBind_401_ = lean_ctor_get(v_inst_398_, 1);
lean_inc(v_toBind_401_);
lean_dec_ref(v_inst_398_);
v_toPure_402_ = lean_ctor_get(v_toApplicative_400_, 1);
lean_inc_n(v_toPure_402_, 2);
lean_dec_ref(v_toApplicative_400_);
v___f_403_ = lean_alloc_closure((void*)(l_Lean_Markdown_extensions___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_403_, 0, v_toPure_402_);
lean_inc_ref(v_a_399_);
v___x_404_ = lean_apply_2(v_toPure_402_, lean_box(0), v_a_399_);
v___x_405_ = lean_apply_4(v_toBind_401_, lean_box(0), lean_box(0), v___x_404_, v___f_403_);
return v___x_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___boxed(lean_object* v_inst_406_, lean_object* v_a_407_){
_start:
{
lean_object* v_res_408_; 
v_res_408_ = l_Lean_Markdown_extensions___redArg(v_inst_406_, v_a_407_);
lean_dec_ref(v_a_407_);
return v_res_408_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions(lean_object* v_s_409_, lean_object* v_m_410_, lean_object* v_inst_411_, lean_object* v_a_412_){
_start:
{
lean_object* v_toApplicative_413_; lean_object* v_toBind_414_; lean_object* v_toPure_415_; lean_object* v___f_416_; lean_object* v___x_417_; lean_object* v___x_418_; 
v_toApplicative_413_ = lean_ctor_get(v_inst_411_, 0);
lean_inc_ref(v_toApplicative_413_);
v_toBind_414_ = lean_ctor_get(v_inst_411_, 1);
lean_inc(v_toBind_414_);
lean_dec_ref(v_inst_411_);
v_toPure_415_ = lean_ctor_get(v_toApplicative_413_, 1);
lean_inc_n(v_toPure_415_, 2);
lean_dec_ref(v_toApplicative_413_);
v___f_416_ = lean_alloc_closure((void*)(l_Lean_Markdown_extensions___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_416_, 0, v_toPure_415_);
lean_inc_ref(v_a_412_);
v___x_417_ = lean_apply_2(v_toPure_415_, lean_box(0), v_a_412_);
v___x_418_ = lean_apply_4(v_toBind_414_, lean_box(0), lean_box(0), v___x_417_, v___f_416_);
return v___x_418_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___boxed(lean_object* v_s_419_, lean_object* v_m_420_, lean_object* v_inst_421_, lean_object* v_a_422_){
_start:
{
lean_object* v_res_423_; 
v_res_423_ = l_Lean_Markdown_extensions(v_s_419_, v_m_420_, v_inst_421_, v_a_422_);
lean_dec_ref(v_a_422_);
lean_dec_ref(v_s_419_);
return v_res_423_;
}
}
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Inline(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Inline(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_InlineCursor(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_Array_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Inline(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_InlineCursor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_InlineCursor(builtin);
}
#ifdef __cplusplus
}
#endif
