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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
lean_object* v_startPos_47_; lean_object* v_stopPos_48_; uint8_t v___x_49_; 
v_startPos_47_ = lean_ctor_get(v_cur_46_, 2);
v_stopPos_48_ = lean_ctor_get(v_cur_46_, 3);
v___x_49_ = lean_nat_dec_lt(v_startPos_47_, v_stopPos_48_);
if (v___x_49_ == 0)
{
lean_object* v___x_50_; 
v___x_50_ = lean_box(0);
return v___x_50_;
}
else
{
lean_object* v_str_51_; lean_object* v_startInclusive_52_; lean_object* v_endExclusive_53_; lean_object* v___x_54_; uint8_t v_decide_55_; 
v_str_51_ = lean_ctor_get(v_s_45_, 0);
v_startInclusive_52_ = lean_ctor_get(v_s_45_, 1);
v_endExclusive_53_ = lean_ctor_get(v_s_45_, 2);
v___x_54_ = lean_nat_sub(v_endExclusive_53_, v_startInclusive_52_);
v_decide_55_ = lean_nat_dec_eq(v_startPos_47_, v___x_54_);
lean_dec(v___x_54_);
if (v_decide_55_ == 0)
{
lean_object* v___x_56_; uint32_t v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_56_ = lean_nat_add(v_startInclusive_52_, v_startPos_47_);
v___x_57_ = lean_string_utf8_get_fast(v_str_51_, v___x_56_);
lean_dec(v___x_56_);
v___x_58_ = lean_box_uint32(v___x_57_);
v___x_59_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
return v___x_59_;
}
else
{
lean_object* v___x_60_; 
v___x_60_ = lean_box(0);
return v___x_60_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front_x3f___boxed(lean_object* v_s_61_, lean_object* v_cur_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_61_, v_cur_62_);
lean_dec_ref(v_cur_62_);
lean_dec_ref(v_s_61_);
return v_res_63_;
}
}
LEAN_EXPORT uint32_t l_Lean_Markdown_InlineCursor_front(lean_object* v_s_64_, lean_object* v_cur_65_){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_64_, v_cur_65_);
if (!lean_is_scalar(v___x_66_))
{
lean_object* v_val_68_; uint32_t v___x_69_; 
v_val_68_ = lean_ctor_get(v___x_66_, 0);
lean_inc(v_val_68_);
lean_dec_ref_known(v___x_66_, 1);
v___x_69_ = lean_unbox_uint32(v_val_68_);
lean_dec(v_val_68_);
return v___x_69_;
}
else
{
uint32_t v___x_67_; 
v___x_67_ = 65;
return v___x_67_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_front___boxed(lean_object* v_s_70_, lean_object* v_cur_71_){
_start:
{
uint32_t v_res_72_; lean_object* v_r_73_; 
v_res_72_ = l_Lean_Markdown_InlineCursor_front(v_s_70_, v_cur_71_);
lean_dec_ref(v_cur_71_);
lean_dec_ref(v_s_70_);
v_r_73_ = lean_box_uint32(v_res_72_);
return v_r_73_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice___redArg(lean_object* v_cur_74_){
_start:
{
lean_object* v_startPos_75_; lean_object* v_stopPos_76_; lean_object* v___x_77_; 
v_startPos_75_ = lean_ctor_get(v_cur_74_, 2);
lean_inc(v_startPos_75_);
v_stopPos_76_ = lean_ctor_get(v_cur_74_, 3);
lean_inc(v_stopPos_76_);
lean_dec_ref(v_cur_74_);
v___x_77_ = l_Lean_Markdown_subsliceClamped___redArg(v_startPos_75_, v_stopPos_76_);
return v___x_77_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice(lean_object* v_s_78_, lean_object* v_cur_79_){
_start:
{
lean_object* v___x_80_; 
v___x_80_ = l_Lean_Markdown_InlineCursor_toSubslice___redArg(v_cur_79_);
return v___x_80_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_toSubslice___boxed(lean_object* v_s_81_, lean_object* v_cur_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_Lean_Markdown_InlineCursor_toSubslice(v_s_81_, v_cur_82_);
lean_dec_ref(v_s_81_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_charSubslice_x3f(lean_object* v_s_84_, lean_object* v_cur_85_){
_start:
{
lean_object* v_startPos_86_; lean_object* v_stopPos_87_; uint8_t v___x_88_; 
v_startPos_86_ = lean_ctor_get(v_cur_85_, 2);
v_stopPos_87_ = lean_ctor_get(v_cur_85_, 3);
v___x_88_ = lean_nat_dec_lt(v_startPos_86_, v_stopPos_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; 
v___x_89_ = lean_box(0);
return v___x_89_;
}
else
{
lean_object* v_str_90_; lean_object* v_startInclusive_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v_str_90_ = lean_ctor_get(v_s_84_, 0);
v_startInclusive_91_ = lean_ctor_get(v_s_84_, 1);
v___x_92_ = lean_nat_add(v_startInclusive_91_, v_startPos_86_);
v___x_93_ = lean_string_utf8_next_fast(v_str_90_, v___x_92_);
lean_dec(v___x_92_);
v___x_94_ = lean_nat_sub(v___x_93_, v_startInclusive_91_);
lean_inc(v_startPos_86_);
v___x_95_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_95_, 0, v_startPos_86_);
lean_ctor_set(v___x_95_, 1, v___x_94_);
v___x_96_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_96_, 0, v___x_95_);
return v___x_96_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_charSubslice_x3f___boxed(lean_object* v_s_97_, lean_object* v_cur_98_){
_start:
{
lean_object* v_res_99_; 
v_res_99_ = l_Lean_Markdown_InlineCursor_charSubslice_x3f(v_s_97_, v_cur_98_);
lean_dec_ref(v_cur_98_);
lean_dec_ref(v_s_97_);
return v_res_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_drop1(lean_object* v_s_100_, lean_object* v_cur_101_){
_start:
{
lean_object* v_source_102_; lean_object* v_line_103_; lean_object* v_startPos_104_; lean_object* v_stopPos_105_; uint8_t v___x_106_; 
v_source_102_ = lean_ctor_get(v_cur_101_, 0);
v_line_103_ = lean_ctor_get(v_cur_101_, 1);
v_startPos_104_ = lean_ctor_get(v_cur_101_, 2);
v_stopPos_105_ = lean_ctor_get(v_cur_101_, 3);
v___x_106_ = lean_nat_dec_lt(v_startPos_104_, v_stopPos_105_);
if (v___x_106_ == 0)
{
return v_cur_101_;
}
else
{
lean_object* v___x_108_; uint8_t v_isShared_109_; uint8_t v_isSharedCheck_137_; 
lean_inc(v_stopPos_105_);
lean_inc(v_startPos_104_);
lean_inc(v_line_103_);
lean_inc_ref(v_source_102_);
v_isSharedCheck_137_ = !lean_is_exclusive(v_cur_101_);
if (v_isSharedCheck_137_ == 0)
{
lean_object* v_unused_138_; lean_object* v_unused_139_; lean_object* v_unused_140_; lean_object* v_unused_141_; 
v_unused_138_ = lean_ctor_get(v_cur_101_, 3);
lean_dec(v_unused_138_);
v_unused_139_ = lean_ctor_get(v_cur_101_, 2);
lean_dec(v_unused_139_);
v_unused_140_ = lean_ctor_get(v_cur_101_, 1);
lean_dec(v_unused_140_);
v_unused_141_ = lean_ctor_get(v_cur_101_, 0);
lean_dec(v_unused_141_);
v___x_108_ = v_cur_101_;
v_isShared_109_ = v_isSharedCheck_137_;
goto v_resetjp_107_;
}
else
{
lean_dec(v_cur_101_);
v___x_108_ = lean_box(0);
v_isShared_109_ = v_isSharedCheck_137_;
goto v_resetjp_107_;
}
v_resetjp_107_:
{
lean_object* v_str_110_; lean_object* v_startInclusive_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v_q_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v_str_110_ = lean_ctor_get(v_s_100_, 0);
v_startInclusive_111_ = lean_ctor_get(v_s_100_, 1);
v___x_112_ = lean_nat_add(v_startInclusive_111_, v_startPos_104_);
lean_dec(v_startPos_104_);
v___x_113_ = lean_string_utf8_next_fast(v_str_110_, v___x_112_);
lean_dec(v___x_112_);
v_q_114_ = lean_nat_sub(v___x_113_, v_startInclusive_111_);
v___x_115_ = lean_array_get_size(v_source_102_);
v___x_116_ = lean_nat_dec_lt(v_line_103_, v___x_115_);
if (v___x_116_ == 0)
{
lean_object* v___x_118_; 
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 2, v_q_114_);
v___x_118_ = v___x_108_;
goto v_reusejp_117_;
}
else
{
lean_object* v_reuseFailAlloc_119_; 
v_reuseFailAlloc_119_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_119_, 0, v_source_102_);
lean_ctor_set(v_reuseFailAlloc_119_, 1, v_line_103_);
lean_ctor_set(v_reuseFailAlloc_119_, 2, v_q_114_);
lean_ctor_set(v_reuseFailAlloc_119_, 3, v_stopPos_105_);
v___x_118_ = v_reuseFailAlloc_119_;
goto v_reusejp_117_;
}
v_reusejp_117_:
{
return v___x_118_;
}
}
else
{
lean_object* v___x_120_; lean_object* v_endExclusive_121_; uint8_t v___x_122_; 
v___x_120_ = lean_array_fget_borrowed(v_source_102_, v_line_103_);
v_endExclusive_121_ = lean_ctor_get(v___x_120_, 1);
v___x_122_ = lean_nat_dec_lt(v_q_114_, v_endExclusive_121_);
if (v___x_122_ == 0)
{
lean_object* v___x_123_; lean_object* v___x_124_; uint8_t v___x_125_; 
v___x_123_ = lean_unsigned_to_nat(1u);
v___x_124_ = lean_nat_add(v_line_103_, v___x_123_);
lean_dec(v_line_103_);
v___x_125_ = lean_nat_dec_lt(v___x_124_, v___x_115_);
if (v___x_125_ == 0)
{
lean_object* v___x_127_; 
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 2, v_q_114_);
lean_ctor_set(v___x_108_, 1, v___x_124_);
v___x_127_ = v___x_108_;
goto v_reusejp_126_;
}
else
{
lean_object* v_reuseFailAlloc_128_; 
v_reuseFailAlloc_128_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_128_, 0, v_source_102_);
lean_ctor_set(v_reuseFailAlloc_128_, 1, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_128_, 2, v_q_114_);
lean_ctor_set(v_reuseFailAlloc_128_, 3, v_stopPos_105_);
v___x_127_ = v_reuseFailAlloc_128_;
goto v_reusejp_126_;
}
v_reusejp_126_:
{
return v___x_127_;
}
}
else
{
lean_object* v___x_129_; lean_object* v_startInclusive_130_; lean_object* v___x_132_; 
lean_dec(v_q_114_);
v___x_129_ = lean_array_fget_borrowed(v_source_102_, v___x_124_);
v_startInclusive_130_ = lean_ctor_get(v___x_129_, 0);
lean_inc(v_startInclusive_130_);
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 2, v_startInclusive_130_);
lean_ctor_set(v___x_108_, 1, v___x_124_);
v___x_132_ = v___x_108_;
goto v_reusejp_131_;
}
else
{
lean_object* v_reuseFailAlloc_133_; 
v_reuseFailAlloc_133_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_133_, 0, v_source_102_);
lean_ctor_set(v_reuseFailAlloc_133_, 1, v___x_124_);
lean_ctor_set(v_reuseFailAlloc_133_, 2, v_startInclusive_130_);
lean_ctor_set(v_reuseFailAlloc_133_, 3, v_stopPos_105_);
v___x_132_ = v_reuseFailAlloc_133_;
goto v_reusejp_131_;
}
v_reusejp_131_:
{
return v___x_132_;
}
}
}
else
{
lean_object* v___x_135_; 
if (v_isShared_109_ == 0)
{
lean_ctor_set(v___x_108_, 2, v_q_114_);
v___x_135_ = v___x_108_;
goto v_reusejp_134_;
}
else
{
lean_object* v_reuseFailAlloc_136_; 
v_reuseFailAlloc_136_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_136_, 0, v_source_102_);
lean_ctor_set(v_reuseFailAlloc_136_, 1, v_line_103_);
lean_ctor_set(v_reuseFailAlloc_136_, 2, v_q_114_);
lean_ctor_set(v_reuseFailAlloc_136_, 3, v_stopPos_105_);
v___x_135_ = v_reuseFailAlloc_136_;
goto v_reusejp_134_;
}
v_reusejp_134_:
{
return v___x_135_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_drop1___boxed(lean_object* v_s_142_, lean_object* v_cur_143_){
_start:
{
lean_object* v_res_144_; 
v_res_144_ = l_Lean_Markdown_InlineCursor_drop1(v_s_142_, v_cur_143_);
lean_dec_ref(v_s_142_);
return v_res_144_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(lean_object* v_s_145_, lean_object* v_cur_146_){
_start:
{
lean_object* v_startPos_147_; lean_object* v___x_148_; lean_object* v___x_149_; 
v_startPos_147_ = lean_ctor_get(v_cur_146_, 2);
lean_inc(v_startPos_147_);
lean_inc_ref(v_cur_146_);
v___x_148_ = l_Lean_Markdown_InlineCursor_toSubslice___redArg(v_cur_146_);
v___x_149_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_145_, v___x_148_, v_startPos_147_);
lean_dec_ref(v___x_148_);
if (!lean_is_scalar(v___x_149_))
{
lean_object* v_val_151_; lean_object* v___x_153_; uint8_t v_isShared_154_; uint8_t v_isSharedCheck_166_; 
v_val_151_ = lean_ctor_get(v___x_149_, 0);
v_isSharedCheck_166_ = !lean_is_exclusive(v___x_149_);
if (v_isSharedCheck_166_ == 0)
{
v___x_153_ = v___x_149_;
v_isShared_154_ = v_isSharedCheck_166_;
goto v_resetjp_152_;
}
else
{
lean_inc(v_val_151_);
lean_dec(v___x_149_);
v___x_153_ = lean_box(0);
v_isShared_154_ = v_isSharedCheck_166_;
goto v_resetjp_152_;
}
v_resetjp_152_:
{
lean_object* v_after_156_; lean_object* v___x_162_; lean_object* v_startPos_163_; uint8_t v___x_164_; 
v___x_162_ = l_Lean_Markdown_InlineCursor_drop1(v_s_145_, v_cur_146_);
v_startPos_163_ = lean_ctor_get(v___x_162_, 2);
v___x_164_ = lean_nat_dec_lt(v_startPos_163_, v_val_151_);
if (v___x_164_ == 0)
{
v_after_156_ = v___x_162_;
goto v___jp_155_;
}
else
{
lean_object* v___x_165_; 
v___x_165_ = l_Lean_Markdown_InlineCursor_drop1(v_s_145_, v___x_162_);
v_after_156_ = v___x_165_;
goto v___jp_155_;
}
v___jp_155_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_160_; 
v___x_157_ = l_Lean_Markdown_subsliceClamped___redArg(v_startPos_147_, v_val_151_);
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v___x_157_);
lean_ctor_set(v___x_158_, 1, v_after_156_);
if (v_isShared_154_ == 0)
{
lean_ctor_set(v___x_153_, 0, v___x_158_);
v___x_160_ = v___x_153_;
goto v_reusejp_159_;
}
else
{
lean_object* v_reuseFailAlloc_161_; 
v_reuseFailAlloc_161_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_161_, 0, v___x_158_);
v___x_160_ = v_reuseFailAlloc_161_;
goto v_reusejp_159_;
}
v_reusejp_159_:
{
return v___x_160_;
}
}
}
}
else
{
lean_object* v___x_150_; 
lean_dec(v_startPos_147_);
lean_dec_ref(v_cur_146_);
v___x_150_ = lean_box(0);
return v___x_150_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseLineEnding_x3f___boxed(lean_object* v_s_167_, lean_object* v_cur_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_Lean_Markdown_InlineCursor_parseLineEnding_x3f(v_s_167_, v_cur_168_);
lean_dec_ref(v_s_167_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(lean_object* v_s_170_, lean_object* v_p_171_, lean_object* v_q_172_, lean_object* v_lineEnd_173_){
_start:
{
uint8_t v___x_174_; 
v___x_174_ = lean_nat_dec_lt(v_q_172_, v_lineEnd_173_);
if (v___x_174_ == 0)
{
lean_dec_ref(v_p_171_);
return v_q_172_;
}
else
{
lean_object* v_str_175_; lean_object* v_startInclusive_176_; lean_object* v___x_177_; uint32_t v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; uint8_t v___x_181_; 
v_str_175_ = lean_ctor_get(v_s_170_, 0);
v_startInclusive_176_ = lean_ctor_get(v_s_170_, 1);
v___x_177_ = lean_nat_add(v_startInclusive_176_, v_q_172_);
v___x_178_ = lean_string_utf8_get_fast(v_str_175_, v___x_177_);
v___x_179_ = lean_box_uint32(v___x_178_);
lean_inc_ref(v_p_171_);
v___x_180_ = lean_apply_1(v_p_171_, v___x_179_);
v___x_181_ = lean_unbox(v___x_180_);
if (v___x_181_ == 0)
{
lean_dec(v___x_177_);
lean_dec_ref(v_p_171_);
return v_q_172_;
}
else
{
lean_object* v___x_182_; lean_object* v___x_183_; 
lean_dec(v_q_172_);
v___x_182_ = lean_string_utf8_next_fast(v_str_175_, v___x_177_);
lean_dec(v___x_177_);
v___x_183_ = lean_nat_sub(v___x_182_, v_startInclusive_176_);
v_q_172_ = v___x_183_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go___boxed(lean_object* v_s_185_, lean_object* v_p_186_, lean_object* v_q_187_, lean_object* v_lineEnd_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(v_s_185_, v_p_186_, v_q_187_, v_lineEnd_188_);
lean_dec(v_lineEnd_188_);
lean_dec_ref(v_s_185_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile(lean_object* v_s_190_, lean_object* v_cur_191_, lean_object* v_p_192_){
_start:
{
lean_object* v_source_193_; lean_object* v_line_194_; lean_object* v_startPos_195_; lean_object* v_stopPos_196_; lean_object* v___y_198_; lean_object* v___x_239_; uint8_t v___x_240_; 
v_source_193_ = lean_ctor_get(v_cur_191_, 0);
v_line_194_ = lean_ctor_get(v_cur_191_, 1);
v_startPos_195_ = lean_ctor_get(v_cur_191_, 2);
v_stopPos_196_ = lean_ctor_get(v_cur_191_, 3);
v___x_239_ = lean_array_get_size(v_source_193_);
v___x_240_ = lean_nat_dec_lt(v_line_194_, v___x_239_);
if (v___x_240_ == 0)
{
lean_inc(v_stopPos_196_);
v___y_198_ = v_stopPos_196_;
goto v___jp_197_;
}
else
{
lean_object* v___x_241_; lean_object* v_endExclusive_242_; uint8_t v___x_243_; 
v___x_241_ = lean_array_fget_borrowed(v_source_193_, v_line_194_);
v_endExclusive_242_ = lean_ctor_get(v___x_241_, 1);
v___x_243_ = lean_nat_dec_lt(v_endExclusive_242_, v_stopPos_196_);
if (v___x_243_ == 0)
{
lean_inc(v_stopPos_196_);
v___y_198_ = v_stopPos_196_;
goto v___jp_197_;
}
else
{
lean_inc(v_endExclusive_242_);
v___y_198_ = v_endExclusive_242_;
goto v___jp_197_;
}
}
v___jp_197_:
{
lean_object* v_pos_199_; uint8_t v___x_200_; 
lean_inc(v_startPos_195_);
lean_inc_ref(v_p_192_);
v_pos_199_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_skipWhile_go(v_s_190_, v_p_192_, v_startPos_195_, v___y_198_);
v___x_200_ = lean_nat_dec_lt(v_pos_199_, v___y_198_);
if (v___x_200_ == 0)
{
uint8_t v_decide_201_; 
v_decide_201_ = lean_nat_dec_eq(v___y_198_, v_stopPos_196_);
if (v_decide_201_ == 0)
{
lean_object* v___x_202_; 
lean_dec(v_pos_199_);
v___x_202_ = l_String_Slice_Pos_prev_x3f(v_s_190_, v___y_198_);
lean_dec(v___y_198_);
if (!lean_is_scalar(v___x_202_))
{
lean_object* v___x_204_; uint8_t v_isShared_205_; uint8_t v_isSharedCheck_212_; 
lean_inc(v_stopPos_196_);
lean_inc(v_line_194_);
lean_inc_ref(v_source_193_);
v_isSharedCheck_212_ = !lean_is_exclusive(v_cur_191_);
if (v_isSharedCheck_212_ == 0)
{
lean_object* v_unused_213_; lean_object* v_unused_214_; lean_object* v_unused_215_; lean_object* v_unused_216_; 
v_unused_213_ = lean_ctor_get(v_cur_191_, 3);
lean_dec(v_unused_213_);
v_unused_214_ = lean_ctor_get(v_cur_191_, 2);
lean_dec(v_unused_214_);
v_unused_215_ = lean_ctor_get(v_cur_191_, 1);
lean_dec(v_unused_215_);
v_unused_216_ = lean_ctor_get(v_cur_191_, 0);
lean_dec(v_unused_216_);
v___x_204_ = v_cur_191_;
v_isShared_205_ = v_isSharedCheck_212_;
goto v_resetjp_203_;
}
else
{
lean_dec(v_cur_191_);
v___x_204_ = lean_box(0);
v_isShared_205_ = v_isSharedCheck_212_;
goto v_resetjp_203_;
}
v_resetjp_203_:
{
lean_object* v_val_206_; lean_object* v___x_208_; 
v_val_206_ = lean_ctor_get(v___x_202_, 0);
lean_inc(v_val_206_);
lean_dec_ref_known(v___x_202_, 1);
if (v_isShared_205_ == 0)
{
lean_ctor_set(v___x_204_, 2, v_val_206_);
v___x_208_ = v___x_204_;
goto v_reusejp_207_;
}
else
{
lean_object* v_reuseFailAlloc_211_; 
v_reuseFailAlloc_211_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_211_, 0, v_source_193_);
lean_ctor_set(v_reuseFailAlloc_211_, 1, v_line_194_);
lean_ctor_set(v_reuseFailAlloc_211_, 2, v_val_206_);
lean_ctor_set(v_reuseFailAlloc_211_, 3, v_stopPos_196_);
v___x_208_ = v_reuseFailAlloc_211_;
goto v_reusejp_207_;
}
v_reusejp_207_:
{
lean_object* v___x_209_; 
v___x_209_ = l_Lean_Markdown_InlineCursor_drop1(v_s_190_, v___x_208_);
v_cur_191_ = v___x_209_;
goto _start;
}
}
}
else
{
lean_dec_ref(v_p_192_);
return v_cur_191_;
}
}
else
{
lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_223_; 
lean_inc(v_stopPos_196_);
lean_inc(v_line_194_);
lean_inc_ref(v_source_193_);
lean_dec(v___y_198_);
lean_dec_ref(v_p_192_);
v_isSharedCheck_223_ = !lean_is_exclusive(v_cur_191_);
if (v_isSharedCheck_223_ == 0)
{
lean_object* v_unused_224_; lean_object* v_unused_225_; lean_object* v_unused_226_; lean_object* v_unused_227_; 
v_unused_224_ = lean_ctor_get(v_cur_191_, 3);
lean_dec(v_unused_224_);
v_unused_225_ = lean_ctor_get(v_cur_191_, 2);
lean_dec(v_unused_225_);
v_unused_226_ = lean_ctor_get(v_cur_191_, 1);
lean_dec(v_unused_226_);
v_unused_227_ = lean_ctor_get(v_cur_191_, 0);
lean_dec(v_unused_227_);
v___x_218_ = v_cur_191_;
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
else
{
lean_dec(v_cur_191_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_223_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_221_; 
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 2, v_pos_199_);
v___x_221_ = v___x_218_;
goto v_reusejp_220_;
}
else
{
lean_object* v_reuseFailAlloc_222_; 
v_reuseFailAlloc_222_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_222_, 0, v_source_193_);
lean_ctor_set(v_reuseFailAlloc_222_, 1, v_line_194_);
lean_ctor_set(v_reuseFailAlloc_222_, 2, v_pos_199_);
lean_ctor_set(v_reuseFailAlloc_222_, 3, v_stopPos_196_);
v___x_221_ = v_reuseFailAlloc_222_;
goto v_reusejp_220_;
}
v_reusejp_220_:
{
return v___x_221_;
}
}
}
}
else
{
lean_object* v___x_229_; uint8_t v_isShared_230_; uint8_t v_isSharedCheck_234_; 
lean_inc(v_stopPos_196_);
lean_inc(v_line_194_);
lean_inc_ref(v_source_193_);
lean_dec(v___y_198_);
lean_dec_ref(v_p_192_);
v_isSharedCheck_234_ = !lean_is_exclusive(v_cur_191_);
if (v_isSharedCheck_234_ == 0)
{
lean_object* v_unused_235_; lean_object* v_unused_236_; lean_object* v_unused_237_; lean_object* v_unused_238_; 
v_unused_235_ = lean_ctor_get(v_cur_191_, 3);
lean_dec(v_unused_235_);
v_unused_236_ = lean_ctor_get(v_cur_191_, 2);
lean_dec(v_unused_236_);
v_unused_237_ = lean_ctor_get(v_cur_191_, 1);
lean_dec(v_unused_237_);
v_unused_238_ = lean_ctor_get(v_cur_191_, 0);
lean_dec(v_unused_238_);
v___x_229_ = v_cur_191_;
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
else
{
lean_dec(v_cur_191_);
v___x_229_ = lean_box(0);
v_isShared_230_ = v_isSharedCheck_234_;
goto v_resetjp_228_;
}
v_resetjp_228_:
{
lean_object* v___x_232_; 
if (v_isShared_230_ == 0)
{
lean_ctor_set(v___x_229_, 2, v_pos_199_);
v___x_232_ = v___x_229_;
goto v_reusejp_231_;
}
else
{
lean_object* v_reuseFailAlloc_233_; 
v_reuseFailAlloc_233_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v_reuseFailAlloc_233_, 0, v_source_193_);
lean_ctor_set(v_reuseFailAlloc_233_, 1, v_line_194_);
lean_ctor_set(v_reuseFailAlloc_233_, 2, v_pos_199_);
lean_ctor_set(v_reuseFailAlloc_233_, 3, v_stopPos_196_);
v___x_232_ = v_reuseFailAlloc_233_;
goto v_reusejp_231_;
}
v_reusejp_231_:
{
return v___x_232_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_skipWhile___boxed(lean_object* v_s_244_, lean_object* v_cur_245_, lean_object* v_p_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l_Lean_Markdown_InlineCursor_skipWhile(v_s_244_, v_cur_245_, v_p_246_);
lean_dec_ref(v_s_244_);
return v_res_247_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(lean_object* v_x_248_, lean_object* v_x_249_){
_start:
{
if (!lean_is_scalar(v_x_248_))
{
if (!lean_is_scalar(v_x_249_))
{
lean_object* v_val_253_; lean_object* v_val_254_; uint32_t v___x_255_; uint32_t v___x_256_; uint8_t v___x_257_; 
v_val_253_ = lean_ctor_get(v_x_248_, 0);
v_val_254_ = lean_ctor_get(v_x_249_, 0);
v___x_255_ = lean_unbox_uint32(v_val_253_);
v___x_256_ = lean_unbox_uint32(v_val_254_);
v___x_257_ = lean_uint32_dec_eq(v___x_255_, v___x_256_);
return v___x_257_;
}
else
{
uint8_t v___x_252_; 
v___x_252_ = 0;
return v___x_252_;
}
}
else
{
if (!lean_is_scalar(v_x_249_))
{
uint8_t v___x_251_; 
v___x_251_ = 0;
return v___x_251_;
}
else
{
uint8_t v___x_250_; 
v___x_250_ = 1;
return v___x_250_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0___boxed(lean_object* v_x_258_, lean_object* v_x_259_){
_start:
{
uint8_t v_res_260_; lean_object* v_r_261_; 
v_res_260_ = l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(v_x_258_, v_x_259_);
lean_dec(v_x_259_);
lean_dec(v_x_258_);
v_r_261_ = lean_box(v_res_260_);
return v_r_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseChar_x3f(lean_object* v_s_262_, uint32_t v_c_263_, lean_object* v_cur_264_){
_start:
{
lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; uint8_t v___x_268_; 
v___x_265_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_262_, v_cur_264_);
v___x_266_ = lean_box_uint32(v_c_263_);
v___x_267_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_267_, 0, v___x_266_);
v___x_268_ = l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(v___x_265_, v___x_267_);
lean_dec_ref_known(v___x_267_, 1);
lean_dec(v___x_265_);
if (v___x_268_ == 0)
{
lean_object* v___x_269_; 
lean_dec_ref(v_cur_264_);
v___x_269_ = lean_box(0);
return v___x_269_;
}
else
{
lean_object* v___x_270_; 
v___x_270_ = l_Lean_Markdown_InlineCursor_charSubslice_x3f(v_s_262_, v_cur_264_);
if (!lean_is_scalar(v___x_270_))
{
lean_object* v_val_272_; lean_object* v___x_274_; uint8_t v_isShared_275_; uint8_t v_isSharedCheck_281_; 
v_val_272_ = lean_ctor_get(v___x_270_, 0);
v_isSharedCheck_281_ = !lean_is_exclusive(v___x_270_);
if (v_isSharedCheck_281_ == 0)
{
v___x_274_ = v___x_270_;
v_isShared_275_ = v_isSharedCheck_281_;
goto v_resetjp_273_;
}
else
{
lean_inc(v_val_272_);
lean_dec(v___x_270_);
v___x_274_ = lean_box(0);
v_isShared_275_ = v_isSharedCheck_281_;
goto v_resetjp_273_;
}
v_resetjp_273_:
{
lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_279_; 
v___x_276_ = l_Lean_Markdown_InlineCursor_drop1(v_s_262_, v_cur_264_);
v___x_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_277_, 0, v_val_272_);
lean_ctor_set(v___x_277_, 1, v___x_276_);
if (v_isShared_275_ == 0)
{
lean_ctor_set(v___x_274_, 0, v___x_277_);
v___x_279_ = v___x_274_;
goto v_reusejp_278_;
}
else
{
lean_object* v_reuseFailAlloc_280_; 
v_reuseFailAlloc_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_280_, 0, v___x_277_);
v___x_279_ = v_reuseFailAlloc_280_;
goto v_reusejp_278_;
}
v_reusejp_278_:
{
return v___x_279_;
}
}
}
else
{
lean_object* v___x_271_; 
lean_dec_ref(v_cur_264_);
v___x_271_ = lean_box(0);
return v___x_271_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_parseChar_x3f___boxed(lean_object* v_s_282_, lean_object* v_c_283_, lean_object* v_cur_284_){
_start:
{
uint32_t v_c_boxed_285_; lean_object* v_res_286_; 
v_c_boxed_285_ = lean_unbox_uint32(v_c_283_);
lean_dec(v_c_283_);
v_res_286_ = l_Lean_Markdown_InlineCursor_parseChar_x3f(v_s_282_, v_c_boxed_285_, v_cur_284_);
lean_dec_ref(v_s_282_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(lean_object* v_s_287_, uint32_t v_c_288_, lean_object* v_cur_289_, lean_object* v_n_290_){
_start:
{
lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; uint8_t v___x_294_; 
v___x_291_ = l_Lean_Markdown_InlineCursor_front_x3f(v_s_287_, v_cur_289_);
v___x_292_ = lean_box_uint32(v_c_288_);
v___x_293_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_293_, 0, v___x_292_);
v___x_294_ = l_instBEqOption_beq___at___00Lean_Markdown_InlineCursor_parseChar_x3f_spec__0(v___x_291_, v___x_293_);
lean_dec_ref_known(v___x_293_, 1);
lean_dec(v___x_291_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; 
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v_cur_289_);
lean_ctor_set(v___x_295_, 1, v_n_290_);
return v___x_295_;
}
else
{
lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; 
v___x_296_ = l_Lean_Markdown_InlineCursor_drop1(v_s_287_, v_cur_289_);
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v_n_290_, v___x_297_);
lean_dec(v_n_290_);
v_cur_289_ = v___x_296_;
v_n_290_ = v___x_298_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go___boxed(lean_object* v_s_300_, lean_object* v_c_301_, lean_object* v_cur_302_, lean_object* v_n_303_){
_start:
{
uint32_t v_c_boxed_304_; lean_object* v_res_305_; 
v_c_boxed_304_ = lean_unbox_uint32(v_c_301_);
lean_dec(v_c_301_);
v_res_305_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(v_s_300_, v_c_boxed_304_, v_cur_302_, v_n_303_);
lean_dec_ref(v_s_300_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_takeSequence(lean_object* v_s_306_, uint32_t v_c_307_, lean_object* v_cur_308_){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_309_ = lean_unsigned_to_nat(0u);
v___x_310_ = l___private_Lean_Data_Markdown_InlineCursor_0__Lean_Markdown_InlineCursor_takeSequence_go(v_s_306_, v_c_307_, v_cur_308_, v___x_309_);
return v___x_310_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineCursor_takeSequence___boxed(lean_object* v_s_311_, lean_object* v_c_312_, lean_object* v_cur_313_){
_start:
{
uint32_t v_c_boxed_314_; lean_object* v_res_315_; 
v_c_boxed_314_ = lean_unbox_uint32(v_c_312_);
lean_dec(v_c_312_);
v_res_315_ = l_Lean_Markdown_InlineCursor_takeSequence(v_s_311_, v_c_boxed_314_, v_cur_313_);
lean_dec_ref(v_s_311_);
return v_res_315_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg___lam__0(lean_object* v_toPure_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_refs_318_; lean_object* v___x_319_; 
v_refs_318_ = lean_ctor_get(v_a_317_, 0);
lean_inc_ref(v_refs_318_);
lean_dec_ref(v_a_317_);
v___x_319_ = lean_apply_2(v_toPure_316_, lean_box(0), v_refs_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg(lean_object* v_inst_320_, lean_object* v_a_321_){
_start:
{
lean_object* v_toApplicative_322_; lean_object* v_toBind_323_; lean_object* v_toPure_324_; lean_object* v___f_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v_toApplicative_322_ = lean_ctor_get(v_inst_320_, 0);
lean_inc_ref(v_toApplicative_322_);
v_toBind_323_ = lean_ctor_get(v_inst_320_, 1);
lean_inc(v_toBind_323_);
lean_dec_ref(v_inst_320_);
v_toPure_324_ = lean_ctor_get(v_toApplicative_322_, 1);
lean_inc_n(v_toPure_324_, 2);
lean_dec_ref(v_toApplicative_322_);
v___f_325_ = lean_alloc_closure((void*)(l_Lean_Markdown_refTable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_325_, 0, v_toPure_324_);
lean_inc_ref(v_a_321_);
v___x_326_ = lean_apply_2(v_toPure_324_, lean_box(0), v_a_321_);
v___x_327_ = lean_apply_4(v_toBind_323_, lean_box(0), lean_box(0), v___x_326_, v___f_325_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___redArg___boxed(lean_object* v_inst_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
v_res_330_ = l_Lean_Markdown_refTable___redArg(v_inst_328_, v_a_329_);
lean_dec_ref(v_a_329_);
return v_res_330_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable(lean_object* v_s_331_, lean_object* v_m_332_, lean_object* v_inst_333_, lean_object* v_a_334_){
_start:
{
lean_object* v_toApplicative_335_; lean_object* v_toBind_336_; lean_object* v_toPure_337_; lean_object* v___f_338_; lean_object* v___x_339_; lean_object* v___x_340_; 
v_toApplicative_335_ = lean_ctor_get(v_inst_333_, 0);
lean_inc_ref(v_toApplicative_335_);
v_toBind_336_ = lean_ctor_get(v_inst_333_, 1);
lean_inc(v_toBind_336_);
lean_dec_ref(v_inst_333_);
v_toPure_337_ = lean_ctor_get(v_toApplicative_335_, 1);
lean_inc_n(v_toPure_337_, 2);
lean_dec_ref(v_toApplicative_335_);
v___f_338_ = lean_alloc_closure((void*)(l_Lean_Markdown_refTable___redArg___lam__0), 2, 1);
lean_closure_set(v___f_338_, 0, v_toPure_337_);
lean_inc_ref(v_a_334_);
v___x_339_ = lean_apply_2(v_toPure_337_, lean_box(0), v_a_334_);
v___x_340_ = lean_apply_4(v_toBind_336_, lean_box(0), lean_box(0), v___x_339_, v___f_338_);
return v___x_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_refTable___boxed(lean_object* v_s_341_, lean_object* v_m_342_, lean_object* v_inst_343_, lean_object* v_a_344_){
_start:
{
lean_object* v_res_345_; 
v_res_345_ = l_Lean_Markdown_refTable(v_s_341_, v_m_342_, v_inst_343_, v_a_344_);
lean_dec_ref(v_a_344_);
lean_dec_ref(v_s_341_);
return v_res_345_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg___lam__0(lean_object* v_toPure_346_, lean_object* v_a_347_){
_start:
{
lean_object* v_src_348_; lean_object* v___x_349_; 
v_src_348_ = lean_ctor_get(v_a_347_, 1);
lean_inc_ref(v_src_348_);
lean_dec_ref(v_a_347_);
v___x_349_ = lean_apply_2(v_toPure_346_, lean_box(0), v_src_348_);
return v___x_349_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg(lean_object* v_inst_350_, lean_object* v_a_351_){
_start:
{
lean_object* v_toApplicative_352_; lean_object* v_toBind_353_; lean_object* v_toPure_354_; lean_object* v___f_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v_toApplicative_352_ = lean_ctor_get(v_inst_350_, 0);
lean_inc_ref(v_toApplicative_352_);
v_toBind_353_ = lean_ctor_get(v_inst_350_, 1);
lean_inc(v_toBind_353_);
lean_dec_ref(v_inst_350_);
v_toPure_354_ = lean_ctor_get(v_toApplicative_352_, 1);
lean_inc_n(v_toPure_354_, 2);
lean_dec_ref(v_toApplicative_352_);
v___f_355_ = lean_alloc_closure((void*)(l_Lean_Markdown_inlineSource___redArg___lam__0), 2, 1);
lean_closure_set(v___f_355_, 0, v_toPure_354_);
lean_inc_ref(v_a_351_);
v___x_356_ = lean_apply_2(v_toPure_354_, lean_box(0), v_a_351_);
v___x_357_ = lean_apply_4(v_toBind_353_, lean_box(0), lean_box(0), v___x_356_, v___f_355_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___redArg___boxed(lean_object* v_inst_358_, lean_object* v_a_359_){
_start:
{
lean_object* v_res_360_; 
v_res_360_ = l_Lean_Markdown_inlineSource___redArg(v_inst_358_, v_a_359_);
lean_dec_ref(v_a_359_);
return v_res_360_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource(lean_object* v_s_361_, lean_object* v_m_362_, lean_object* v_inst_363_, lean_object* v_a_364_){
_start:
{
lean_object* v_toApplicative_365_; lean_object* v_toBind_366_; lean_object* v_toPure_367_; lean_object* v___f_368_; lean_object* v___x_369_; lean_object* v___x_370_; 
v_toApplicative_365_ = lean_ctor_get(v_inst_363_, 0);
lean_inc_ref(v_toApplicative_365_);
v_toBind_366_ = lean_ctor_get(v_inst_363_, 1);
lean_inc(v_toBind_366_);
lean_dec_ref(v_inst_363_);
v_toPure_367_ = lean_ctor_get(v_toApplicative_365_, 1);
lean_inc_n(v_toPure_367_, 2);
lean_dec_ref(v_toApplicative_365_);
v___f_368_ = lean_alloc_closure((void*)(l_Lean_Markdown_inlineSource___redArg___lam__0), 2, 1);
lean_closure_set(v___f_368_, 0, v_toPure_367_);
lean_inc_ref(v_a_364_);
v___x_369_ = lean_apply_2(v_toPure_367_, lean_box(0), v_a_364_);
v___x_370_ = lean_apply_4(v_toBind_366_, lean_box(0), lean_box(0), v___x_369_, v___f_368_);
return v___x_370_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_inlineSource___boxed(lean_object* v_s_371_, lean_object* v_m_372_, lean_object* v_inst_373_, lean_object* v_a_374_){
_start:
{
lean_object* v_res_375_; 
v_res_375_ = l_Lean_Markdown_inlineSource(v_s_371_, v_m_372_, v_inst_373_, v_a_374_);
lean_dec_ref(v_a_374_);
lean_dec_ref(v_s_371_);
return v_res_375_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___lam__0(lean_object* v_toPure_376_, lean_object* v_a_377_){
_start:
{
uint8_t v_extensions_378_; lean_object* v___x_379_; lean_object* v___x_380_; 
v_extensions_378_ = lean_ctor_get_uint8(v_a_377_, sizeof(void*)*2);
v___x_379_ = lean_box(v_extensions_378_);
v___x_380_ = lean_apply_2(v_toPure_376_, lean_box(0), v___x_379_);
return v___x_380_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___lam__0___boxed(lean_object* v_toPure_381_, lean_object* v_a_382_){
_start:
{
lean_object* v_res_383_; 
v_res_383_ = l_Lean_Markdown_extensions___redArg___lam__0(v_toPure_381_, v_a_382_);
lean_dec_ref(v_a_382_);
return v_res_383_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg(lean_object* v_inst_384_, lean_object* v_a_385_){
_start:
{
lean_object* v_toApplicative_386_; lean_object* v_toBind_387_; lean_object* v_toPure_388_; lean_object* v___f_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
v_toApplicative_386_ = lean_ctor_get(v_inst_384_, 0);
lean_inc_ref(v_toApplicative_386_);
v_toBind_387_ = lean_ctor_get(v_inst_384_, 1);
lean_inc(v_toBind_387_);
lean_dec_ref(v_inst_384_);
v_toPure_388_ = lean_ctor_get(v_toApplicative_386_, 1);
lean_inc_n(v_toPure_388_, 2);
lean_dec_ref(v_toApplicative_386_);
v___f_389_ = lean_alloc_closure((void*)(l_Lean_Markdown_extensions___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_389_, 0, v_toPure_388_);
lean_inc_ref(v_a_385_);
v___x_390_ = lean_apply_2(v_toPure_388_, lean_box(0), v_a_385_);
v___x_391_ = lean_apply_4(v_toBind_387_, lean_box(0), lean_box(0), v___x_390_, v___f_389_);
return v___x_391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___redArg___boxed(lean_object* v_inst_392_, lean_object* v_a_393_){
_start:
{
lean_object* v_res_394_; 
v_res_394_ = l_Lean_Markdown_extensions___redArg(v_inst_392_, v_a_393_);
lean_dec_ref(v_a_393_);
return v_res_394_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions(lean_object* v_s_395_, lean_object* v_m_396_, lean_object* v_inst_397_, lean_object* v_a_398_){
_start:
{
lean_object* v_toApplicative_399_; lean_object* v_toBind_400_; lean_object* v_toPure_401_; lean_object* v___f_402_; lean_object* v___x_403_; lean_object* v___x_404_; 
v_toApplicative_399_ = lean_ctor_get(v_inst_397_, 0);
lean_inc_ref(v_toApplicative_399_);
v_toBind_400_ = lean_ctor_get(v_inst_397_, 1);
lean_inc(v_toBind_400_);
lean_dec_ref(v_inst_397_);
v_toPure_401_ = lean_ctor_get(v_toApplicative_399_, 1);
lean_inc_n(v_toPure_401_, 2);
lean_dec_ref(v_toApplicative_399_);
v___f_402_ = lean_alloc_closure((void*)(l_Lean_Markdown_extensions___redArg___lam__0___boxed), 2, 1);
lean_closure_set(v___f_402_, 0, v_toPure_401_);
lean_inc_ref(v_a_398_);
v___x_403_ = lean_apply_2(v_toPure_401_, lean_box(0), v_a_398_);
v___x_404_ = lean_apply_4(v_toBind_400_, lean_box(0), lean_box(0), v___x_403_, v___f_402_);
return v___x_404_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_extensions___boxed(lean_object* v_s_405_, lean_object* v_m_406_, lean_object* v_inst_407_, lean_object* v_a_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lean_Markdown_extensions(v_s_405_, v_m_406_, v_inst_407_, v_a_408_);
lean_dec_ref(v_a_408_);
lean_dec_ref(v_s_405_);
return v_res_409_;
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
