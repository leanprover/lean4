// Lean compiler output
// Module: Lean.Data.Markdown.InlineSource
// Imports: public import Init.Data.Array.Basic public import Init.While import Init.Omega import Init.Data.Array.MapIdx import Init.Data.Range.Polymorphic.Iterators import Init.Data.Range.Polymorphic.Nat import Init.Data.String.OrderInstances public import Lean.Data.Markdown.Lines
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
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* l_Lean_Markdown_parseLineEnding_x3f(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_trimTrailing(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(lean_object*, lean_object*, lean_object*, uint32_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_linesBetween(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_linesBetween___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineSource_ofLines___lam__0(uint32_t);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Markdown_InlineSource_ofLines___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Markdown_InlineSource_ofLines___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Markdown_InlineSource_ofLines___closed__0 = (const lean_object*)&l_Lean_Markdown_InlineSource_ofLines___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos___redArg(lean_object* v_src_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v_startInclusive_4_; 
v___x_2_ = lean_unsigned_to_nat(0u);
v___x_3_ = lean_array_fget_borrowed(v_src_1_, v___x_2_);
v_startInclusive_4_ = lean_ctor_get(v___x_3_, 0);
lean_inc(v_startInclusive_4_);
return v_startInclusive_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos___redArg___boxed(lean_object* v_src_5_){
_start:
{
lean_object* v_res_6_; 
v_res_6_ = l_Lean_Markdown_InlineSource_startPos___redArg(v_src_5_);
lean_dec_ref(v_src_5_);
return v_res_6_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos(lean_object* v_s_7_, lean_object* v_src_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Lean_Markdown_InlineSource_startPos___redArg(v_src_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_startPos___boxed(lean_object* v_s_10_, lean_object* v_src_11_){
_start:
{
lean_object* v_res_12_; 
v_res_12_ = l_Lean_Markdown_InlineSource_startPos(v_s_10_, v_src_11_);
lean_dec_ref(v_src_11_);
lean_dec_ref(v_s_10_);
return v_res_12_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos___redArg(lean_object* v_src_13_){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v_endExclusive_18_; 
v___x_14_ = lean_array_get_size(v_src_13_);
v___x_15_ = lean_unsigned_to_nat(1u);
v___x_16_ = lean_nat_sub(v___x_14_, v___x_15_);
v___x_17_ = lean_array_fget_borrowed(v_src_13_, v___x_16_);
lean_dec(v___x_16_);
v_endExclusive_18_ = lean_ctor_get(v___x_17_, 1);
lean_inc(v_endExclusive_18_);
return v_endExclusive_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos___redArg___boxed(lean_object* v_src_19_){
_start:
{
lean_object* v_res_20_; 
v_res_20_ = l_Lean_Markdown_InlineSource_stopPos___redArg(v_src_19_);
lean_dec_ref(v_src_19_);
return v_res_20_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos(lean_object* v_s_21_, lean_object* v_src_22_){
_start:
{
lean_object* v___x_23_; 
v___x_23_ = l_Lean_Markdown_InlineSource_stopPos___redArg(v_src_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_stopPos___boxed(lean_object* v_s_24_, lean_object* v_src_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Lean_Markdown_InlineSource_stopPos(v_s_24_, v_src_25_);
lean_dec_ref(v_src_25_);
lean_dec_ref(v_s_24_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(lean_object* v_src_27_, lean_object* v_p_28_, lean_object* v_lo_29_, lean_object* v_hi_30_){
_start:
{
uint8_t v___x_31_; 
v___x_31_ = lean_nat_dec_lt(v_lo_29_, v_hi_30_);
if (v___x_31_ == 0)
{
lean_dec(v_hi_30_);
return v_lo_29_;
}
else
{
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v_endExclusive_36_; lean_object* v___x_37_; uint8_t v___x_38_; 
v___x_32_ = lean_nat_add(v_lo_29_, v_hi_30_);
v___x_33_ = lean_unsigned_to_nat(1u);
v___x_34_ = lean_nat_shiftr(v___x_32_, v___x_33_);
lean_dec(v___x_32_);
v___x_35_ = lean_array_fget_borrowed(v_src_27_, v___x_34_);
v_endExclusive_36_ = lean_ctor_get(v___x_35_, 1);
v___x_37_ = lean_nat_add(v_p_28_, v___x_33_);
v___x_38_ = lean_nat_dec_le(v___x_37_, v_endExclusive_36_);
lean_dec(v___x_37_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; 
lean_dec(v_lo_29_);
v___x_39_ = lean_nat_add(v___x_34_, v___x_33_);
lean_dec(v___x_34_);
v_lo_29_ = v___x_39_;
goto _start;
}
else
{
lean_dec(v_hi_30_);
v_hi_30_ = v___x_34_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg___boxed(lean_object* v_src_42_, lean_object* v_p_43_, lean_object* v_lo_44_, lean_object* v_hi_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(v_src_42_, v_p_43_, v_lo_44_, v_hi_45_);
lean_dec(v_p_43_);
lean_dec_ref(v_src_42_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go(lean_object* v_s_47_, lean_object* v_src_48_, lean_object* v_p_49_, lean_object* v_lo_50_, lean_object* v_hi_51_, lean_object* v_h_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(v_src_48_, v_p_49_, v_lo_50_, v_hi_51_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___boxed(lean_object* v_s_54_, lean_object* v_src_55_, lean_object* v_p_56_, lean_object* v_lo_57_, lean_object* v_hi_58_, lean_object* v_h_59_){
_start:
{
lean_object* v_res_60_; 
v_res_60_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go(v_s_54_, v_src_55_, v_p_56_, v_lo_57_, v_hi_58_, v_h_59_);
lean_dec(v_p_56_);
lean_dec_ref(v_src_55_);
lean_dec_ref(v_s_54_);
return v_res_60_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg(lean_object* v_src_61_, lean_object* v_p_62_){
_start:
{
lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_63_ = lean_unsigned_to_nat(0u);
v___x_64_ = lean_array_get_size(v_src_61_);
v___x_65_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(v_src_61_, v_p_62_, v___x_63_, v___x_64_);
return v___x_65_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg___boxed(lean_object* v_src_66_, lean_object* v_p_67_){
_start:
{
lean_object* v_res_68_; 
v_res_68_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_66_, v_p_67_);
lean_dec(v_p_67_);
lean_dec_ref(v_src_66_);
return v_res_68_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex(lean_object* v_s_69_, lean_object* v_src_70_, lean_object* v_p_71_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_70_, v_p_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___boxed(lean_object* v_s_73_, lean_object* v_src_74_, lean_object* v_p_75_){
_start:
{
lean_object* v_res_76_; 
v_res_76_ = l_Lean_Markdown_InlineSource_lineIndex(v_s_73_, v_src_74_, v_p_75_);
lean_dec(v_p_75_);
lean_dec_ref(v_src_74_);
lean_dec_ref(v_s_73_);
return v_res_76_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(lean_object* v_x_77_, lean_object* v_x_78_){
_start:
{
if (lean_obj_tag(v_x_77_) == 0)
{
if (lean_obj_tag(v_x_78_) == 0)
{
uint8_t v___x_79_; 
v___x_79_ = 1;
return v___x_79_;
}
else
{
uint8_t v___x_80_; 
v___x_80_ = 0;
return v___x_80_;
}
}
else
{
if (lean_obj_tag(v_x_78_) == 0)
{
uint8_t v___x_81_; 
v___x_81_ = 0;
return v___x_81_;
}
else
{
lean_object* v_val_82_; lean_object* v_val_83_; uint32_t v___x_84_; uint32_t v___x_85_; uint8_t v___x_86_; 
v_val_82_ = lean_ctor_get(v_x_77_, 0);
v_val_83_ = lean_ctor_get(v_x_78_, 0);
v___x_84_ = lean_unbox_uint32(v_val_82_);
v___x_85_ = lean_unbox_uint32(v_val_83_);
v___x_86_ = lean_uint32_dec_eq(v___x_84_, v___x_85_);
return v___x_86_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0___boxed(lean_object* v_x_87_, lean_object* v_x_88_){
_start:
{
uint8_t v_res_89_; lean_object* v_r_90_; 
v_res_89_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(v_x_87_, v_x_88_);
lean_dec(v_x_88_);
lean_dec(v_x_87_);
v_r_90_ = lean_box(v_res_89_);
return v_r_90_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(lean_object* v_s_91_, lean_object* v_line_92_, lean_object* v_p_93_, uint32_t v_c_94_){
_start:
{
lean_object* v___x_95_; 
v___x_95_ = l_String_Slice_Pos_prev_x3f(v_s_91_, v_p_93_);
if (lean_obj_tag(v___x_95_) == 0)
{
lean_inc(v_p_93_);
return v_p_93_;
}
else
{
lean_object* v_val_96_; lean_object* v___x_98_; uint8_t v_isShared_99_; uint8_t v_isSharedCheck_119_; 
v_val_96_ = lean_ctor_get(v___x_95_, 0);
v_isSharedCheck_119_ = !lean_is_exclusive(v___x_95_);
if (v_isSharedCheck_119_ == 0)
{
v___x_98_ = v___x_95_;
v_isShared_99_ = v_isSharedCheck_119_;
goto v_resetjp_97_;
}
else
{
lean_inc(v_val_96_);
lean_dec(v___x_95_);
v___x_98_ = lean_box(0);
v_isShared_99_ = v_isSharedCheck_119_;
goto v_resetjp_97_;
}
v_resetjp_97_:
{
lean_object* v___y_101_; lean_object* v_startInclusive_107_; uint8_t v___x_108_; 
v_startInclusive_107_ = lean_ctor_get(v_line_92_, 0);
v___x_108_ = lean_nat_dec_le(v_startInclusive_107_, v_val_96_);
if (v___x_108_ == 0)
{
lean_del_object(v___x_98_);
lean_dec(v_val_96_);
lean_inc(v_p_93_);
return v_p_93_;
}
else
{
lean_object* v_str_109_; lean_object* v_startInclusive_110_; lean_object* v_endExclusive_111_; lean_object* v___x_112_; uint8_t v_decide_113_; 
v_str_109_ = lean_ctor_get(v_s_91_, 0);
v_startInclusive_110_ = lean_ctor_get(v_s_91_, 1);
v_endExclusive_111_ = lean_ctor_get(v_s_91_, 2);
v___x_112_ = lean_nat_sub(v_endExclusive_111_, v_startInclusive_110_);
v_decide_113_ = lean_nat_dec_eq(v_val_96_, v___x_112_);
lean_dec(v___x_112_);
if (v_decide_113_ == 0)
{
lean_object* v___x_114_; uint32_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_114_ = lean_nat_add(v_startInclusive_110_, v_val_96_);
v___x_115_ = lean_string_utf8_get_fast(v_str_109_, v___x_114_);
lean_dec(v___x_114_);
v___x_116_ = lean_box_uint32(v___x_115_);
v___x_117_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_117_, 0, v___x_116_);
v___y_101_ = v___x_117_;
goto v___jp_100_;
}
else
{
lean_object* v___x_118_; 
v___x_118_ = lean_box(0);
v___y_101_ = v___x_118_;
goto v___jp_100_;
}
}
v___jp_100_:
{
lean_object* v___x_102_; lean_object* v___x_104_; 
v___x_102_ = lean_box_uint32(v_c_94_);
if (v_isShared_99_ == 0)
{
lean_ctor_set(v___x_98_, 0, v___x_102_);
v___x_104_ = v___x_98_;
goto v_reusejp_103_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v___x_102_);
v___x_104_ = v_reuseFailAlloc_106_;
goto v_reusejp_103_;
}
v_reusejp_103_:
{
uint8_t v___x_105_; 
v___x_105_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(v___y_101_, v___x_104_);
lean_dec_ref(v___x_104_);
lean_dec(v___y_101_);
if (v___x_105_ == 0)
{
lean_dec(v_val_96_);
lean_inc(v_p_93_);
return v_p_93_;
}
else
{
return v_val_96_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back___boxed(lean_object* v_s_120_, lean_object* v_line_121_, lean_object* v_p_122_, lean_object* v_c_123_){
_start:
{
uint32_t v_c_boxed_124_; lean_object* v_res_125_; 
v_c_boxed_124_ = lean_unbox_uint32(v_c_123_);
lean_dec(v_c_123_);
v_res_125_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(v_s_120_, v_line_121_, v_p_122_, v_c_boxed_124_);
lean_dec(v_p_122_);
lean_dec_ref(v_line_121_);
lean_dec_ref(v_s_120_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(lean_object* v_s_126_, lean_object* v_line_127_){
_start:
{
lean_object* v_endExclusive_128_; uint32_t v___x_129_; lean_object* v___x_130_; uint32_t v___x_131_; lean_object* v___x_132_; 
v_endExclusive_128_ = lean_ctor_get(v_line_127_, 1);
v___x_129_ = 10;
v___x_130_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(v_s_126_, v_line_127_, v_endExclusive_128_, v___x_129_);
v___x_131_ = 13;
v___x_132_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(v_s_126_, v_line_127_, v___x_130_, v___x_131_);
lean_dec(v___x_130_);
return v___x_132_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd___boxed(lean_object* v_s_133_, lean_object* v_line_134_){
_start:
{
lean_object* v_res_135_; 
v_res_135_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(v_s_133_, v_line_134_);
lean_dec_ref(v_line_134_);
lean_dec_ref(v_s_133_);
return v_res_135_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(lean_object* v_s_136_, lean_object* v_p1_137_, lean_object* v_p2_138_, lean_object* v_line_139_){
_start:
{
lean_object* v___y_141_; lean_object* v_startInclusive_146_; uint8_t v___x_147_; 
v_startInclusive_146_ = lean_ctor_get(v_line_139_, 0);
v___x_147_ = lean_nat_dec_le(v_startInclusive_146_, v_p1_137_);
if (v___x_147_ == 0)
{
lean_dec(v_p1_137_);
lean_inc(v_startInclusive_146_);
v___y_141_ = v_startInclusive_146_;
goto v___jp_140_;
}
else
{
v___y_141_ = v_p1_137_;
goto v___jp_140_;
}
v___jp_140_:
{
lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_142_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(v_s_136_, v_line_139_);
lean_dec_ref(v_line_139_);
v___x_143_ = lean_nat_dec_le(v___x_142_, v_p2_138_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; 
lean_dec(v___x_142_);
v___x_144_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_141_, v_p2_138_);
return v___x_144_;
}
else
{
lean_object* v___x_145_; 
lean_dec(v_p2_138_);
v___x_145_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_141_, v___x_142_);
return v___x_145_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip___boxed(lean_object* v_s_148_, lean_object* v_p1_149_, lean_object* v_p2_150_, lean_object* v_line_151_){
_start:
{
lean_object* v_res_152_; 
v_res_152_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(v_s_148_, v_p1_149_, v_p2_150_, v_line_151_);
lean_dec_ref(v_s_148_);
return v_res_152_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(lean_object* v_upperBound_153_, lean_object* v___x_154_, lean_object* v_p2_155_, lean_object* v_s_156_, lean_object* v_p1_157_, lean_object* v_a_158_, lean_object* v_b_159_){
_start:
{
uint8_t v___x_160_; 
v___x_160_ = lean_nat_dec_lt(v_a_158_, v_upperBound_153_);
if (v___x_160_ == 0)
{
lean_dec(v_a_158_);
lean_dec(v_p1_157_);
lean_dec(v_p2_155_);
return v_b_159_;
}
else
{
lean_object* v___x_161_; lean_object* v_startInclusive_162_; lean_object* v___x_163_; lean_object* v___x_164_; uint8_t v___x_165_; 
v___x_161_ = lean_array_fget_borrowed(v___x_154_, v_a_158_);
v_startInclusive_162_ = lean_ctor_get(v___x_161_, 0);
v___x_163_ = lean_unsigned_to_nat(1u);
v___x_164_ = lean_nat_add(v_p2_155_, v___x_163_);
v___x_165_ = lean_nat_dec_le(v___x_164_, v_startInclusive_162_);
lean_dec(v___x_164_);
if (v___x_165_ == 0)
{
lean_object* v___x_166_; lean_object* v___x_167_; lean_object* v___x_168_; 
lean_inc(v___x_161_);
lean_inc(v_p2_155_);
lean_inc(v_p1_157_);
v___x_166_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(v_s_156_, v_p1_157_, v_p2_155_, v___x_161_);
v___x_167_ = lean_array_push(v_b_159_, v___x_166_);
v___x_168_ = lean_nat_add(v_a_158_, v___x_163_);
lean_dec(v_a_158_);
v_a_158_ = v___x_168_;
v_b_159_ = v___x_167_;
goto _start;
}
else
{
lean_dec(v_a_158_);
lean_dec(v_p1_157_);
lean_dec(v_p2_155_);
return v_b_159_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg___boxed(lean_object* v_upperBound_170_, lean_object* v___x_171_, lean_object* v_p2_172_, lean_object* v_s_173_, lean_object* v_p1_174_, lean_object* v_a_175_, lean_object* v_b_176_){
_start:
{
lean_object* v_res_177_; 
v_res_177_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(v_upperBound_170_, v___x_171_, v_p2_172_, v_s_173_, v_p1_174_, v_a_175_, v_b_176_);
lean_dec_ref(v_s_173_);
lean_dec_ref(v___x_171_);
lean_dec(v_upperBound_170_);
return v_res_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_linesBetween(lean_object* v_s_178_, lean_object* v_src_179_, lean_object* v_p1_180_, lean_object* v_p2_181_){
_start:
{
lean_object* v_i0_182_; lean_object* v___x_183_; uint8_t v___x_184_; 
v_i0_182_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_179_, v_p1_180_);
v___x_183_ = lean_array_get_size(v_src_179_);
v___x_184_ = lean_nat_dec_lt(v_i0_182_, v___x_183_);
if (v___x_184_ == 0)
{
lean_object* v___x_185_; lean_object* v___x_186_; 
lean_dec(v_i0_182_);
v___x_185_ = l_Lean_Markdown_subsliceClamped___redArg(v_p1_180_, v_p2_181_);
v___x_186_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_185_);
return v___x_186_;
}
else
{
lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v_out_191_; lean_object* v___x_192_; 
v___x_187_ = lean_unsigned_to_nat(1u);
v___x_188_ = lean_nat_add(v_i0_182_, v___x_187_);
v___x_189_ = lean_array_fget_borrowed(v_src_179_, v_i0_182_);
lean_dec(v_i0_182_);
lean_inc(v___x_189_);
lean_inc(v_p2_181_);
lean_inc(v_p1_180_);
v___x_190_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(v_s_178_, v_p1_180_, v_p2_181_, v___x_189_);
v_out_191_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_190_);
v___x_192_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(v___x_183_, v_src_179_, v_p2_181_, v_s_178_, v_p1_180_, v___x_188_, v_out_191_);
return v___x_192_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_linesBetween___boxed(lean_object* v_s_193_, lean_object* v_src_194_, lean_object* v_p1_195_, lean_object* v_p2_196_){
_start:
{
lean_object* v_res_197_; 
v_res_197_ = l_Lean_Markdown_InlineSource_linesBetween(v_s_193_, v_src_194_, v_p1_195_, v_p2_196_);
lean_dec_ref(v_src_194_);
lean_dec_ref(v_s_193_);
return v_res_197_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0(lean_object* v_upperBound_198_, lean_object* v___x_199_, lean_object* v_p2_200_, lean_object* v_s_201_, lean_object* v_p1_202_, lean_object* v_inst_203_, lean_object* v_R_204_, lean_object* v_a_205_, lean_object* v_b_206_, lean_object* v_c_207_){
_start:
{
lean_object* v___x_208_; 
v___x_208_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(v_upperBound_198_, v___x_199_, v_p2_200_, v_s_201_, v_p1_202_, v_a_205_, v_b_206_);
return v___x_208_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___boxed(lean_object* v_upperBound_209_, lean_object* v___x_210_, lean_object* v_p2_211_, lean_object* v_s_212_, lean_object* v_p1_213_, lean_object* v_inst_214_, lean_object* v_R_215_, lean_object* v_a_216_, lean_object* v_b_217_, lean_object* v_c_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0(v_upperBound_209_, v___x_210_, v_p2_211_, v_s_212_, v_p1_213_, v_inst_214_, v_R_215_, v_a_216_, v_b_217_, v_c_218_);
lean_dec_ref(v_s_212_);
lean_dec_ref(v___x_210_);
lean_dec(v_upperBound_209_);
return v_res_219_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(lean_object* v_s_220_, lean_object* v_input_221_, lean_object* v_a_222_){
_start:
{
lean_object* v_endExclusive_223_; lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v_endExclusive_223_ = lean_ctor_get(v_input_221_, 1);
v___x_224_ = lean_unsigned_to_nat(1u);
v___x_225_ = lean_nat_add(v_a_222_, v___x_224_);
v___x_226_ = lean_nat_dec_le(v___x_225_, v_endExclusive_223_);
lean_dec(v___x_225_);
if (v___x_226_ == 0)
{
return v_a_222_;
}
else
{
lean_object* v_str_227_; lean_object* v_startInclusive_228_; lean_object* v___x_234_; uint32_t v___x_235_; uint32_t v___x_236_; uint8_t v___x_237_; 
v_str_227_ = lean_ctor_get(v_s_220_, 0);
v_startInclusive_228_ = lean_ctor_get(v_s_220_, 1);
v___x_234_ = lean_nat_add(v_startInclusive_228_, v_a_222_);
v___x_235_ = lean_string_utf8_get_fast(v_str_227_, v___x_234_);
lean_dec(v___x_234_);
v___x_236_ = 32;
v___x_237_ = lean_uint32_dec_eq(v___x_235_, v___x_236_);
if (v___x_237_ == 0)
{
uint32_t v___x_238_; uint8_t v___x_239_; 
v___x_238_ = 9;
v___x_239_ = lean_uint32_dec_eq(v___x_235_, v___x_238_);
if (v___x_239_ == 0)
{
return v_a_222_;
}
else
{
goto v___jp_229_;
}
}
else
{
goto v___jp_229_;
}
v___jp_229_:
{
lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; 
v___x_230_ = lean_nat_add(v_startInclusive_228_, v_a_222_);
lean_dec(v_a_222_);
v___x_231_ = lean_string_utf8_next_fast(v_str_227_, v___x_230_);
lean_dec(v___x_230_);
v___x_232_ = lean_nat_sub(v___x_231_, v_startInclusive_228_);
v_a_222_ = v___x_232_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg___boxed(lean_object* v_s_240_, lean_object* v_input_241_, lean_object* v_a_242_){
_start:
{
lean_object* v_res_243_; 
v_res_243_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_240_, v_input_241_, v_a_242_);
lean_dec_ref(v_input_241_);
lean_dec_ref(v_s_240_);
return v_res_243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces(lean_object* v_s_244_, lean_object* v_input_245_, lean_object* v_p_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_244_, v_input_245_, v_p_246_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces___boxed(lean_object* v_s_248_, lean_object* v_input_249_, lean_object* v_p_250_){
_start:
{
lean_object* v_res_251_; 
v_res_251_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces(v_s_248_, v_input_249_, v_p_250_);
lean_dec_ref(v_input_249_);
lean_dec_ref(v_s_248_);
return v_res_251_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0(lean_object* v_s_252_, lean_object* v_input_253_, lean_object* v_inst_254_, lean_object* v_a_255_){
_start:
{
lean_object* v___x_256_; 
v___x_256_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_252_, v_input_253_, v_a_255_);
return v___x_256_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___boxed(lean_object* v_s_257_, lean_object* v_input_258_, lean_object* v_inst_259_, lean_object* v_a_260_){
_start:
{
lean_object* v_res_261_; 
v_res_261_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0(v_s_257_, v_input_258_, v_inst_259_, v_a_260_);
lean_dec_ref(v_input_258_);
lean_dec_ref(v_s_257_);
return v_res_261_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineSource_ofLines___lam__0(uint32_t v___y_262_){
_start:
{
uint32_t v___x_263_; uint8_t v___x_264_; 
v___x_263_ = 32;
v___x_264_ = lean_uint32_dec_eq(v___y_262_, v___x_263_);
if (v___x_264_ == 0)
{
uint32_t v___x_265_; uint8_t v___x_266_; 
v___x_265_ = 9;
v___x_266_ = lean_uint32_dec_eq(v___y_262_, v___x_265_);
if (v___x_266_ == 0)
{
uint32_t v___x_267_; uint8_t v___x_268_; 
v___x_267_ = 13;
v___x_268_ = lean_uint32_dec_eq(v___y_262_, v___x_267_);
if (v___x_268_ == 0)
{
uint32_t v___x_269_; uint8_t v___x_270_; 
v___x_269_ = 10;
v___x_270_ = lean_uint32_dec_eq(v___y_262_, v___x_269_);
return v___x_270_;
}
else
{
return v___x_268_;
}
}
else
{
return v___x_266_;
}
}
else
{
return v___x_264_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines___lam__0___boxed(lean_object* v___y_271_){
_start:
{
uint32_t v___y_365__boxed_272_; uint8_t v_res_273_; lean_object* v_r_274_; 
v___y_365__boxed_272_ = lean_unbox_uint32(v___y_271_);
lean_dec(v___y_271_);
v_res_273_ = l_Lean_Markdown_InlineSource_ofLines___lam__0(v___y_365__boxed_272_);
v_r_274_ = lean_box(v_res_273_);
return v_r_274_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(lean_object* v_s_275_, lean_object* v_count_276_, size_t v_sz_277_, size_t v_i_278_, lean_object* v_bs_279_){
_start:
{
uint8_t v___x_280_; 
v___x_280_ = lean_usize_dec_lt(v_i_278_, v_sz_277_);
if (v___x_280_ == 0)
{
return v_bs_279_;
}
else
{
lean_object* v_v_281_; lean_object* v_startInclusive_282_; lean_object* v_endExclusive_283_; lean_object* v___x_284_; lean_object* v_bs_x27_285_; lean_object* v___y_287_; lean_object* v___x_292_; lean_object* v_start_293_; lean_object* v___x_295_; uint8_t v_isShared_296_; uint8_t v_isSharedCheck_311_; 
v_v_281_ = lean_array_uget(v_bs_279_, v_i_278_);
v_startInclusive_282_ = lean_ctor_get(v_v_281_, 0);
v_endExclusive_283_ = lean_ctor_get(v_v_281_, 1);
lean_inc(v_endExclusive_283_);
v___x_284_ = lean_unsigned_to_nat(0u);
v_bs_x27_285_ = lean_array_uset(v_bs_279_, v_i_278_, v___x_284_);
v___x_292_ = lean_usize_to_nat(v_i_278_);
lean_inc(v_startInclusive_282_);
v_start_293_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_275_, v_v_281_, v_startInclusive_282_);
v_isSharedCheck_311_ = !lean_is_exclusive(v_v_281_);
if (v_isSharedCheck_311_ == 0)
{
lean_object* v_unused_312_; lean_object* v_unused_313_; 
v_unused_312_ = lean_ctor_get(v_v_281_, 1);
lean_dec(v_unused_312_);
v_unused_313_ = lean_ctor_get(v_v_281_, 0);
lean_dec(v_unused_313_);
v___x_295_ = v_v_281_;
v_isShared_296_ = v_isSharedCheck_311_;
goto v_resetjp_294_;
}
else
{
lean_dec(v_v_281_);
v___x_295_ = lean_box(0);
v_isShared_296_ = v_isSharedCheck_311_;
goto v_resetjp_294_;
}
v___jp_286_:
{
size_t v___x_288_; size_t v___x_289_; lean_object* v___x_290_; 
v___x_288_ = ((size_t)1ULL);
v___x_289_ = lean_usize_add(v_i_278_, v___x_288_);
v___x_290_ = lean_array_uset(v_bs_x27_285_, v_i_278_, v___y_287_);
v_i_278_ = v___x_289_;
v_bs_279_ = v___x_290_;
goto _start;
}
v_resetjp_294_:
{
lean_object* v___x_297_; lean_object* v___x_298_; uint8_t v___x_299_; 
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v___x_292_, v___x_297_);
lean_dec(v___x_292_);
v___x_299_ = lean_nat_dec_lt(v___x_298_, v_count_276_);
lean_dec(v___x_298_);
if (v___x_299_ == 0)
{
lean_object* v___x_300_; 
lean_del_object(v___x_295_);
v___x_300_ = l_Lean_Markdown_subsliceClamped___redArg(v_start_293_, v_endExclusive_283_);
v___y_287_ = v___x_300_;
goto v___jp_286_;
}
else
{
lean_object* v_startInclusive_301_; lean_object* v_endExclusive_302_; lean_object* v___x_303_; lean_object* v___x_305_; 
v_startInclusive_301_ = lean_ctor_get(v_s_275_, 1);
v_endExclusive_302_ = lean_ctor_get(v_s_275_, 2);
v___x_303_ = lean_nat_sub(v_endExclusive_302_, v_startInclusive_301_);
if (v_isShared_296_ == 0)
{
lean_ctor_set(v___x_295_, 1, v___x_303_);
lean_ctor_set(v___x_295_, 0, v___x_284_);
v___x_305_ = v___x_295_;
goto v_reusejp_304_;
}
else
{
lean_object* v_reuseFailAlloc_310_; 
v_reuseFailAlloc_310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_310_, 0, v___x_284_);
lean_ctor_set(v_reuseFailAlloc_310_, 1, v___x_303_);
v___x_305_ = v_reuseFailAlloc_310_;
goto v_reusejp_304_;
}
v_reusejp_304_:
{
lean_object* v___x_306_; 
v___x_306_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_275_, v___x_305_, v_endExclusive_283_);
lean_dec_ref(v___x_305_);
if (lean_obj_tag(v___x_306_) == 0)
{
lean_object* v___x_307_; 
v___x_307_ = l_Lean_Markdown_subsliceClamped___redArg(v_start_293_, v_endExclusive_283_);
v___y_287_ = v___x_307_;
goto v___jp_286_;
}
else
{
lean_object* v_val_308_; lean_object* v___x_309_; 
lean_dec(v_endExclusive_283_);
v_val_308_ = lean_ctor_get(v___x_306_, 0);
lean_inc(v_val_308_);
lean_dec_ref_known(v___x_306_, 1);
v___x_309_ = l_Lean_Markdown_subsliceClamped___redArg(v_start_293_, v_val_308_);
v___y_287_ = v___x_309_;
goto v___jp_286_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg___boxed(lean_object* v_s_314_, lean_object* v_count_315_, lean_object* v_sz_316_, lean_object* v_i_317_, lean_object* v_bs_318_){
_start:
{
size_t v_sz_boxed_319_; size_t v_i_boxed_320_; lean_object* v_res_321_; 
v_sz_boxed_319_ = lean_unbox_usize(v_sz_316_);
lean_dec(v_sz_316_);
v_i_boxed_320_ = lean_unbox_usize(v_i_317_);
lean_dec(v_i_317_);
v_res_321_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(v_s_314_, v_count_315_, v_sz_boxed_319_, v_i_boxed_320_, v_bs_318_);
lean_dec(v_count_315_);
lean_dec_ref(v_s_314_);
return v_res_321_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object* v_s_323_, lean_object* v_lines_324_){
_start:
{
lean_object* v___f_325_; lean_object* v_count_326_; size_t v_sz_327_; size_t v___x_328_; lean_object* v_out_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v_lastIdx_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; 
v___f_325_ = ((lean_object*)(l_Lean_Markdown_InlineSource_ofLines___closed__0));
v_count_326_ = lean_array_get_size(v_lines_324_);
v_sz_327_ = lean_array_size(v_lines_324_);
v___x_328_ = ((size_t)0ULL);
v_out_329_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(v_s_323_, v_count_326_, v_sz_327_, v___x_328_, v_lines_324_);
v___x_330_ = lean_array_get_size(v_out_329_);
v___x_331_ = lean_unsigned_to_nat(1u);
v_lastIdx_332_ = lean_nat_sub(v___x_330_, v___x_331_);
v___x_333_ = lean_array_fget_borrowed(v_out_329_, v_lastIdx_332_);
lean_inc(v___x_333_);
v___x_334_ = l_Lean_Markdown_trimTrailing(v_s_323_, v___x_333_, v___f_325_);
v___x_335_ = lean_array_fset(v_out_329_, v_lastIdx_332_, v___x_334_);
lean_dec(v_lastIdx_332_);
return v___x_335_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines___boxed(lean_object* v_s_336_, lean_object* v_lines_337_){
_start:
{
lean_object* v_res_338_; 
v_res_338_ = l_Lean_Markdown_InlineSource_ofLines(v_s_336_, v_lines_337_);
lean_dec_ref(v_s_336_);
return v_res_338_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0(lean_object* v_s_339_, lean_object* v_count_340_, lean_object* v_as_341_, size_t v_sz_342_, size_t v_i_343_, lean_object* v_bs_344_){
_start:
{
lean_object* v___x_345_; 
v___x_345_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(v_s_339_, v_count_340_, v_sz_342_, v_i_343_, v_bs_344_);
return v___x_345_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___boxed(lean_object* v_s_346_, lean_object* v_count_347_, lean_object* v_as_348_, lean_object* v_sz_349_, lean_object* v_i_350_, lean_object* v_bs_351_){
_start:
{
size_t v_sz_boxed_352_; size_t v_i_boxed_353_; lean_object* v_res_354_; 
v_sz_boxed_352_ = lean_unbox_usize(v_sz_349_);
lean_dec(v_sz_349_);
v_i_boxed_353_ = lean_unbox_usize(v_i_350_);
lean_dec(v_i_350_);
v_res_354_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0(v_s_346_, v_count_347_, v_as_348_, v_sz_boxed_352_, v_i_boxed_353_, v_bs_351_);
lean_dec_ref(v_as_348_);
lean_dec(v_count_347_);
lean_dec_ref(v_s_346_);
return v_res_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_instInhabited(lean_object* v_s_355_){
_start:
{
lean_object* v_startInclusive_356_; lean_object* v_endExclusive_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; 
v_startInclusive_356_ = lean_ctor_get(v_s_355_, 1);
v_endExclusive_357_ = lean_ctor_get(v_s_355_, 2);
v___x_358_ = lean_nat_sub(v_endExclusive_357_, v_startInclusive_356_);
lean_inc(v___x_358_);
v___x_359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_359_, 0, v___x_358_);
lean_ctor_set(v___x_359_, 1, v___x_358_);
v___x_360_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_359_);
v___x_361_ = l_Lean_Markdown_InlineSource_ofLines(v_s_355_, v___x_360_);
return v___x_361_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_instInhabited___boxed(lean_object* v_s_362_){
_start:
{
lean_object* v_res_363_; 
v_res_363_ = l_Lean_Markdown_InlineSource_instInhabited(v_s_362_);
lean_dec_ref(v_s_362_);
return v_res_363_;
}
}
lean_object* runtime_initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Array_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_Markdown_Lines(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin) {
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
res = runtime_initialize_Init_Data_Array_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Lines(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_Array_Basic(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
lean_object* initialize_Init_Data_Array_MapIdx(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Iterators(uint8_t builtin);
lean_object* initialize_Init_Data_Range_Polymorphic_Nat(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Lean_Data_Markdown_Lines(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_InlineSource(uint8_t builtin) {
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
res = initialize_Init_Data_Array_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Iterators(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Range_Polymorphic_Nat(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_Markdown_Lines(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_InlineSource(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_InlineSource(builtin);
}
#ifdef __cplusplus
}
#endif
