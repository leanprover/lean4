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
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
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
lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v_endExclusive_36_; uint8_t v___x_37_; 
v___x_32_ = lean_nat_add(v_lo_29_, v_hi_30_);
v___x_33_ = lean_unsigned_to_nat(1u);
v___x_34_ = lean_nat_shiftr(v___x_32_, v___x_33_);
lean_dec(v___x_32_);
v___x_35_ = lean_array_fget_borrowed(v_src_27_, v___x_34_);
v_endExclusive_36_ = lean_ctor_get(v___x_35_, 1);
v___x_37_ = lean_nat_dec_lt(v_p_28_, v_endExclusive_36_);
if (v___x_37_ == 0)
{
lean_object* v___x_38_; 
lean_dec(v_lo_29_);
v___x_38_ = lean_nat_add(v___x_34_, v___x_33_);
lean_dec(v___x_34_);
v_lo_29_ = v___x_38_;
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
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg___boxed(lean_object* v_src_41_, lean_object* v_p_42_, lean_object* v_lo_43_, lean_object* v_hi_44_){
_start:
{
lean_object* v_res_45_; 
v_res_45_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(v_src_41_, v_p_42_, v_lo_43_, v_hi_44_);
lean_dec(v_p_42_);
lean_dec_ref(v_src_41_);
return v_res_45_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go(lean_object* v_s_46_, lean_object* v_src_47_, lean_object* v_p_48_, lean_object* v_lo_49_, lean_object* v_hi_50_, lean_object* v_h_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(v_src_47_, v_p_48_, v_lo_49_, v_hi_50_);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___boxed(lean_object* v_s_53_, lean_object* v_src_54_, lean_object* v_p_55_, lean_object* v_lo_56_, lean_object* v_hi_57_, lean_object* v_h_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go(v_s_53_, v_src_54_, v_p_55_, v_lo_56_, v_hi_57_, v_h_58_);
lean_dec(v_p_55_);
lean_dec_ref(v_src_54_);
lean_dec_ref(v_s_53_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg(lean_object* v_src_60_, lean_object* v_p_61_){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_unsigned_to_nat(0u);
v___x_63_ = lean_array_get_size(v_src_60_);
v___x_64_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_lineIndex_go___redArg(v_src_60_, v_p_61_, v___x_62_, v___x_63_);
return v___x_64_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___redArg___boxed(lean_object* v_src_65_, lean_object* v_p_66_){
_start:
{
lean_object* v_res_67_; 
v_res_67_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_65_, v_p_66_);
lean_dec(v_p_66_);
lean_dec_ref(v_src_65_);
return v_res_67_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex(lean_object* v_s_68_, lean_object* v_src_69_, lean_object* v_p_70_){
_start:
{
lean_object* v___x_71_; 
v___x_71_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_69_, v_p_70_);
return v___x_71_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_lineIndex___boxed(lean_object* v_s_72_, lean_object* v_src_73_, lean_object* v_p_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_Lean_Markdown_InlineSource_lineIndex(v_s_72_, v_src_73_, v_p_74_);
lean_dec(v_p_74_);
lean_dec_ref(v_src_73_);
lean_dec_ref(v_s_72_);
return v_res_75_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(lean_object* v_x_76_, lean_object* v_x_77_){
_start:
{
if (!lean_is_scalar(v_x_76_))
{
if (!lean_is_scalar(v_x_77_))
{
lean_object* v_val_81_; lean_object* v_val_82_; uint32_t v___x_83_; uint32_t v___x_84_; uint8_t v___x_85_; 
v_val_81_ = lean_ctor_get(v_x_76_, 0);
v_val_82_ = lean_ctor_get(v_x_77_, 0);
v___x_83_ = lean_unbox_uint32(v_val_81_);
v___x_84_ = lean_unbox_uint32(v_val_82_);
v___x_85_ = lean_uint32_dec_eq(v___x_83_, v___x_84_);
return v___x_85_;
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
if (!lean_is_scalar(v_x_77_))
{
uint8_t v___x_79_; 
v___x_79_ = 0;
return v___x_79_;
}
else
{
uint8_t v___x_78_; 
v___x_78_ = 1;
return v___x_78_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0___boxed(lean_object* v_x_86_, lean_object* v_x_87_){
_start:
{
uint8_t v_res_88_; lean_object* v_r_89_; 
v_res_88_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(v_x_86_, v_x_87_);
lean_dec(v_x_87_);
lean_dec(v_x_86_);
v_r_89_ = lean_box(v_res_88_);
return v_r_89_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(lean_object* v_s_90_, lean_object* v_line_91_, lean_object* v_p_92_, uint32_t v_c_93_){
_start:
{
lean_object* v___x_94_; 
v___x_94_ = l_String_Slice_Pos_prev_x3f(v_s_90_, v_p_92_);
if (!lean_is_scalar(v___x_94_))
{
lean_object* v_val_95_; lean_object* v___x_97_; uint8_t v_isShared_98_; uint8_t v_isSharedCheck_118_; 
v_val_95_ = lean_ctor_get(v___x_94_, 0);
v_isSharedCheck_118_ = !lean_is_exclusive(v___x_94_);
if (v_isSharedCheck_118_ == 0)
{
v___x_97_ = v___x_94_;
v_isShared_98_ = v_isSharedCheck_118_;
goto v_resetjp_96_;
}
else
{
lean_inc(v_val_95_);
lean_dec(v___x_94_);
v___x_97_ = lean_box(0);
v_isShared_98_ = v_isSharedCheck_118_;
goto v_resetjp_96_;
}
v_resetjp_96_:
{
lean_object* v___y_100_; lean_object* v_startInclusive_106_; uint8_t v___x_107_; 
v_startInclusive_106_ = lean_ctor_get(v_line_91_, 0);
v___x_107_ = lean_nat_dec_le(v_startInclusive_106_, v_val_95_);
if (v___x_107_ == 0)
{
lean_del_object(v___x_97_);
lean_dec(v_val_95_);
lean_inc(v_p_92_);
return v_p_92_;
}
else
{
lean_object* v_str_108_; lean_object* v_startInclusive_109_; lean_object* v_endExclusive_110_; lean_object* v___x_111_; uint8_t v_decide_112_; 
v_str_108_ = lean_ctor_get(v_s_90_, 0);
v_startInclusive_109_ = lean_ctor_get(v_s_90_, 1);
v_endExclusive_110_ = lean_ctor_get(v_s_90_, 2);
v___x_111_ = lean_nat_sub(v_endExclusive_110_, v_startInclusive_109_);
v_decide_112_ = lean_nat_dec_eq(v_val_95_, v___x_111_);
lean_dec(v___x_111_);
if (v_decide_112_ == 0)
{
lean_object* v___x_113_; uint32_t v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_113_ = lean_nat_add(v_startInclusive_109_, v_val_95_);
v___x_114_ = lean_string_utf8_get_fast(v_str_108_, v___x_113_);
lean_dec(v___x_113_);
v___x_115_ = lean_box_uint32(v___x_114_);
v___x_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_116_, 0, v___x_115_);
v___y_100_ = v___x_116_;
goto v___jp_99_;
}
else
{
lean_object* v___x_117_; 
v___x_117_ = lean_box(0);
v___y_100_ = v___x_117_;
goto v___jp_99_;
}
}
v___jp_99_:
{
lean_object* v___x_101_; lean_object* v___x_103_; 
v___x_101_ = lean_box_uint32(v_c_93_);
if (v_isShared_98_ == 0)
{
lean_ctor_set(v___x_97_, 0, v___x_101_);
v___x_103_ = v___x_97_;
goto v_reusejp_102_;
}
else
{
lean_object* v_reuseFailAlloc_105_; 
v_reuseFailAlloc_105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_105_, 0, v___x_101_);
v___x_103_ = v_reuseFailAlloc_105_;
goto v_reusejp_102_;
}
v_reusejp_102_:
{
uint8_t v___x_104_; 
v___x_104_ = l_instBEqOption_beq___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back_spec__0(v___y_100_, v___x_103_);
lean_dec_ref(v___x_103_);
lean_dec(v___y_100_);
if (v___x_104_ == 0)
{
lean_dec(v_val_95_);
lean_inc(v_p_92_);
return v_p_92_;
}
else
{
return v_val_95_;
}
}
}
}
}
else
{
lean_inc(v_p_92_);
return v_p_92_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back___boxed(lean_object* v_s_119_, lean_object* v_line_120_, lean_object* v_p_121_, lean_object* v_c_122_){
_start:
{
uint32_t v_c_boxed_123_; lean_object* v_res_124_; 
v_c_boxed_123_ = lean_unbox_uint32(v_c_122_);
lean_dec(v_c_122_);
v_res_124_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(v_s_119_, v_line_120_, v_p_121_, v_c_boxed_123_);
lean_dec(v_p_121_);
lean_dec_ref(v_line_120_);
lean_dec_ref(v_s_119_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(lean_object* v_s_125_, lean_object* v_line_126_){
_start:
{
lean_object* v_endExclusive_127_; uint32_t v___x_128_; lean_object* v___x_129_; uint32_t v___x_130_; lean_object* v___x_131_; 
v_endExclusive_127_ = lean_ctor_get(v_line_126_, 1);
v___x_128_ = 10;
v___x_129_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(v_s_125_, v_line_126_, v_endExclusive_127_, v___x_128_);
v___x_130_ = 13;
v___x_131_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_back(v_s_125_, v_line_126_, v___x_129_, v___x_130_);
lean_dec(v___x_129_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd___boxed(lean_object* v_s_132_, lean_object* v_line_133_){
_start:
{
lean_object* v_res_134_; 
v_res_134_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(v_s_132_, v_line_133_);
lean_dec_ref(v_line_133_);
lean_dec_ref(v_s_132_);
return v_res_134_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(lean_object* v_s_135_, lean_object* v_p1_136_, lean_object* v_p2_137_, lean_object* v_line_138_){
_start:
{
lean_object* v___y_140_; lean_object* v_startInclusive_145_; uint8_t v___x_146_; 
v_startInclusive_145_ = lean_ctor_get(v_line_138_, 0);
v___x_146_ = lean_nat_dec_le(v_startInclusive_145_, v_p1_136_);
if (v___x_146_ == 0)
{
lean_dec(v_p1_136_);
lean_inc(v_startInclusive_145_);
v___y_140_ = v_startInclusive_145_;
goto v___jp_139_;
}
else
{
v___y_140_ = v_p1_136_;
goto v___jp_139_;
}
v___jp_139_:
{
lean_object* v___x_141_; uint8_t v___x_142_; 
v___x_141_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_textEnd(v_s_135_, v_line_138_);
lean_dec_ref(v_line_138_);
v___x_142_ = lean_nat_dec_le(v___x_141_, v_p2_137_);
if (v___x_142_ == 0)
{
lean_object* v___x_143_; 
lean_dec(v___x_141_);
v___x_143_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_140_, v_p2_137_);
return v___x_143_;
}
else
{
lean_object* v___x_144_; 
lean_dec(v_p2_137_);
v___x_144_ = l_Lean_Markdown_subsliceClamped___redArg(v___y_140_, v___x_141_);
return v___x_144_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip___boxed(lean_object* v_s_147_, lean_object* v_p1_148_, lean_object* v_p2_149_, lean_object* v_line_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(v_s_147_, v_p1_148_, v_p2_149_, v_line_150_);
lean_dec_ref(v_s_147_);
return v_res_151_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(lean_object* v_upperBound_152_, lean_object* v___x_153_, lean_object* v_p2_154_, lean_object* v_s_155_, lean_object* v_p1_156_, lean_object* v_a_157_, lean_object* v_b_158_){
_start:
{
uint8_t v___x_159_; 
v___x_159_ = lean_nat_dec_lt(v_a_157_, v_upperBound_152_);
if (v___x_159_ == 0)
{
lean_dec(v_a_157_);
lean_dec(v_p1_156_);
lean_dec(v_p2_154_);
return v_b_158_;
}
else
{
lean_object* v___x_160_; lean_object* v_startInclusive_161_; uint8_t v___x_162_; 
v___x_160_ = lean_array_fget_borrowed(v___x_153_, v_a_157_);
v_startInclusive_161_ = lean_ctor_get(v___x_160_, 0);
v___x_162_ = lean_nat_dec_lt(v_p2_154_, v_startInclusive_161_);
if (v___x_162_ == 0)
{
lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
lean_inc(v___x_160_);
lean_inc(v_p2_154_);
lean_inc(v_p1_156_);
v___x_163_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(v_s_155_, v_p1_156_, v_p2_154_, v___x_160_);
v___x_164_ = lean_array_push(v_b_158_, v___x_163_);
v___x_165_ = lean_unsigned_to_nat(1u);
v___x_166_ = lean_nat_add(v_a_157_, v___x_165_);
lean_dec(v_a_157_);
v_a_157_ = v___x_166_;
v_b_158_ = v___x_164_;
goto _start;
}
else
{
lean_dec(v_a_157_);
lean_dec(v_p1_156_);
lean_dec(v_p2_154_);
return v_b_158_;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg___boxed(lean_object* v_upperBound_168_, lean_object* v___x_169_, lean_object* v_p2_170_, lean_object* v_s_171_, lean_object* v_p1_172_, lean_object* v_a_173_, lean_object* v_b_174_){
_start:
{
lean_object* v_res_175_; 
v_res_175_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(v_upperBound_168_, v___x_169_, v_p2_170_, v_s_171_, v_p1_172_, v_a_173_, v_b_174_);
lean_dec_ref(v_s_171_);
lean_dec_ref(v___x_169_);
lean_dec(v_upperBound_168_);
return v_res_175_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_linesBetween(lean_object* v_s_176_, lean_object* v_src_177_, lean_object* v_p1_178_, lean_object* v_p2_179_){
_start:
{
lean_object* v_i0_180_; lean_object* v___x_181_; uint8_t v___x_182_; 
v_i0_180_ = l_Lean_Markdown_InlineSource_lineIndex___redArg(v_src_177_, v_p1_178_);
v___x_181_ = lean_array_get_size(v_src_177_);
v___x_182_ = lean_nat_dec_lt(v_i0_180_, v___x_181_);
if (v___x_182_ == 0)
{
lean_object* v___x_183_; lean_object* v___x_184_; 
lean_dec(v_i0_180_);
v___x_183_ = l_Lean_Markdown_subsliceClamped___redArg(v_p1_178_, v_p2_179_);
v___x_184_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_183_);
return v___x_184_;
}
else
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v_out_189_; lean_object* v___x_190_; 
v___x_185_ = lean_unsigned_to_nat(1u);
v___x_186_ = lean_nat_add(v_i0_180_, v___x_185_);
v___x_187_ = lean_array_fget_borrowed(v_src_177_, v_i0_180_);
lean_dec(v_i0_180_);
lean_inc(v___x_187_);
lean_inc(v_p2_179_);
lean_inc(v_p1_178_);
v___x_188_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_linesBetween_clip(v_s_176_, v_p1_178_, v_p2_179_, v___x_187_);
v_out_189_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_188_);
v___x_190_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(v___x_181_, v_src_177_, v_p2_179_, v_s_176_, v_p1_178_, v___x_186_, v_out_189_);
return v___x_190_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_linesBetween___boxed(lean_object* v_s_191_, lean_object* v_src_192_, lean_object* v_p1_193_, lean_object* v_p2_194_){
_start:
{
lean_object* v_res_195_; 
v_res_195_ = l_Lean_Markdown_InlineSource_linesBetween(v_s_191_, v_src_192_, v_p1_193_, v_p2_194_);
lean_dec_ref(v_src_192_);
lean_dec_ref(v_s_191_);
return v_res_195_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0(lean_object* v_upperBound_196_, lean_object* v___x_197_, lean_object* v_p2_198_, lean_object* v_s_199_, lean_object* v_p1_200_, lean_object* v_inst_201_, lean_object* v_R_202_, lean_object* v_a_203_, lean_object* v_b_204_, lean_object* v_c_205_){
_start:
{
lean_object* v___x_206_; 
v___x_206_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___redArg(v_upperBound_196_, v___x_197_, v_p2_198_, v_s_199_, v_p1_200_, v_a_203_, v_b_204_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0___boxed(lean_object* v_upperBound_207_, lean_object* v___x_208_, lean_object* v_p2_209_, lean_object* v_s_210_, lean_object* v_p1_211_, lean_object* v_inst_212_, lean_object* v_R_213_, lean_object* v_a_214_, lean_object* v_b_215_, lean_object* v_c_216_){
_start:
{
lean_object* v_res_217_; 
v_res_217_ = l_WellFounded_opaqueFix_u2083___at___00Lean_Markdown_InlineSource_linesBetween_spec__0(v_upperBound_207_, v___x_208_, v_p2_209_, v_s_210_, v_p1_211_, v_inst_212_, v_R_213_, v_a_214_, v_b_215_, v_c_216_);
lean_dec_ref(v_s_210_);
lean_dec_ref(v___x_208_);
lean_dec(v_upperBound_207_);
return v_res_217_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(lean_object* v_s_218_, lean_object* v_input_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_endExclusive_221_; uint8_t v___x_222_; 
v_endExclusive_221_ = lean_ctor_get(v_input_219_, 1);
v___x_222_ = lean_nat_dec_lt(v_a_220_, v_endExclusive_221_);
if (v___x_222_ == 0)
{
return v_a_220_;
}
else
{
lean_object* v_str_223_; lean_object* v_startInclusive_224_; lean_object* v___x_230_; uint32_t v___x_231_; uint32_t v___x_232_; uint8_t v___x_233_; 
v_str_223_ = lean_ctor_get(v_s_218_, 0);
v_startInclusive_224_ = lean_ctor_get(v_s_218_, 1);
v___x_230_ = lean_nat_add(v_startInclusive_224_, v_a_220_);
v___x_231_ = lean_string_utf8_get_fast(v_str_223_, v___x_230_);
lean_dec(v___x_230_);
v___x_232_ = 32;
v___x_233_ = lean_uint32_dec_eq(v___x_231_, v___x_232_);
if (v___x_233_ == 0)
{
uint32_t v___x_234_; uint8_t v___x_235_; 
v___x_234_ = 9;
v___x_235_ = lean_uint32_dec_eq(v___x_231_, v___x_234_);
if (v___x_235_ == 0)
{
return v_a_220_;
}
else
{
goto v___jp_225_;
}
}
else
{
goto v___jp_225_;
}
v___jp_225_:
{
lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_226_ = lean_nat_add(v_startInclusive_224_, v_a_220_);
lean_dec(v_a_220_);
v___x_227_ = lean_string_utf8_next_fast(v_str_223_, v___x_226_);
lean_dec(v___x_226_);
v___x_228_ = lean_nat_sub(v___x_227_, v_startInclusive_224_);
v_a_220_ = v___x_228_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg___boxed(lean_object* v_s_236_, lean_object* v_input_237_, lean_object* v_a_238_){
_start:
{
lean_object* v_res_239_; 
v_res_239_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_236_, v_input_237_, v_a_238_);
lean_dec_ref(v_input_237_);
lean_dec_ref(v_s_236_);
return v_res_239_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces(lean_object* v_s_240_, lean_object* v_input_241_, lean_object* v_p_242_){
_start:
{
lean_object* v___x_243_; 
v___x_243_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_240_, v_input_241_, v_p_242_);
return v___x_243_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces___boxed(lean_object* v_s_244_, lean_object* v_input_245_, lean_object* v_p_246_){
_start:
{
lean_object* v_res_247_; 
v_res_247_ = l___private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces(v_s_244_, v_input_245_, v_p_246_);
lean_dec_ref(v_input_245_);
lean_dec_ref(v_s_244_);
return v_res_247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0(lean_object* v_s_248_, lean_object* v_input_249_, lean_object* v_inst_250_, lean_object* v_a_251_){
_start:
{
lean_object* v___x_252_; 
v___x_252_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_248_, v_input_249_, v_a_251_);
return v___x_252_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___boxed(lean_object* v_s_253_, lean_object* v_input_254_, lean_object* v_inst_255_, lean_object* v_a_256_){
_start:
{
lean_object* v_res_257_; 
v_res_257_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0(v_s_253_, v_input_254_, v_inst_255_, v_a_256_);
lean_dec_ref(v_input_254_);
lean_dec_ref(v_s_253_);
return v_res_257_;
}
}
LEAN_EXPORT uint8_t l_Lean_Markdown_InlineSource_ofLines___lam__0(uint32_t v___y_258_){
_start:
{
uint32_t v___x_259_; uint8_t v___x_260_; 
v___x_259_ = 32;
v___x_260_ = lean_uint32_dec_eq(v___y_258_, v___x_259_);
if (v___x_260_ == 0)
{
uint32_t v___x_261_; uint8_t v___x_262_; 
v___x_261_ = 9;
v___x_262_ = lean_uint32_dec_eq(v___y_258_, v___x_261_);
if (v___x_262_ == 0)
{
uint32_t v___x_263_; uint8_t v___x_264_; 
v___x_263_ = 13;
v___x_264_ = lean_uint32_dec_eq(v___y_258_, v___x_263_);
if (v___x_264_ == 0)
{
uint32_t v___x_265_; uint8_t v___x_266_; 
v___x_265_ = 10;
v___x_266_ = lean_uint32_dec_eq(v___y_258_, v___x_265_);
return v___x_266_;
}
else
{
return v___x_264_;
}
}
else
{
return v___x_262_;
}
}
else
{
return v___x_260_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines___lam__0___boxed(lean_object* v___y_267_){
_start:
{
uint32_t v___y_302__boxed_268_; uint8_t v_res_269_; lean_object* v_r_270_; 
v___y_302__boxed_268_ = lean_unbox_uint32(v___y_267_);
lean_dec(v___y_267_);
v_res_269_ = l_Lean_Markdown_InlineSource_ofLines___lam__0(v___y_302__boxed_268_);
v_r_270_ = lean_box(v_res_269_);
return v_r_270_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(lean_object* v_s_271_, lean_object* v_count_272_, size_t v_sz_273_, size_t v_i_274_, lean_object* v_bs_275_){
_start:
{
uint8_t v___x_276_; 
v___x_276_ = lean_usize_dec_lt(v_i_274_, v_sz_273_);
if (v___x_276_ == 0)
{
return v_bs_275_;
}
else
{
lean_object* v_v_277_; lean_object* v_startInclusive_278_; lean_object* v_endExclusive_279_; lean_object* v___x_280_; lean_object* v_bs_x27_281_; lean_object* v___y_283_; lean_object* v___x_288_; lean_object* v_start_289_; lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_307_; 
v_v_277_ = lean_array_uget(v_bs_275_, v_i_274_);
v_startInclusive_278_ = lean_ctor_get(v_v_277_, 0);
v_endExclusive_279_ = lean_ctor_get(v_v_277_, 1);
lean_inc(v_endExclusive_279_);
v___x_280_ = lean_unsigned_to_nat(0u);
v_bs_x27_281_ = lean_array_uset(v_bs_275_, v_i_274_, v___x_280_);
v___x_288_ = lean_usize_to_nat(v_i_274_);
lean_inc(v_startInclusive_278_);
v_start_289_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Data_Markdown_InlineSource_0__Lean_Markdown_InlineSource_skipSpaces_spec__0___redArg(v_s_271_, v_v_277_, v_startInclusive_278_);
v_isSharedCheck_307_ = !lean_is_exclusive(v_v_277_);
if (v_isSharedCheck_307_ == 0)
{
lean_object* v_unused_308_; lean_object* v_unused_309_; 
v_unused_308_ = lean_ctor_get(v_v_277_, 1);
lean_dec(v_unused_308_);
v_unused_309_ = lean_ctor_get(v_v_277_, 0);
lean_dec(v_unused_309_);
v___x_291_ = v_v_277_;
v_isShared_292_ = v_isSharedCheck_307_;
goto v_resetjp_290_;
}
else
{
lean_dec(v_v_277_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_307_;
goto v_resetjp_290_;
}
v___jp_282_:
{
size_t v___x_284_; size_t v___x_285_; lean_object* v___x_286_; 
v___x_284_ = ((size_t)1ULL);
v___x_285_ = lean_usize_add(v_i_274_, v___x_284_);
v___x_286_ = lean_array_uset(v_bs_x27_281_, v_i_274_, v___y_283_);
v_i_274_ = v___x_285_;
v_bs_275_ = v___x_286_;
goto _start;
}
v_resetjp_290_:
{
lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; 
v___x_293_ = lean_unsigned_to_nat(1u);
v___x_294_ = lean_nat_add(v___x_288_, v___x_293_);
lean_dec(v___x_288_);
v___x_295_ = lean_nat_dec_lt(v___x_294_, v_count_272_);
lean_dec(v___x_294_);
if (v___x_295_ == 0)
{
lean_object* v___x_296_; 
lean_del_object(v___x_291_);
v___x_296_ = l_Lean_Markdown_subsliceClamped___redArg(v_start_289_, v_endExclusive_279_);
v___y_283_ = v___x_296_;
goto v___jp_282_;
}
else
{
lean_object* v_startInclusive_297_; lean_object* v_endExclusive_298_; lean_object* v___x_299_; lean_object* v___x_301_; 
v_startInclusive_297_ = lean_ctor_get(v_s_271_, 1);
v_endExclusive_298_ = lean_ctor_get(v_s_271_, 2);
v___x_299_ = lean_nat_sub(v_endExclusive_298_, v_startInclusive_297_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 1, v___x_299_);
lean_ctor_set(v___x_291_, 0, v___x_280_);
v___x_301_ = v___x_291_;
goto v_reusejp_300_;
}
else
{
lean_object* v_reuseFailAlloc_306_; 
v_reuseFailAlloc_306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_306_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_306_, 1, v___x_299_);
v___x_301_ = v_reuseFailAlloc_306_;
goto v_reusejp_300_;
}
v_reusejp_300_:
{
lean_object* v___x_302_; 
v___x_302_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_271_, v___x_301_, v_endExclusive_279_);
lean_dec_ref(v___x_301_);
if (!lean_is_scalar(v___x_302_))
{
lean_object* v_val_304_; lean_object* v___x_305_; 
lean_dec(v_endExclusive_279_);
v_val_304_ = lean_ctor_get(v___x_302_, 0);
lean_inc(v_val_304_);
lean_dec_ref_known(v___x_302_, 1);
v___x_305_ = l_Lean_Markdown_subsliceClamped___redArg(v_start_289_, v_val_304_);
v___y_283_ = v___x_305_;
goto v___jp_282_;
}
else
{
lean_object* v___x_303_; 
v___x_303_ = l_Lean_Markdown_subsliceClamped___redArg(v_start_289_, v_endExclusive_279_);
v___y_283_ = v___x_303_;
goto v___jp_282_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg___boxed(lean_object* v_s_310_, lean_object* v_count_311_, lean_object* v_sz_312_, lean_object* v_i_313_, lean_object* v_bs_314_){
_start:
{
size_t v_sz_boxed_315_; size_t v_i_boxed_316_; lean_object* v_res_317_; 
v_sz_boxed_315_ = lean_unbox_usize(v_sz_312_);
lean_dec(v_sz_312_);
v_i_boxed_316_ = lean_unbox_usize(v_i_313_);
lean_dec(v_i_313_);
v_res_317_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(v_s_310_, v_count_311_, v_sz_boxed_315_, v_i_boxed_316_, v_bs_314_);
lean_dec(v_count_311_);
lean_dec_ref(v_s_310_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines(lean_object* v_s_319_, lean_object* v_lines_320_){
_start:
{
lean_object* v___f_321_; lean_object* v_count_322_; size_t v_sz_323_; size_t v___x_324_; lean_object* v_out_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v_lastIdx_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; 
v___f_321_ = ((lean_object*)(l_Lean_Markdown_InlineSource_ofLines___closed__0));
v_count_322_ = lean_array_get_size(v_lines_320_);
v_sz_323_ = lean_array_size(v_lines_320_);
v___x_324_ = ((size_t)0ULL);
v_out_325_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(v_s_319_, v_count_322_, v_sz_323_, v___x_324_, v_lines_320_);
v___x_326_ = lean_array_get_size(v_out_325_);
v___x_327_ = lean_unsigned_to_nat(1u);
v_lastIdx_328_ = lean_nat_sub(v___x_326_, v___x_327_);
v___x_329_ = lean_array_fget_borrowed(v_out_325_, v_lastIdx_328_);
lean_inc(v___x_329_);
v___x_330_ = l_Lean_Markdown_trimTrailing(v_s_319_, v___x_329_, v___f_321_);
v___x_331_ = lean_array_fset(v_out_325_, v_lastIdx_328_, v___x_330_);
lean_dec(v_lastIdx_328_);
return v___x_331_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_ofLines___boxed(lean_object* v_s_332_, lean_object* v_lines_333_){
_start:
{
lean_object* v_res_334_; 
v_res_334_ = l_Lean_Markdown_InlineSource_ofLines(v_s_332_, v_lines_333_);
lean_dec_ref(v_s_332_);
return v_res_334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0(lean_object* v_s_335_, lean_object* v_count_336_, lean_object* v_as_337_, size_t v_sz_338_, size_t v_i_339_, lean_object* v_bs_340_){
_start:
{
lean_object* v___x_341_; 
v___x_341_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___redArg(v_s_335_, v_count_336_, v_sz_338_, v_i_339_, v_bs_340_);
return v___x_341_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0___boxed(lean_object* v_s_342_, lean_object* v_count_343_, lean_object* v_as_344_, lean_object* v_sz_345_, lean_object* v_i_346_, lean_object* v_bs_347_){
_start:
{
size_t v_sz_boxed_348_; size_t v_i_boxed_349_; lean_object* v_res_350_; 
v_sz_boxed_348_ = lean_unbox_usize(v_sz_345_);
lean_dec(v_sz_345_);
v_i_boxed_349_ = lean_unbox_usize(v_i_346_);
lean_dec(v_i_346_);
v_res_350_ = l___private_Init_Data_Array_Basic_0__Array_mapFinIdxMUnsafe_map___at___00Lean_Markdown_InlineSource_ofLines_spec__0(v_s_342_, v_count_343_, v_as_344_, v_sz_boxed_348_, v_i_boxed_349_, v_bs_347_);
lean_dec_ref(v_as_344_);
lean_dec(v_count_343_);
lean_dec_ref(v_s_342_);
return v_res_350_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_instInhabited(lean_object* v_s_351_){
_start:
{
lean_object* v_startInclusive_352_; lean_object* v_endExclusive_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v_startInclusive_352_ = lean_ctor_get(v_s_351_, 1);
v_endExclusive_353_ = lean_ctor_get(v_s_351_, 2);
v___x_354_ = lean_nat_sub(v_endExclusive_353_, v_startInclusive_352_);
lean_inc(v___x_354_);
v___x_355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_355_, 0, v___x_354_);
lean_ctor_set(v___x_355_, 1, v___x_354_);
v___x_356_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_355_);
v___x_357_ = l_Lean_Markdown_InlineSource_ofLines(v_s_351_, v___x_356_);
return v___x_357_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_InlineSource_instInhabited___boxed(lean_object* v_s_358_){
_start:
{
lean_object* v_res_359_; 
v_res_359_ = l_Lean_Markdown_InlineSource_instInhabited(v_s_358_);
lean_dec_ref(v_s_358_);
return v_res_359_;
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
