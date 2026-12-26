// Lean compiler output
// Module: Lean.Data.Markdown.Lines
// Imports: public import Init.Data.String.Subslice public import Init.Data.String.Lemmas.Order import Init.Data.String.OrderInstances import Init.While public import Init.Data.String.FindPos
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_subsliceClamped(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_subsliceClamped___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseLineEnding_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_parseLineEnding_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_trimTrailing(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_trimTrailing___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_copy(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_copy___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_text(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_text___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_instInhabited(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_instInhabited___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_span___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_span(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_span___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Markdown_subsliceClamped___redArg(lean_object* v_a_1_, lean_object* v_b_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lean_nat_dec_le(v_a_1_, v_b_2_);
if (v___x_3_ == 0)
{
lean_object* v___x_4_; 
lean_dec(v_b_2_);
lean_inc(v_a_1_);
v___x_4_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4_, 0, v_a_1_);
lean_ctor_set(v___x_4_, 1, v_a_1_);
return v___x_4_;
}
else
{
lean_object* v___x_5_; 
v___x_5_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5_, 0, v_a_1_);
lean_ctor_set(v___x_5_, 1, v_b_2_);
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_subsliceClamped(lean_object* v_s_6_, lean_object* v_a_7_, lean_object* v_b_8_){
_start:
{
lean_object* v___x_9_; 
v___x_9_ = l_Lean_Markdown_subsliceClamped___redArg(v_a_7_, v_b_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_subsliceClamped___boxed(lean_object* v_s_10_, lean_object* v_a_11_, lean_object* v_b_12_){
_start:
{
lean_object* v_res_13_; 
v_res_13_ = l_Lean_Markdown_subsliceClamped(v_s_10_, v_a_11_, v_b_12_);
lean_dec_ref(v_s_10_);
return v_res_13_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseLineEnding_x3f(lean_object* v_s_14_, lean_object* v_input_15_, lean_object* v_p_16_){
_start:
{
lean_object* v_endExclusive_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v_endExclusive_17_ = lean_ctor_get(v_input_15_, 1);
v___x_18_ = lean_unsigned_to_nat(1u);
v___x_19_ = lean_nat_add(v_p_16_, v___x_18_);
v___x_20_ = lean_nat_dec_le(v___x_19_, v_endExclusive_17_);
lean_dec(v___x_19_);
if (v___x_20_ == 0)
{
lean_object* v___x_21_; 
v___x_21_ = lean_box(0);
return v___x_21_;
}
else
{
lean_object* v_str_22_; lean_object* v_startInclusive_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v_q_26_; uint32_t v___x_27_; uint32_t v___x_28_; uint8_t v___x_29_; 
v_str_22_ = lean_ctor_get(v_s_14_, 0);
v_startInclusive_23_ = lean_ctor_get(v_s_14_, 1);
v___x_24_ = lean_nat_add(v_startInclusive_23_, v_p_16_);
v___x_25_ = lean_string_utf8_next_fast(v_str_22_, v___x_24_);
v_q_26_ = lean_nat_sub(v___x_25_, v_startInclusive_23_);
v___x_27_ = lean_string_utf8_get_fast(v_str_22_, v___x_24_);
lean_dec(v___x_24_);
v___x_28_ = 10;
v___x_29_ = lean_uint32_dec_eq(v___x_27_, v___x_28_);
if (v___x_29_ == 0)
{
uint32_t v___x_30_; uint8_t v___x_31_; 
v___x_30_ = 13;
v___x_31_ = lean_uint32_dec_eq(v___x_27_, v___x_30_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; 
lean_dec(v_q_26_);
v___x_32_ = lean_box(0);
return v___x_32_;
}
else
{
lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_33_ = lean_nat_add(v_q_26_, v___x_18_);
v___x_34_ = lean_nat_dec_le(v___x_33_, v_endExclusive_17_);
lean_dec(v___x_33_);
if (v___x_34_ == 0)
{
lean_object* v___x_35_; 
v___x_35_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_35_, 0, v_q_26_);
return v___x_35_;
}
else
{
lean_object* v___x_36_; uint32_t v___x_37_; uint8_t v___x_38_; 
v___x_36_ = lean_nat_add(v_startInclusive_23_, v_q_26_);
v___x_37_ = lean_string_utf8_get_fast(v_str_22_, v___x_36_);
v___x_38_ = lean_uint32_dec_eq(v___x_37_, v___x_28_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; 
lean_dec(v___x_36_);
v___x_39_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_39_, 0, v_q_26_);
return v___x_39_;
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; 
lean_dec(v_q_26_);
v___x_40_ = lean_string_utf8_next_fast(v_str_22_, v___x_36_);
lean_dec(v___x_36_);
v___x_41_ = lean_nat_sub(v___x_40_, v_startInclusive_23_);
v___x_42_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_42_, 0, v___x_41_);
return v___x_42_;
}
}
}
}
else
{
lean_object* v___x_43_; 
v___x_43_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_43_, 0, v_q_26_);
return v___x_43_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseLineEnding_x3f___boxed(lean_object* v_s_44_, lean_object* v_input_45_, lean_object* v_p_46_){
_start:
{
lean_object* v_res_47_; 
v_res_47_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_44_, v_input_45_, v_p_46_);
lean_dec(v_p_46_);
lean_dec_ref(v_input_45_);
lean_dec_ref(v_s_44_);
return v_res_47_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(lean_object* v_text_48_, lean_object* v_s_49_, lean_object* v_p_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_startInclusive_52_; lean_object* v___x_53_; lean_object* v___x_54_; uint8_t v___x_55_; 
v_startInclusive_52_ = lean_ctor_get(v_text_48_, 0);
v___x_53_ = lean_unsigned_to_nat(1u);
v___x_54_ = lean_nat_add(v_startInclusive_52_, v___x_53_);
v___x_55_ = lean_nat_dec_le(v___x_54_, v_a_51_);
lean_dec(v___x_54_);
if (v___x_55_ == 0)
{
lean_dec_ref(v_p_50_);
return v_a_51_;
}
else
{
lean_object* v___x_56_; 
v___x_56_ = l_String_Slice_Pos_prev_x3f(v_s_49_, v_a_51_);
if (lean_obj_tag(v___x_56_) == 0)
{
lean_dec_ref(v_p_50_);
return v_a_51_;
}
else
{
lean_object* v_val_57_; uint8_t v___x_58_; 
v_val_57_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_val_57_);
lean_dec_ref_known(v___x_56_, 1);
v___x_58_ = lean_nat_dec_le(v_startInclusive_52_, v_val_57_);
if (v___x_58_ == 0)
{
lean_dec(v_val_57_);
lean_dec_ref(v_p_50_);
return v_a_51_;
}
else
{
lean_object* v_str_59_; lean_object* v_startInclusive_60_; lean_object* v_endExclusive_61_; lean_object* v___x_62_; uint8_t v_decide_63_; 
v_str_59_ = lean_ctor_get(v_s_49_, 0);
v_startInclusive_60_ = lean_ctor_get(v_s_49_, 1);
v_endExclusive_61_ = lean_ctor_get(v_s_49_, 2);
v___x_62_ = lean_nat_sub(v_endExclusive_61_, v_startInclusive_60_);
v_decide_63_ = lean_nat_dec_eq(v_val_57_, v___x_62_);
lean_dec(v___x_62_);
if (v_decide_63_ == 0)
{
lean_object* v___x_64_; uint32_t v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_64_ = lean_nat_add(v_startInclusive_60_, v_val_57_);
v___x_65_ = lean_string_utf8_get_fast(v_str_59_, v___x_64_);
lean_dec(v___x_64_);
v___x_66_ = lean_box_uint32(v___x_65_);
lean_inc_ref(v_p_50_);
v___x_67_ = lean_apply_1(v_p_50_, v___x_66_);
v___x_68_ = lean_unbox(v___x_67_);
if (v___x_68_ == 0)
{
lean_dec(v_val_57_);
lean_dec_ref(v_p_50_);
return v_a_51_;
}
else
{
lean_dec(v_a_51_);
v_a_51_ = v_val_57_;
goto _start;
}
}
else
{
lean_dec(v_val_57_);
lean_dec_ref(v_p_50_);
return v_a_51_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg___boxed(lean_object* v_text_70_, lean_object* v_s_71_, lean_object* v_p_72_, lean_object* v_a_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(v_text_70_, v_s_71_, v_p_72_, v_a_73_);
lean_dec_ref(v_s_71_);
lean_dec_ref(v_text_70_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_trimTrailing(lean_object* v_s_75_, lean_object* v_text_76_, lean_object* v_p_77_){
_start:
{
lean_object* v_startInclusive_78_; lean_object* v_endExclusive_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v_startInclusive_78_ = lean_ctor_get(v_text_76_, 0);
lean_inc(v_startInclusive_78_);
v_endExclusive_79_ = lean_ctor_get(v_text_76_, 1);
lean_inc(v_endExclusive_79_);
v___x_80_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(v_text_76_, v_s_75_, v_p_77_, v_endExclusive_79_);
lean_dec_ref(v_text_76_);
v___x_81_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_78_, v___x_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_trimTrailing___boxed(lean_object* v_s_82_, lean_object* v_text_83_, lean_object* v_p_84_){
_start:
{
lean_object* v_res_85_; 
v_res_85_ = l_Lean_Markdown_trimTrailing(v_s_82_, v_text_83_, v_p_84_);
lean_dec_ref(v_s_82_);
return v_res_85_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0(lean_object* v_text_86_, lean_object* v_s_87_, lean_object* v_p_88_, lean_object* v_inst_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___x_91_; 
v___x_91_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(v_text_86_, v_s_87_, v_p_88_, v_a_90_);
return v___x_91_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___boxed(lean_object* v_text_92_, lean_object* v_s_93_, lean_object* v_p_94_, lean_object* v_inst_95_, lean_object* v_a_96_){
_start:
{
lean_object* v_res_97_; 
v_res_97_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0(v_text_92_, v_s_93_, v_p_94_, v_inst_95_, v_a_96_);
lean_dec_ref(v_s_93_);
lean_dec_ref(v_text_92_);
return v_res_97_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object* v_line_98_){
_start:
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; 
v___x_99_ = lean_unsigned_to_nat(1u);
v___x_100_ = lean_mk_empty_array_with_capacity(v___x_99_);
v___x_101_ = lean_array_push(v___x_100_, v_line_98_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton(lean_object* v_s_102_, lean_object* v_line_103_){
_start:
{
lean_object* v___x_104_; 
v___x_104_ = l_Lean_Markdown_Lines_singleton___redArg(v_line_103_);
return v___x_104_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton___boxed(lean_object* v_s_105_, lean_object* v_line_106_){
_start:
{
lean_object* v_res_107_; 
v_res_107_ = l_Lean_Markdown_Lines_singleton(v_s_105_, v_line_106_);
lean_dec_ref(v_s_105_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push___redArg(lean_object* v_lines_108_, lean_object* v_line_109_){
_start:
{
lean_object* v___x_110_; 
v___x_110_ = lean_array_push(v_lines_108_, v_line_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push(lean_object* v_s_111_, lean_object* v_lines_112_, lean_object* v_line_113_){
_start:
{
lean_object* v___x_114_; 
v___x_114_ = lean_array_push(v_lines_112_, v_line_113_);
return v___x_114_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push___boxed(lean_object* v_s_115_, lean_object* v_lines_116_, lean_object* v_line_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Lean_Markdown_Lines_push(v_s_115_, v_lines_116_, v_line_117_);
lean_dec_ref(v_s_115_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___redArg(lean_object* v_lines_119_){
_start:
{
lean_object* v___x_120_; lean_object* v___x_121_; 
v___x_120_ = lean_unsigned_to_nat(0u);
v___x_121_ = lean_array_fget_borrowed(v_lines_119_, v___x_120_);
lean_inc(v___x_121_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___redArg___boxed(lean_object* v_lines_122_){
_start:
{
lean_object* v_res_123_; 
v_res_123_ = l_Lean_Markdown_Lines_first___redArg(v_lines_122_);
lean_dec_ref(v_lines_122_);
return v_res_123_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first(lean_object* v_s_124_, lean_object* v_lines_125_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = l_Lean_Markdown_Lines_first___redArg(v_lines_125_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___boxed(lean_object* v_s_127_, lean_object* v_lines_128_){
_start:
{
lean_object* v_res_129_; 
v_res_129_ = l_Lean_Markdown_Lines_first(v_s_127_, v_lines_128_);
lean_dec_ref(v_lines_128_);
lean_dec_ref(v_s_127_);
return v_res_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___redArg(lean_object* v_lines_130_){
_start:
{
lean_object* v___x_131_; lean_object* v___x_132_; lean_object* v___x_133_; lean_object* v___x_134_; 
v___x_131_ = lean_array_get_size(v_lines_130_);
v___x_132_ = lean_unsigned_to_nat(1u);
v___x_133_ = lean_nat_sub(v___x_131_, v___x_132_);
v___x_134_ = lean_array_fget_borrowed(v_lines_130_, v___x_133_);
lean_dec(v___x_133_);
lean_inc(v___x_134_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___redArg___boxed(lean_object* v_lines_135_){
_start:
{
lean_object* v_res_136_; 
v_res_136_ = l_Lean_Markdown_Lines_last___redArg(v_lines_135_);
lean_dec_ref(v_lines_135_);
return v_res_136_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last(lean_object* v_s_137_, lean_object* v_lines_138_){
_start:
{
lean_object* v___x_139_; 
v___x_139_ = l_Lean_Markdown_Lines_last___redArg(v_lines_138_);
return v___x_139_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___boxed(lean_object* v_s_140_, lean_object* v_lines_141_){
_start:
{
lean_object* v_res_142_; 
v_res_142_ = l_Lean_Markdown_Lines_last(v_s_140_, v_lines_141_);
lean_dec_ref(v_lines_141_);
lean_dec_ref(v_s_140_);
return v_res_142_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(lean_object* v_s_143_, size_t v_sz_144_, size_t v_i_145_, lean_object* v_bs_146_){
_start:
{
uint8_t v___x_147_; 
v___x_147_ = lean_usize_dec_lt(v_i_145_, v_sz_144_);
if (v___x_147_ == 0)
{
return v_bs_146_;
}
else
{
lean_object* v_v_148_; lean_object* v_startInclusive_149_; lean_object* v_endExclusive_150_; lean_object* v_str_151_; lean_object* v_startInclusive_152_; lean_object* v___x_153_; lean_object* v_bs_x27_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; size_t v___x_158_; size_t v___x_159_; lean_object* v___x_160_; 
v_v_148_ = lean_array_uget_borrowed(v_bs_146_, v_i_145_);
v_startInclusive_149_ = lean_ctor_get(v_v_148_, 0);
lean_inc(v_startInclusive_149_);
v_endExclusive_150_ = lean_ctor_get(v_v_148_, 1);
lean_inc(v_endExclusive_150_);
v_str_151_ = lean_ctor_get(v_s_143_, 0);
v_startInclusive_152_ = lean_ctor_get(v_s_143_, 1);
v___x_153_ = lean_unsigned_to_nat(0u);
v_bs_x27_154_ = lean_array_uset(v_bs_146_, v_i_145_, v___x_153_);
v___x_155_ = lean_nat_add(v_startInclusive_152_, v_startInclusive_149_);
lean_dec(v_startInclusive_149_);
v___x_156_ = lean_nat_add(v_startInclusive_152_, v_endExclusive_150_);
lean_dec(v_endExclusive_150_);
v___x_157_ = lean_string_utf8_extract_fast(v_str_151_, v___x_155_, v___x_156_);
lean_dec(v___x_156_);
lean_dec(v___x_155_);
v___x_158_ = ((size_t)1ULL);
v___x_159_ = lean_usize_add(v_i_145_, v___x_158_);
v___x_160_ = lean_array_uset(v_bs_x27_154_, v_i_145_, v___x_157_);
v_i_145_ = v___x_159_;
v_bs_146_ = v___x_160_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0___boxed(lean_object* v_s_162_, lean_object* v_sz_163_, lean_object* v_i_164_, lean_object* v_bs_165_){
_start:
{
size_t v_sz_boxed_166_; size_t v_i_boxed_167_; lean_object* v_res_168_; 
v_sz_boxed_166_ = lean_unbox_usize(v_sz_163_);
lean_dec(v_sz_163_);
v_i_boxed_167_ = lean_unbox_usize(v_i_164_);
lean_dec(v_i_164_);
v_res_168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(v_s_162_, v_sz_boxed_166_, v_i_boxed_167_, v_bs_165_);
lean_dec_ref(v_s_162_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_copy(lean_object* v_s_169_, lean_object* v_lines_170_){
_start:
{
size_t v_sz_171_; size_t v___x_172_; lean_object* v___x_173_; 
v_sz_171_ = lean_array_size(v_lines_170_);
v___x_172_ = ((size_t)0ULL);
v___x_173_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(v_s_169_, v_sz_171_, v___x_172_, v_lines_170_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_copy___boxed(lean_object* v_s_174_, lean_object* v_lines_175_){
_start:
{
lean_object* v_res_176_; 
v_res_176_ = l_Lean_Markdown_Lines_copy(v_s_174_, v_lines_175_);
lean_dec_ref(v_s_174_);
return v_res_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_text(lean_object* v_s_177_, lean_object* v_lines_178_, lean_object* v_sep_179_){
_start:
{
lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; 
v___x_180_ = l_Lean_Markdown_Lines_copy(v_s_177_, v_lines_178_);
v___x_181_ = lean_array_to_list(v___x_180_);
v___x_182_ = l_String_intercalate(v_sep_179_, v___x_181_);
return v___x_182_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_text___boxed(lean_object* v_s_183_, lean_object* v_lines_184_, lean_object* v_sep_185_){
_start:
{
lean_object* v_res_186_; 
v_res_186_ = l_Lean_Markdown_Lines_text(v_s_183_, v_lines_184_, v_sep_185_);
lean_dec_ref(v_sep_185_);
lean_dec_ref(v_s_183_);
return v_res_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_instInhabited(lean_object* v_s_187_){
_start:
{
lean_object* v_startInclusive_188_; lean_object* v_endExclusive_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; 
v_startInclusive_188_ = lean_ctor_get(v_s_187_, 1);
v_endExclusive_189_ = lean_ctor_get(v_s_187_, 2);
v___x_190_ = lean_nat_sub(v_endExclusive_189_, v_startInclusive_188_);
lean_inc(v___x_190_);
v___x_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_191_, 0, v___x_190_);
lean_ctor_set(v___x_191_, 1, v___x_190_);
v___x_192_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_instInhabited___boxed(lean_object* v_s_193_){
_start:
{
lean_object* v_res_194_; 
v_res_194_ = l_Lean_Markdown_Lines_instInhabited(v_s_193_);
lean_dec_ref(v_s_193_);
return v_res_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_span___redArg(lean_object* v_first_195_, lean_object* v_last_196_){
_start:
{
lean_object* v_startInclusive_197_; lean_object* v_endExclusive_198_; lean_object* v___x_199_; 
v_startInclusive_197_ = lean_ctor_get(v_first_195_, 0);
lean_inc(v_startInclusive_197_);
lean_dec_ref(v_first_195_);
v_endExclusive_198_ = lean_ctor_get(v_last_196_, 1);
lean_inc(v_endExclusive_198_);
lean_dec_ref(v_last_196_);
v___x_199_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_197_, v_endExclusive_198_);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_span(lean_object* v_s_200_, lean_object* v_first_201_, lean_object* v_last_202_){
_start:
{
lean_object* v___x_203_; 
v___x_203_ = l_Lean_Markdown_span___redArg(v_first_201_, v_last_202_);
return v___x_203_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_span___boxed(lean_object* v_s_204_, lean_object* v_first_205_, lean_object* v_last_206_){
_start:
{
lean_object* v_res_207_; 
v_res_207_ = l_Lean_Markdown_span(v_s_204_, v_first_205_, v_last_206_);
lean_dec_ref(v_s_204_);
return v_res_207_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___redArg(lean_object* v_lines_208_){
_start:
{
lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; 
v___x_209_ = l_Lean_Markdown_Lines_first___redArg(v_lines_208_);
v___x_210_ = l_Lean_Markdown_Lines_last___redArg(v_lines_208_);
v___x_211_ = l_Lean_Markdown_span___redArg(v___x_209_, v___x_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___redArg___boxed(lean_object* v_lines_212_){
_start:
{
lean_object* v_res_213_; 
v_res_213_ = l_Lean_Markdown_Lines_extent___redArg(v_lines_212_);
lean_dec_ref(v_lines_212_);
return v_res_213_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent(lean_object* v_s_214_, lean_object* v_lines_215_){
_start:
{
lean_object* v___x_216_; 
v___x_216_ = l_Lean_Markdown_Lines_extent___redArg(v_lines_215_);
return v___x_216_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___boxed(lean_object* v_s_217_, lean_object* v_lines_218_){
_start:
{
lean_object* v_res_219_; 
v_res_219_ = l_Lean_Markdown_Lines_extent(v_s_217_, v_lines_218_);
lean_dec_ref(v_lines_218_);
lean_dec_ref(v_s_217_);
return v_res_219_;
}
}
lean_object* runtime_initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* runtime_initialize_Init_While(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_FindPos(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Data_Markdown_Lines(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Data_Markdown_Lines(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Data_String_Subslice(uint8_t builtin);
lean_object* initialize_Init_Data_String_Lemmas_Order(uint8_t builtin);
lean_object* initialize_Init_Data_String_OrderInstances(uint8_t builtin);
lean_object* initialize_Init_While(uint8_t builtin);
lean_object* initialize_Init_Data_String_FindPos(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Data_Markdown_Lines(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Data_String_Subslice(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Lemmas_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_OrderInstances(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_While(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_FindPos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_Markdown_Lines(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Data_Markdown_Lines(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Data_Markdown_Lines(builtin);
}
#ifdef __cplusplus
}
#endif
