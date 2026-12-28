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
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prev_x3f(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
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
lean_object* v_endExclusive_17_; uint8_t v___x_18_; 
v_endExclusive_17_ = lean_ctor_get(v_input_15_, 1);
v___x_18_ = lean_nat_dec_lt(v_p_16_, v_endExclusive_17_);
if (v___x_18_ == 0)
{
lean_object* v___x_19_; 
v___x_19_ = lean_box(0);
return v___x_19_;
}
else
{
lean_object* v_str_20_; lean_object* v_startInclusive_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v_q_24_; uint32_t v___x_25_; uint32_t v___x_26_; uint8_t v___x_27_; 
v_str_20_ = lean_ctor_get(v_s_14_, 0);
v_startInclusive_21_ = lean_ctor_get(v_s_14_, 1);
v___x_22_ = lean_nat_add(v_startInclusive_21_, v_p_16_);
v___x_23_ = lean_string_utf8_next_fast(v_str_20_, v___x_22_);
v_q_24_ = lean_nat_sub(v___x_23_, v_startInclusive_21_);
v___x_25_ = lean_string_utf8_get_fast(v_str_20_, v___x_22_);
lean_dec(v___x_22_);
v___x_26_ = 10;
v___x_27_ = lean_uint32_dec_eq(v___x_25_, v___x_26_);
if (v___x_27_ == 0)
{
uint32_t v___x_28_; uint8_t v___x_29_; 
v___x_28_ = 13;
v___x_29_ = lean_uint32_dec_eq(v___x_25_, v___x_28_);
if (v___x_29_ == 0)
{
lean_object* v___x_30_; 
lean_dec(v_q_24_);
v___x_30_ = lean_box(0);
return v___x_30_;
}
else
{
uint8_t v___x_31_; 
v___x_31_ = lean_nat_dec_lt(v_q_24_, v_endExclusive_17_);
if (v___x_31_ == 0)
{
lean_object* v___x_32_; 
v___x_32_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_32_, 0, v_q_24_);
return v___x_32_;
}
else
{
lean_object* v___x_33_; uint32_t v___x_34_; uint8_t v___x_35_; 
v___x_33_ = lean_nat_add(v_startInclusive_21_, v_q_24_);
v___x_34_ = lean_string_utf8_get_fast(v_str_20_, v___x_33_);
v___x_35_ = lean_uint32_dec_eq(v___x_34_, v___x_26_);
if (v___x_35_ == 0)
{
lean_object* v___x_36_; 
lean_dec(v___x_33_);
v___x_36_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_36_, 0, v_q_24_);
return v___x_36_;
}
else
{
lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
lean_dec(v_q_24_);
v___x_37_ = lean_string_utf8_next_fast(v_str_20_, v___x_33_);
lean_dec(v___x_33_);
v___x_38_ = lean_nat_sub(v___x_37_, v_startInclusive_21_);
v___x_39_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_39_, 0, v___x_38_);
return v___x_39_;
}
}
}
}
else
{
lean_object* v___x_40_; 
v___x_40_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_40_, 0, v_q_24_);
return v___x_40_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_parseLineEnding_x3f___boxed(lean_object* v_s_41_, lean_object* v_input_42_, lean_object* v_p_43_){
_start:
{
lean_object* v_res_44_; 
v_res_44_ = l_Lean_Markdown_parseLineEnding_x3f(v_s_41_, v_input_42_, v_p_43_);
lean_dec(v_p_43_);
lean_dec_ref(v_input_42_);
lean_dec_ref(v_s_41_);
return v_res_44_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(lean_object* v_text_45_, lean_object* v_s_46_, lean_object* v_p_47_, lean_object* v_a_48_){
_start:
{
lean_object* v_startInclusive_49_; uint8_t v___x_50_; 
v_startInclusive_49_ = lean_ctor_get(v_text_45_, 0);
v___x_50_ = lean_nat_dec_lt(v_startInclusive_49_, v_a_48_);
if (v___x_50_ == 0)
{
lean_dec_ref(v_p_47_);
return v_a_48_;
}
else
{
lean_object* v___x_51_; 
v___x_51_ = l_String_Slice_Pos_prev_x3f(v_s_46_, v_a_48_);
if (!lean_is_scalar(v___x_51_))
{
lean_object* v_val_52_; uint8_t v___x_53_; 
v_val_52_ = lean_ctor_get(v___x_51_, 0);
lean_inc(v_val_52_);
lean_dec_ref_known(v___x_51_, 1);
v___x_53_ = lean_nat_dec_le(v_startInclusive_49_, v_val_52_);
if (v___x_53_ == 0)
{
lean_dec(v_val_52_);
lean_dec_ref(v_p_47_);
return v_a_48_;
}
else
{
lean_object* v_str_54_; lean_object* v_startInclusive_55_; lean_object* v_endExclusive_56_; lean_object* v___x_57_; uint8_t v_decide_58_; 
v_str_54_ = lean_ctor_get(v_s_46_, 0);
v_startInclusive_55_ = lean_ctor_get(v_s_46_, 1);
v_endExclusive_56_ = lean_ctor_get(v_s_46_, 2);
v___x_57_ = lean_nat_sub(v_endExclusive_56_, v_startInclusive_55_);
v_decide_58_ = lean_nat_dec_eq(v_val_52_, v___x_57_);
lean_dec(v___x_57_);
if (v_decide_58_ == 0)
{
lean_object* v___x_59_; uint32_t v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; uint8_t v___x_63_; 
v___x_59_ = lean_nat_add(v_startInclusive_55_, v_val_52_);
v___x_60_ = lean_string_utf8_get_fast(v_str_54_, v___x_59_);
lean_dec(v___x_59_);
v___x_61_ = lean_box_uint32(v___x_60_);
lean_inc_ref(v_p_47_);
v___x_62_ = lean_apply_1(v_p_47_, v___x_61_);
v___x_63_ = lean_unbox(v___x_62_);
if (v___x_63_ == 0)
{
lean_dec(v_val_52_);
lean_dec_ref(v_p_47_);
return v_a_48_;
}
else
{
lean_dec(v_a_48_);
v_a_48_ = v_val_52_;
goto _start;
}
}
else
{
lean_dec(v_val_52_);
lean_dec_ref(v_p_47_);
return v_a_48_;
}
}
}
else
{
lean_dec_ref(v_p_47_);
return v_a_48_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg___boxed(lean_object* v_text_65_, lean_object* v_s_66_, lean_object* v_p_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(v_text_65_, v_s_66_, v_p_67_, v_a_68_);
lean_dec_ref(v_s_66_);
lean_dec_ref(v_text_65_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_trimTrailing(lean_object* v_s_70_, lean_object* v_text_71_, lean_object* v_p_72_){
_start:
{
lean_object* v_startInclusive_73_; lean_object* v_endExclusive_74_; lean_object* v___x_75_; lean_object* v___x_76_; 
v_startInclusive_73_ = lean_ctor_get(v_text_71_, 0);
lean_inc(v_startInclusive_73_);
v_endExclusive_74_ = lean_ctor_get(v_text_71_, 1);
lean_inc(v_endExclusive_74_);
v___x_75_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(v_text_71_, v_s_70_, v_p_72_, v_endExclusive_74_);
lean_dec_ref(v_text_71_);
v___x_76_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_73_, v___x_75_);
return v___x_76_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_trimTrailing___boxed(lean_object* v_s_77_, lean_object* v_text_78_, lean_object* v_p_79_){
_start:
{
lean_object* v_res_80_; 
v_res_80_ = l_Lean_Markdown_trimTrailing(v_s_77_, v_text_78_, v_p_79_);
lean_dec_ref(v_s_77_);
return v_res_80_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0(lean_object* v_text_81_, lean_object* v_s_82_, lean_object* v_p_83_, lean_object* v_inst_84_, lean_object* v_a_85_){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___redArg(v_text_81_, v_s_82_, v_p_83_, v_a_85_);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0___boxed(lean_object* v_text_87_, lean_object* v_s_88_, lean_object* v_p_89_, lean_object* v_inst_90_, lean_object* v_a_91_){
_start:
{
lean_object* v_res_92_; 
v_res_92_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Markdown_trimTrailing_spec__0(v_text_87_, v_s_88_, v_p_89_, v_inst_90_, v_a_91_);
lean_dec_ref(v_s_88_);
lean_dec_ref(v_text_87_);
return v_res_92_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton___redArg(lean_object* v_line_93_){
_start:
{
lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; 
v___x_94_ = lean_unsigned_to_nat(1u);
v___x_95_ = lean_mk_empty_array_with_capacity(v___x_94_);
v___x_96_ = lean_array_push(v___x_95_, v_line_93_);
return v___x_96_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton(lean_object* v_s_97_, lean_object* v_line_98_){
_start:
{
lean_object* v___x_99_; 
v___x_99_ = l_Lean_Markdown_Lines_singleton___redArg(v_line_98_);
return v___x_99_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_singleton___boxed(lean_object* v_s_100_, lean_object* v_line_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_Lean_Markdown_Lines_singleton(v_s_100_, v_line_101_);
lean_dec_ref(v_s_100_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push___redArg(lean_object* v_lines_103_, lean_object* v_line_104_){
_start:
{
lean_object* v___x_105_; 
v___x_105_ = lean_array_push(v_lines_103_, v_line_104_);
return v___x_105_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push(lean_object* v_s_106_, lean_object* v_lines_107_, lean_object* v_line_108_){
_start:
{
lean_object* v___x_109_; 
v___x_109_ = lean_array_push(v_lines_107_, v_line_108_);
return v___x_109_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_push___boxed(lean_object* v_s_110_, lean_object* v_lines_111_, lean_object* v_line_112_){
_start:
{
lean_object* v_res_113_; 
v_res_113_ = l_Lean_Markdown_Lines_push(v_s_110_, v_lines_111_, v_line_112_);
lean_dec_ref(v_s_110_);
return v_res_113_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___redArg(lean_object* v_lines_114_){
_start:
{
lean_object* v___x_115_; lean_object* v___x_116_; 
v___x_115_ = lean_unsigned_to_nat(0u);
v___x_116_ = lean_array_fget_borrowed(v_lines_114_, v___x_115_);
lean_inc(v___x_116_);
return v___x_116_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___redArg___boxed(lean_object* v_lines_117_){
_start:
{
lean_object* v_res_118_; 
v_res_118_ = l_Lean_Markdown_Lines_first___redArg(v_lines_117_);
lean_dec_ref(v_lines_117_);
return v_res_118_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first(lean_object* v_s_119_, lean_object* v_lines_120_){
_start:
{
lean_object* v___x_121_; 
v___x_121_ = l_Lean_Markdown_Lines_first___redArg(v_lines_120_);
return v___x_121_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_first___boxed(lean_object* v_s_122_, lean_object* v_lines_123_){
_start:
{
lean_object* v_res_124_; 
v_res_124_ = l_Lean_Markdown_Lines_first(v_s_122_, v_lines_123_);
lean_dec_ref(v_lines_123_);
lean_dec_ref(v_s_122_);
return v_res_124_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___redArg(lean_object* v_lines_125_){
_start:
{
lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; 
v___x_126_ = lean_array_get_size(v_lines_125_);
v___x_127_ = lean_unsigned_to_nat(1u);
v___x_128_ = lean_nat_sub(v___x_126_, v___x_127_);
v___x_129_ = lean_array_fget_borrowed(v_lines_125_, v___x_128_);
lean_dec(v___x_128_);
lean_inc(v___x_129_);
return v___x_129_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___redArg___boxed(lean_object* v_lines_130_){
_start:
{
lean_object* v_res_131_; 
v_res_131_ = l_Lean_Markdown_Lines_last___redArg(v_lines_130_);
lean_dec_ref(v_lines_130_);
return v_res_131_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last(lean_object* v_s_132_, lean_object* v_lines_133_){
_start:
{
lean_object* v___x_134_; 
v___x_134_ = l_Lean_Markdown_Lines_last___redArg(v_lines_133_);
return v___x_134_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_last___boxed(lean_object* v_s_135_, lean_object* v_lines_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_Lean_Markdown_Lines_last(v_s_135_, v_lines_136_);
lean_dec_ref(v_lines_136_);
lean_dec_ref(v_s_135_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(lean_object* v_s_138_, size_t v_sz_139_, size_t v_i_140_, lean_object* v_bs_141_){
_start:
{
uint8_t v___x_142_; 
v___x_142_ = lean_usize_dec_lt(v_i_140_, v_sz_139_);
if (v___x_142_ == 0)
{
return v_bs_141_;
}
else
{
lean_object* v_v_143_; lean_object* v_startInclusive_144_; lean_object* v_endExclusive_145_; lean_object* v_str_146_; lean_object* v_startInclusive_147_; lean_object* v___x_148_; lean_object* v_bs_x27_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; size_t v___x_153_; size_t v___x_154_; lean_object* v___x_155_; 
v_v_143_ = lean_array_uget_borrowed(v_bs_141_, v_i_140_);
v_startInclusive_144_ = lean_ctor_get(v_v_143_, 0);
lean_inc(v_startInclusive_144_);
v_endExclusive_145_ = lean_ctor_get(v_v_143_, 1);
lean_inc(v_endExclusive_145_);
v_str_146_ = lean_ctor_get(v_s_138_, 0);
v_startInclusive_147_ = lean_ctor_get(v_s_138_, 1);
v___x_148_ = lean_unsigned_to_nat(0u);
v_bs_x27_149_ = lean_array_uset(v_bs_141_, v_i_140_, v___x_148_);
v___x_150_ = lean_nat_add(v_startInclusive_147_, v_startInclusive_144_);
lean_dec(v_startInclusive_144_);
v___x_151_ = lean_nat_add(v_startInclusive_147_, v_endExclusive_145_);
lean_dec(v_endExclusive_145_);
v___x_152_ = lean_string_utf8_extract_fast(v_str_146_, v___x_150_, v___x_151_);
lean_dec(v___x_151_);
lean_dec(v___x_150_);
v___x_153_ = ((size_t)1ULL);
v___x_154_ = lean_usize_add(v_i_140_, v___x_153_);
v___x_155_ = lean_array_uset(v_bs_x27_149_, v_i_140_, v___x_152_);
v_i_140_ = v___x_154_;
v_bs_141_ = v___x_155_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0___boxed(lean_object* v_s_157_, lean_object* v_sz_158_, lean_object* v_i_159_, lean_object* v_bs_160_){
_start:
{
size_t v_sz_boxed_161_; size_t v_i_boxed_162_; lean_object* v_res_163_; 
v_sz_boxed_161_ = lean_unbox_usize(v_sz_158_);
lean_dec(v_sz_158_);
v_i_boxed_162_ = lean_unbox_usize(v_i_159_);
lean_dec(v_i_159_);
v_res_163_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(v_s_157_, v_sz_boxed_161_, v_i_boxed_162_, v_bs_160_);
lean_dec_ref(v_s_157_);
return v_res_163_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_copy(lean_object* v_s_164_, lean_object* v_lines_165_){
_start:
{
size_t v_sz_166_; size_t v___x_167_; lean_object* v___x_168_; 
v_sz_166_ = lean_array_size(v_lines_165_);
v___x_167_ = ((size_t)0ULL);
v___x_168_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Markdown_Lines_copy_spec__0(v_s_164_, v_sz_166_, v___x_167_, v_lines_165_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_copy___boxed(lean_object* v_s_169_, lean_object* v_lines_170_){
_start:
{
lean_object* v_res_171_; 
v_res_171_ = l_Lean_Markdown_Lines_copy(v_s_169_, v_lines_170_);
lean_dec_ref(v_s_169_);
return v_res_171_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_text(lean_object* v_s_172_, lean_object* v_lines_173_, lean_object* v_sep_174_){
_start:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_175_ = l_Lean_Markdown_Lines_copy(v_s_172_, v_lines_173_);
v___x_176_ = lean_array_to_list(v___x_175_);
v___x_177_ = l_String_intercalate(v_sep_174_, v___x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_text___boxed(lean_object* v_s_178_, lean_object* v_lines_179_, lean_object* v_sep_180_){
_start:
{
lean_object* v_res_181_; 
v_res_181_ = l_Lean_Markdown_Lines_text(v_s_178_, v_lines_179_, v_sep_180_);
lean_dec_ref(v_sep_180_);
lean_dec_ref(v_s_178_);
return v_res_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_instInhabited(lean_object* v_s_182_){
_start:
{
lean_object* v_startInclusive_183_; lean_object* v_endExclusive_184_; lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; 
v_startInclusive_183_ = lean_ctor_get(v_s_182_, 1);
v_endExclusive_184_ = lean_ctor_get(v_s_182_, 2);
v___x_185_ = lean_nat_sub(v_endExclusive_184_, v_startInclusive_183_);
lean_inc(v___x_185_);
v___x_186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_186_, 0, v___x_185_);
lean_ctor_set(v___x_186_, 1, v___x_185_);
v___x_187_ = l_Lean_Markdown_Lines_singleton___redArg(v___x_186_);
return v___x_187_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_instInhabited___boxed(lean_object* v_s_188_){
_start:
{
lean_object* v_res_189_; 
v_res_189_ = l_Lean_Markdown_Lines_instInhabited(v_s_188_);
lean_dec_ref(v_s_188_);
return v_res_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_span___redArg(lean_object* v_first_190_, lean_object* v_last_191_){
_start:
{
lean_object* v_startInclusive_192_; lean_object* v_endExclusive_193_; lean_object* v___x_194_; 
v_startInclusive_192_ = lean_ctor_get(v_first_190_, 0);
lean_inc(v_startInclusive_192_);
lean_dec_ref(v_first_190_);
v_endExclusive_193_ = lean_ctor_get(v_last_191_, 1);
lean_inc(v_endExclusive_193_);
lean_dec_ref(v_last_191_);
v___x_194_ = l_Lean_Markdown_subsliceClamped___redArg(v_startInclusive_192_, v_endExclusive_193_);
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_span(lean_object* v_s_195_, lean_object* v_first_196_, lean_object* v_last_197_){
_start:
{
lean_object* v___x_198_; 
v___x_198_ = l_Lean_Markdown_span___redArg(v_first_196_, v_last_197_);
return v___x_198_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_span___boxed(lean_object* v_s_199_, lean_object* v_first_200_, lean_object* v_last_201_){
_start:
{
lean_object* v_res_202_; 
v_res_202_ = l_Lean_Markdown_span(v_s_199_, v_first_200_, v_last_201_);
lean_dec_ref(v_s_199_);
return v_res_202_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___redArg(lean_object* v_lines_203_){
_start:
{
lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_204_ = l_Lean_Markdown_Lines_first___redArg(v_lines_203_);
v___x_205_ = l_Lean_Markdown_Lines_last___redArg(v_lines_203_);
v___x_206_ = l_Lean_Markdown_span___redArg(v___x_204_, v___x_205_);
return v___x_206_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___redArg___boxed(lean_object* v_lines_207_){
_start:
{
lean_object* v_res_208_; 
v_res_208_ = l_Lean_Markdown_Lines_extent___redArg(v_lines_207_);
lean_dec_ref(v_lines_207_);
return v_res_208_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent(lean_object* v_s_209_, lean_object* v_lines_210_){
_start:
{
lean_object* v___x_211_; 
v___x_211_ = l_Lean_Markdown_Lines_extent___redArg(v_lines_210_);
return v___x_211_;
}
}
LEAN_EXPORT lean_object* l_Lean_Markdown_Lines_extent___boxed(lean_object* v_s_212_, lean_object* v_lines_213_){
_start:
{
lean_object* v_res_214_; 
v_res_214_ = l_Lean_Markdown_Lines_extent(v_s_212_, v_lines_213_);
lean_dec_ref(v_lines_213_);
lean_dec_ref(v_s_212_);
return v_res_214_;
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
