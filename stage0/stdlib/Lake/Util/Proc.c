// Lean compiler output
// Module: Lake.Util.Proc
// Imports: public import Lake.Util.Log import Init.Data.String.TakeDrop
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
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "PATH"};
static const lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__1_value;
static const lean_string_object l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__2_value;
static const lean_string_object l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__3 = (const lean_object*)&l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__3_value;
static const lean_string_object l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "PATH "};
static const lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__4 = (const lean_object*)&l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__4_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lake_mkCmdLog_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lake_mkCmdLog_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_mkCmdLog___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "> "};
static const lean_object* l_Lake_mkCmdLog___closed__0 = (const lean_object*)&l_Lake_mkCmdLog___closed__0_value;
static const lean_string_object l_Lake_mkCmdLog___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_mkCmdLog___closed__1 = (const lean_object*)&l_Lake_mkCmdLog___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_mkCmdLog(lean_object*);
static const lean_string_object l_Lake_logOutput___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stderr:\n"};
static const lean_object* l_Lake_logOutput___redArg___lam__0___closed__0 = (const lean_object*)&l_Lake_logOutput___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_logOutput___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logOutput___redArg___lam__1(lean_object*, lean_object*);
static const lean_string_object l_Lake_logOutput___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stdout:\n"};
static const lean_object* l_Lake_logOutput___redArg___closed__0 = (const lean_object*)&l_Lake_logOutput___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_logOutput___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_logOutput(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_rawProc___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "failed to execute '"};
static const lean_object* l_Lake_rawProc___lam__0___closed__0 = (const lean_object*)&l_Lake_rawProc___lam__0___closed__0_value;
static const lean_string_object l_Lake_rawProc___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "': "};
static const lean_object* l_Lake_rawProc___lam__0___closed__1 = (const lean_object*)&l_Lake_rawProc___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_rawProc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_rawProc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_rawProc(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_rawProc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___lam__0(uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___lam__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_proc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "external command '"};
static const lean_object* l_Lake_proc___closed__0 = (const lean_object*)&l_Lake_proc___closed__0_value;
static const lean_string_object l_Lake_proc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "' exited with code "};
static const lean_object* l_Lake_proc___closed__1 = (const lean_object*)&l_Lake_proc___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_proc(lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_proc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_captureProc_x27(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_captureProc_x27___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_captureProc(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_captureProc___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_captureProc_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_captureProc_x3f___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_testProc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 2, 2, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_testProc___closed__0 = (const lean_object*)&l_Lake_testProc___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_testProc(lean_object*);
LEAN_EXPORT lean_object* l_Lake_testProc___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0(lean_object* v_a_6_, lean_object* v_a_7_){
_start:
{
if (!lean_is_scalar(v_a_6_))
{
lean_object* v_head_9_; lean_object* v_tail_10_; lean_object* v___x_12_; uint8_t v_isShared_13_; uint8_t v_isSharedCheck_34_; 
v_head_9_ = lean_ctor_get(v_a_6_, 0);
v_tail_10_ = lean_ctor_get(v_a_6_, 1);
v_isSharedCheck_34_ = !lean_is_exclusive(v_a_6_);
if (v_isSharedCheck_34_ == 0)
{
v___x_12_ = v_a_6_;
v_isShared_13_ = v_isSharedCheck_34_;
goto v_resetjp_11_;
}
else
{
lean_inc(v_tail_10_);
lean_inc(v_head_9_);
lean_dec(v_a_6_);
v___x_12_ = lean_box(0);
v_isShared_13_ = v_isSharedCheck_34_;
goto v_resetjp_11_;
}
v_resetjp_11_:
{
lean_object* v___y_15_; lean_object* v_fst_20_; lean_object* v_snd_21_; lean_object* v___x_22_; uint8_t v___x_23_; 
v_fst_20_ = lean_ctor_get(v_head_9_, 0);
lean_inc(v_fst_20_);
v_snd_21_ = lean_ctor_get(v_head_9_, 1);
lean_inc(v_snd_21_);
lean_dec(v_head_9_);
v___x_22_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__0));
v___x_23_ = lean_string_dec_eq(v_fst_20_, v___x_22_);
if (v___x_23_ == 0)
{
lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___y_27_; 
v___x_24_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__1));
v___x_25_ = lean_string_append(v_fst_20_, v___x_24_);
if (!lean_is_scalar(v_snd_21_))
{
lean_object* v_val_32_; 
v_val_32_ = lean_ctor_get(v_snd_21_, 0);
lean_inc(v_val_32_);
lean_dec_ref_known(v_snd_21_, 1);
v___y_27_ = v_val_32_;
goto v___jp_26_;
}
else
{
lean_object* v___x_31_; 
v___x_31_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__3));
v___y_27_ = v___x_31_;
goto v___jp_26_;
}
v___jp_26_:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_28_ = lean_string_append(v___x_25_, v___y_27_);
lean_dec_ref(v___y_27_);
v___x_29_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__2));
v___x_30_ = lean_string_append(v___x_28_, v___x_29_);
v___y_15_ = v___x_30_;
goto v___jp_14_;
}
}
else
{
lean_object* v___x_33_; 
lean_dec(v_snd_21_);
lean_dec(v_fst_20_);
v___x_33_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__4));
v___y_15_ = v___x_33_;
goto v___jp_14_;
}
v___jp_14_:
{
lean_object* v___x_17_; 
if (v_isShared_13_ == 0)
{
lean_ctor_set(v___x_12_, 1, v_a_7_);
lean_ctor_set(v___x_12_, 0, v___y_15_);
v___x_17_ = v___x_12_;
goto v_reusejp_16_;
}
else
{
lean_object* v_reuseFailAlloc_19_; 
v_reuseFailAlloc_19_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_19_, 0, v___y_15_);
lean_ctor_set(v_reuseFailAlloc_19_, 1, v_a_7_);
v___x_17_ = v_reuseFailAlloc_19_;
goto v_reusejp_16_;
}
v_reusejp_16_:
{
v_a_6_ = v_tail_10_;
v_a_7_ = v___x_17_;
goto _start;
}
}
}
}
else
{
lean_object* v___x_8_; 
v___x_8_ = l_List_reverse___redArg(v_a_7_);
return v___x_8_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lake_mkCmdLog_spec__1(lean_object* v_x_35_, lean_object* v_x_36_){
_start:
{
if (!lean_is_scalar(v_x_36_))
{
lean_object* v_head_37_; lean_object* v_tail_38_; lean_object* v___x_39_; 
v_head_37_ = lean_ctor_get(v_x_36_, 0);
v_tail_38_ = lean_ctor_get(v_x_36_, 1);
v___x_39_ = lean_string_append(v_x_35_, v_head_37_);
v_x_35_ = v___x_39_;
v_x_36_ = v_tail_38_;
goto _start;
}
else
{
return v_x_35_;
}
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lake_mkCmdLog_spec__1___boxed(lean_object* v_x_41_, lean_object* v_x_42_){
_start:
{
lean_object* v_res_43_; 
v_res_43_ = l_List_foldl___at___00Lake_mkCmdLog_spec__1(v_x_41_, v_x_42_);
lean_dec(v_x_42_);
return v_res_43_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkCmdLog(lean_object* v_args_46_){
_start:
{
lean_object* v_cmd_47_; lean_object* v_args_48_; lean_object* v_cwd_49_; lean_object* v_env_50_; lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___x_54_; lean_object* v_envStr_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v_cmdStr_59_; lean_object* v___y_61_; 
v_cmd_47_ = lean_ctor_get(v_args_46_, 1);
lean_inc_ref(v_cmd_47_);
v_args_48_ = lean_ctor_get(v_args_46_, 2);
lean_inc_ref(v_args_48_);
v_cwd_49_ = lean_ctor_get(v_args_46_, 3);
lean_inc(v_cwd_49_);
v_env_50_ = lean_ctor_get(v_args_46_, 4);
lean_inc_ref(v_env_50_);
lean_dec_ref(v_args_46_);
v___x_51_ = lean_array_to_list(v_env_50_);
v___x_52_ = lean_box(0);
v___x_53_ = l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0(v___x_51_, v___x_52_);
v___x_54_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__3));
v_envStr_55_ = l_List_foldl___at___00Lake_mkCmdLog_spec__1(v___x_54_, v___x_53_);
lean_dec(v___x_53_);
v___x_56_ = ((lean_object*)(l_List_mapTR_loop___at___00Lake_mkCmdLog_spec__0___closed__2));
v___x_57_ = lean_array_to_list(v_args_48_);
v___x_58_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_58_, 0, v_cmd_47_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
v_cmdStr_59_ = l_String_intercalate(v___x_56_, v___x_58_);
if (!lean_is_scalar(v_cwd_49_))
{
lean_object* v_val_67_; 
v_val_67_ = lean_ctor_get(v_cwd_49_, 0);
lean_inc(v_val_67_);
lean_dec_ref_known(v_cwd_49_, 1);
v___y_61_ = v_val_67_;
goto v___jp_60_;
}
else
{
lean_object* v___x_66_; 
v___x_66_ = ((lean_object*)(l_Lake_mkCmdLog___closed__1));
v___y_61_ = v___x_66_;
goto v___jp_60_;
}
v___jp_60_:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; 
v___x_62_ = ((lean_object*)(l_Lake_mkCmdLog___closed__0));
v___x_63_ = lean_string_append(v___y_61_, v___x_62_);
v___x_64_ = lean_string_append(v___x_63_, v_envStr_55_);
lean_dec_ref(v_envStr_55_);
v___x_65_ = lean_string_append(v___x_64_, v_cmdStr_59_);
lean_dec_ref(v_cmdStr_59_);
return v___x_65_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logOutput___redArg___lam__0(lean_object* v_stderr_69_, lean_object* v_log_70_, lean_object* v_toPure_71_, lean_object* v_____r_72_){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; uint8_t v___x_75_; 
v___x_73_ = lean_string_utf8_byte_size(v_stderr_69_);
v___x_74_ = lean_unsigned_to_nat(0u);
v___x_75_ = lean_nat_dec_eq(v___x_73_, v___x_74_);
if (v___x_75_ == 0)
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
lean_dec(v_toPure_71_);
v___x_76_ = ((lean_object*)(l_Lake_logOutput___redArg___lam__0___closed__0));
v___x_77_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_77_, 0, v_stderr_69_);
lean_ctor_set(v___x_77_, 1, v___x_74_);
lean_ctor_set(v___x_77_, 2, v___x_73_);
v___x_78_ = l_String_Slice_trimAscii(v___x_77_);
v___x_79_ = l_String_Slice_toString(v___x_78_);
lean_dec_ref(v___x_78_);
v___x_80_ = lean_string_append(v___x_76_, v___x_79_);
lean_dec_ref(v___x_79_);
v___x_81_ = lean_apply_1(v_log_70_, v___x_80_);
return v___x_81_;
}
else
{
lean_object* v___x_82_; lean_object* v___x_83_; 
lean_dec(v_log_70_);
lean_dec_ref(v_stderr_69_);
v___x_82_ = lean_box(0);
v___x_83_ = lean_apply_2(v_toPure_71_, lean_box(0), v___x_82_);
return v___x_83_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logOutput___redArg___lam__1(lean_object* v___f_84_, lean_object* v_____r_85_){
_start:
{
lean_object* v___x_86_; 
v___x_86_ = lean_apply_1(v___f_84_, v_____r_85_);
return v___x_86_;
}
}
LEAN_EXPORT lean_object* l_Lake_logOutput___redArg(lean_object* v_inst_88_, lean_object* v_out_89_, lean_object* v_log_90_){
_start:
{
lean_object* v_toApplicative_91_; lean_object* v_toBind_92_; lean_object* v_toPure_93_; lean_object* v_stdout_94_; lean_object* v_stderr_95_; lean_object* v___f_96_; lean_object* v___x_97_; lean_object* v___x_98_; uint8_t v___x_99_; 
v_toApplicative_91_ = lean_ctor_get(v_inst_88_, 0);
lean_inc_ref(v_toApplicative_91_);
v_toBind_92_ = lean_ctor_get(v_inst_88_, 1);
lean_inc(v_toBind_92_);
lean_dec_ref(v_inst_88_);
v_toPure_93_ = lean_ctor_get(v_toApplicative_91_, 1);
lean_inc_n(v_toPure_93_, 2);
lean_dec_ref(v_toApplicative_91_);
v_stdout_94_ = lean_ctor_get(v_out_89_, 0);
lean_inc_ref(v_stdout_94_);
v_stderr_95_ = lean_ctor_get(v_out_89_, 1);
lean_inc_ref_n(v_stderr_95_, 2);
lean_dec_ref(v_out_89_);
lean_inc(v_log_90_);
v___f_96_ = lean_alloc_closure((void*)(l_Lake_logOutput___redArg___lam__0), 4, 3);
lean_closure_set(v___f_96_, 0, v_stderr_95_);
lean_closure_set(v___f_96_, 1, v_log_90_);
lean_closure_set(v___f_96_, 2, v_toPure_93_);
v___x_97_ = lean_string_utf8_byte_size(v_stdout_94_);
v___x_98_ = lean_unsigned_to_nat(0u);
v___x_99_ = lean_nat_dec_eq(v___x_97_, v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___f_100_; lean_object* v___x_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v___x_107_; 
lean_dec_ref(v_stderr_95_);
lean_dec(v_toPure_93_);
v___f_100_ = lean_alloc_closure((void*)(l_Lake_logOutput___redArg___lam__1), 2, 1);
lean_closure_set(v___f_100_, 0, v___f_96_);
v___x_101_ = ((lean_object*)(l_Lake_logOutput___redArg___closed__0));
v___x_102_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_102_, 0, v_stdout_94_);
lean_ctor_set(v___x_102_, 1, v___x_98_);
lean_ctor_set(v___x_102_, 2, v___x_97_);
v___x_103_ = l_String_Slice_trimAscii(v___x_102_);
v___x_104_ = l_String_Slice_toString(v___x_103_);
lean_dec_ref(v___x_103_);
v___x_105_ = lean_string_append(v___x_101_, v___x_104_);
lean_dec_ref(v___x_104_);
v___x_106_ = lean_apply_1(v_log_90_, v___x_105_);
v___x_107_ = lean_apply_4(v_toBind_92_, lean_box(0), lean_box(0), v___x_106_, v___f_100_);
return v___x_107_;
}
else
{
lean_object* v___x_108_; lean_object* v___x_109_; 
lean_dec_ref(v___f_96_);
lean_dec_ref(v_stdout_94_);
lean_dec(v_toBind_92_);
v___x_108_ = lean_box(0);
v___x_109_ = l_Lake_logOutput___redArg___lam__0(v_stderr_95_, v_log_90_, v_toPure_93_, v___x_108_);
return v___x_109_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_logOutput(lean_object* v_m_110_, lean_object* v_inst_111_, lean_object* v_out_112_, lean_object* v_log_113_){
_start:
{
lean_object* v_toApplicative_114_; lean_object* v_toBind_115_; lean_object* v_toPure_116_; lean_object* v_stdout_117_; lean_object* v_stderr_118_; lean_object* v___f_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint8_t v___x_122_; 
v_toApplicative_114_ = lean_ctor_get(v_inst_111_, 0);
lean_inc_ref(v_toApplicative_114_);
v_toBind_115_ = lean_ctor_get(v_inst_111_, 1);
lean_inc(v_toBind_115_);
lean_dec_ref(v_inst_111_);
v_toPure_116_ = lean_ctor_get(v_toApplicative_114_, 1);
lean_inc_n(v_toPure_116_, 2);
lean_dec_ref(v_toApplicative_114_);
v_stdout_117_ = lean_ctor_get(v_out_112_, 0);
lean_inc_ref(v_stdout_117_);
v_stderr_118_ = lean_ctor_get(v_out_112_, 1);
lean_inc_ref_n(v_stderr_118_, 2);
lean_dec_ref(v_out_112_);
lean_inc(v_log_113_);
v___f_119_ = lean_alloc_closure((void*)(l_Lake_logOutput___redArg___lam__0), 4, 3);
lean_closure_set(v___f_119_, 0, v_stderr_118_);
lean_closure_set(v___f_119_, 1, v_log_113_);
lean_closure_set(v___f_119_, 2, v_toPure_116_);
v___x_120_ = lean_string_utf8_byte_size(v_stdout_117_);
v___x_121_ = lean_unsigned_to_nat(0u);
v___x_122_ = lean_nat_dec_eq(v___x_120_, v___x_121_);
if (v___x_122_ == 0)
{
lean_object* v___f_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
lean_dec_ref(v_stderr_118_);
lean_dec(v_toPure_116_);
v___f_123_ = lean_alloc_closure((void*)(l_Lake_logOutput___redArg___lam__1), 2, 1);
lean_closure_set(v___f_123_, 0, v___f_119_);
v___x_124_ = ((lean_object*)(l_Lake_logOutput___redArg___closed__0));
v___x_125_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_125_, 0, v_stdout_117_);
lean_ctor_set(v___x_125_, 1, v___x_121_);
lean_ctor_set(v___x_125_, 2, v___x_120_);
v___x_126_ = l_String_Slice_trimAscii(v___x_125_);
v___x_127_ = l_String_Slice_toString(v___x_126_);
lean_dec_ref(v___x_126_);
v___x_128_ = lean_string_append(v___x_124_, v___x_127_);
lean_dec_ref(v___x_127_);
v___x_129_ = lean_apply_1(v_log_113_, v___x_128_);
v___x_130_ = lean_apply_4(v_toBind_115_, lean_box(0), lean_box(0), v___x_129_, v___f_123_);
return v___x_130_;
}
else
{
lean_object* v___x_131_; lean_object* v___x_132_; 
lean_dec_ref(v___f_119_);
lean_dec_ref(v_stdout_117_);
lean_dec(v_toBind_115_);
v___x_131_ = lean_box(0);
v___x_132_ = l_Lake_logOutput___redArg___lam__0(v_stderr_118_, v_log_113_, v_toPure_116_, v___x_131_);
return v___x_132_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_rawProc___lam__0(lean_object* v_args_135_, lean_object* v_input_x3f_136_, lean_object* v_____r_137_, lean_object* v___y_138_){
_start:
{
lean_object* v___y_140_; uint8_t v___y_141_; 
lean_inc_ref(v_args_135_);
{
struct lean_results_1 _res = l_IO_Process_output(v_args_135_, v_input_x3f_136_);
v___y_140_ = _res.v0;
v___y_141_ = _res.v1;
}
if (v___y_141_ == 0)
{
lean_object* v___x_142_; 
lean_dec_ref(v_args_135_);
v___x_142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_142_, 0, v___y_140_);
lean_ctor_set(v___x_142_, 1, v___y_138_);
return v___x_142_;
}
else
{
lean_object* v_cmd_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; 
v_cmd_143_ = lean_ctor_get(v_args_135_, 1);
lean_inc_ref(v_cmd_143_);
lean_dec_ref(v_args_135_);
v___x_144_ = ((lean_object*)(l_Lake_rawProc___lam__0___closed__0));
v___x_145_ = lean_string_append(v___x_144_, v_cmd_143_);
lean_dec_ref(v_cmd_143_);
v___x_146_ = ((lean_object*)(l_Lake_rawProc___lam__0___closed__1));
v___x_147_ = lean_string_append(v___x_145_, v___x_146_);
v___x_148_ = lean_io_error_to_string(v___y_140_);
v___x_149_ = lean_string_append(v___x_147_, v___x_148_);
lean_dec_ref(v___x_148_);
v___x_150_ = 3;
v___x_151_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_151_, 0, v___x_149_);
lean_ctor_set_uint8(v___x_151_, sizeof(void*)*1, v___x_150_);
v___x_152_ = lean_array_get_size(v___y_138_);
v___x_153_ = lean_array_push(v___y_138_, v___x_151_);
v___x_154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_154_, 0, v___x_152_);
lean_ctor_set(v___x_154_, 1, v___x_153_);
return v___x_154_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_rawProc___lam__0___boxed(lean_object* v_args_155_, lean_object* v_input_x3f_156_, lean_object* v_____r_157_, lean_object* v___y_158_, lean_object* v___y_159_){
_start:
{
lean_object* v_res_160_; 
v_res_160_ = l_Lake_rawProc___lam__0(v_args_155_, v_input_x3f_156_, v_____r_157_, v___y_158_);
return v_res_160_;
}
}
LEAN_EXPORT lean_object* l_Lake_rawProc(lean_object* v_args_161_, uint8_t v_quiet_162_, lean_object* v_input_x3f_163_, lean_object* v_a_164_){
_start:
{
lean_object* v___x_166_; lean_object* v___y_168_; 
v___x_166_ = lean_array_get_size(v_a_164_);
if (v_quiet_162_ == 0)
{
lean_object* v___x_178_; uint8_t v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; 
lean_inc_ref(v_args_161_);
v___x_178_ = l_Lake_mkCmdLog(v_args_161_);
v___x_179_ = 0;
v___x_180_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_180_, 0, v___x_178_);
lean_ctor_set_uint8(v___x_180_, sizeof(void*)*1, v___x_179_);
v___x_181_ = lean_box(0);
v___x_182_ = lean_array_push(v_a_164_, v___x_180_);
v___x_183_ = l_Lake_rawProc___lam__0(v_args_161_, v_input_x3f_163_, v___x_181_, v___x_182_);
v___y_168_ = v___x_183_;
goto v___jp_167_;
}
else
{
lean_object* v___x_184_; lean_object* v___x_185_; 
v___x_184_ = lean_box(0);
v___x_185_ = l_Lake_rawProc___lam__0(v_args_161_, v_input_x3f_163_, v___x_184_, v_a_164_);
v___y_168_ = v___x_185_;
goto v___jp_167_;
}
v___jp_167_:
{
if (lean_ptr_tag(v___y_168_) == 0)
{
return v___y_168_;
}
else
{
lean_object* v_a_169_; lean_object* v___x_171_; uint8_t v_isShared_172_; uint8_t v_isSharedCheck_176_; 
v_a_169_ = lean_ctor_get(v___y_168_, 1);
v_isSharedCheck_176_ = !lean_is_exclusive(v___y_168_);
if (v_isSharedCheck_176_ == 0)
{
lean_object* v_unused_177_; 
v_unused_177_ = lean_ctor_get(v___y_168_, 0);
lean_dec(v_unused_177_);
v___x_171_ = v___y_168_;
v_isShared_172_ = v_isSharedCheck_176_;
goto v_resetjp_170_;
}
else
{
lean_inc(v_a_169_);
lean_dec(v___y_168_);
v___x_171_ = lean_box(0);
v_isShared_172_ = v_isSharedCheck_176_;
goto v_resetjp_170_;
}
v_resetjp_170_:
{
lean_object* v___x_174_; 
if (v_isShared_172_ == 0)
{
lean_ctor_set(v___x_171_, 0, v___x_166_);
v___x_174_ = v___x_171_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_175_; 
v_reuseFailAlloc_175_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_175_, 0, v___x_166_);
lean_ctor_set(v_reuseFailAlloc_175_, 1, v_a_169_);
v___x_174_ = v_reuseFailAlloc_175_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
return v___x_174_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_rawProc___boxed(lean_object* v_args_186_, lean_object* v_quiet_187_, lean_object* v_input_x3f_188_, lean_object* v_a_189_, lean_object* v_a_190_){
_start:
{
uint8_t v_quiet_boxed_191_; lean_object* v_res_192_; 
v_quiet_boxed_191_ = lean_unbox(v_quiet_187_);
v_res_192_ = l_Lake_rawProc(v_args_186_, v_quiet_boxed_191_, v_input_x3f_188_, v_a_189_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_Lake_proc___lam__0(uint8_t v_quiet_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
if (v_quiet_193_ == 0)
{
uint8_t v___x_197_; lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_197_ = 1;
v___x_198_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_198_, 0, v___y_194_);
lean_ctor_set_uint8(v___x_198_, sizeof(void*)*1, v___x_197_);
v___x_199_ = lean_box(0);
v___x_200_ = lean_array_push(v___y_195_, v___x_198_);
v___x_201_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_201_, 0, v___x_199_);
lean_ctor_set(v___x_201_, 1, v___x_200_);
return v___x_201_;
}
else
{
uint8_t v___x_202_; lean_object* v___x_203_; lean_object* v___x_204_; lean_object* v___x_205_; lean_object* v___x_206_; 
v___x_202_ = 0;
v___x_203_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_203_, 0, v___y_194_);
lean_ctor_set_uint8(v___x_203_, sizeof(void*)*1, v___x_202_);
v___x_204_ = lean_box(0);
v___x_205_ = lean_array_push(v___y_195_, v___x_203_);
v___x_206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_206_, 0, v___x_204_);
lean_ctor_set(v___x_206_, 1, v___x_205_);
return v___x_206_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_proc___lam__0___boxed(lean_object* v_quiet_207_, lean_object* v___y_208_, lean_object* v___y_209_, lean_object* v___y_210_){
_start:
{
uint8_t v_quiet_boxed_211_; lean_object* v_res_212_; 
v_quiet_boxed_211_ = lean_unbox(v_quiet_207_);
v_res_212_ = l_Lake_proc___lam__0(v_quiet_boxed_211_, v___y_208_, v___y_209_);
return v_res_212_;
}
}
LEAN_EXPORT lean_object* l_Lake_proc___lam__1(lean_object* v_stderr_213_, lean_object* v_____r_214_, lean_object* v___y_215_){
_start:
{
lean_object* v___x_217_; lean_object* v___x_218_; uint8_t v___x_219_; 
v___x_217_ = lean_string_utf8_byte_size(v_stderr_213_);
v___x_218_ = lean_unsigned_to_nat(0u);
v___x_219_ = lean_nat_dec_eq(v___x_217_, v___x_218_);
if (v___x_219_ == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; uint8_t v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_220_ = ((lean_object*)(l_Lake_logOutput___redArg___lam__0___closed__0));
v___x_221_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_221_, 0, v_stderr_213_);
lean_ctor_set(v___x_221_, 1, v___x_218_);
lean_ctor_set(v___x_221_, 2, v___x_217_);
v___x_222_ = l_String_Slice_trimAscii(v___x_221_);
v___x_223_ = l_String_Slice_toString(v___x_222_);
lean_dec_ref(v___x_222_);
v___x_224_ = lean_string_append(v___x_220_, v___x_223_);
lean_dec_ref(v___x_223_);
v___x_225_ = 1;
v___x_226_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_226_, 0, v___x_224_);
lean_ctor_set_uint8(v___x_226_, sizeof(void*)*1, v___x_225_);
v___x_227_ = lean_box(0);
v___x_228_ = lean_array_push(v___y_215_, v___x_226_);
v___x_229_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_229_, 0, v___x_227_);
lean_ctor_set(v___x_229_, 1, v___x_228_);
return v___x_229_;
}
else
{
lean_object* v___x_230_; lean_object* v___x_231_; 
lean_dec_ref(v_stderr_213_);
v___x_230_ = lean_box(0);
v___x_231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_231_, 0, v___x_230_);
lean_ctor_set(v___x_231_, 1, v___y_215_);
return v___x_231_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_proc___lam__1___boxed(lean_object* v_stderr_232_, lean_object* v_____r_233_, lean_object* v___y_234_, lean_object* v___y_235_){
_start:
{
lean_object* v_res_236_; 
v_res_236_ = l_Lake_proc___lam__1(v_stderr_232_, v_____r_233_, v___y_234_);
return v_res_236_;
}
}
LEAN_EXPORT lean_object* l_Lake_proc___lam__2(lean_object* v_stderr_237_, lean_object* v___y_238_, lean_object* v_____r_239_, lean_object* v___y_240_){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; uint8_t v___x_244_; 
v___x_242_ = lean_string_utf8_byte_size(v_stderr_237_);
v___x_243_ = lean_unsigned_to_nat(0u);
v___x_244_ = lean_nat_dec_eq(v___x_242_, v___x_243_);
if (v___x_244_ == 0)
{
lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; 
v___x_245_ = ((lean_object*)(l_Lake_logOutput___redArg___lam__0___closed__0));
v___x_246_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_246_, 0, v_stderr_237_);
lean_ctor_set(v___x_246_, 1, v___x_243_);
lean_ctor_set(v___x_246_, 2, v___x_242_);
v___x_247_ = l_String_Slice_trimAscii(v___x_246_);
v___x_248_ = l_String_Slice_toString(v___x_247_);
lean_dec_ref(v___x_247_);
v___x_249_ = lean_string_append(v___x_245_, v___x_248_);
lean_dec_ref(v___x_248_);
v___x_250_ = lean_apply_3(v___y_238_, v___x_249_, v___y_240_, lean_box(0));
return v___x_250_;
}
else
{
lean_object* v___x_251_; lean_object* v___x_252_; 
lean_dec_ref(v___y_238_);
lean_dec_ref(v_stderr_237_);
v___x_251_ = lean_box(0);
v___x_252_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_252_, 0, v___x_251_);
lean_ctor_set(v___x_252_, 1, v___y_240_);
return v___x_252_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_proc___lam__2___boxed(lean_object* v_stderr_253_, lean_object* v___y_254_, lean_object* v_____r_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v_res_258_; 
v_res_258_ = l_Lake_proc___lam__2(v_stderr_253_, v___y_254_, v_____r_255_, v___y_256_);
return v_res_258_;
}
}
LEAN_EXPORT lean_object* l_Lake_proc(lean_object* v_args_261_, uint8_t v_quiet_262_, lean_object* v_input_x3f_263_, lean_object* v_a_264_){
_start:
{
lean_object* v___x_266_; lean_object* v___y_267_; lean_object* v___x_268_; lean_object* v_a_270_; lean_object* v___y_273_; lean_object* v___x_275_; uint8_t v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___y_279_; uint8_t v___y_280_; 
v___x_266_ = lean_box(v_quiet_262_);
v___y_267_ = lean_alloc_closure((void*)(l_Lake_proc___lam__0___boxed), 4, 1);
lean_closure_set(v___y_267_, 0, v___x_266_);
v___x_268_ = lean_array_get_size(v_a_264_);
lean_inc_ref_n(v_args_261_, 2);
v___x_275_ = l_Lake_mkCmdLog(v_args_261_);
v___x_276_ = 0;
v___x_277_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_277_, 0, v___x_275_);
lean_ctor_set_uint8(v___x_277_, sizeof(void*)*1, v___x_276_);
v___x_278_ = lean_array_push(v_a_264_, v___x_277_);
{
struct lean_results_1 _res = l_IO_Process_output(v_args_261_, v_input_x3f_263_);
v___y_279_ = _res.v0;
v___y_280_ = _res.v1;
}
if (v___y_280_ == 0)
{
uint32_t v_exitCode_281_; lean_object* v_stdout_282_; lean_object* v_stderr_283_; lean_object* v___y_285_; uint32_t v___x_299_; uint8_t v___x_300_; 
v_exitCode_281_ = lean_ctor_get_uint32(v___y_279_, sizeof(void*)*2);
v_stdout_282_ = lean_ctor_get(v___y_279_, 0);
lean_inc_ref(v_stdout_282_);
v_stderr_283_ = lean_ctor_get(v___y_279_, 1);
lean_inc_ref(v_stderr_283_);
lean_dec(v___y_279_);
v___x_299_ = 0;
v___x_300_ = lean_uint32_dec_eq(v_exitCode_281_, v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; 
lean_dec_ref(v___y_267_);
v___x_301_ = lean_string_utf8_byte_size(v_stdout_282_);
v___x_302_ = lean_unsigned_to_nat(0u);
v___x_303_ = lean_nat_dec_eq(v___x_301_, v___x_302_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; 
v___x_304_ = ((lean_object*)(l_Lake_logOutput___redArg___closed__0));
v___x_305_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_305_, 0, v_stdout_282_);
lean_ctor_set(v___x_305_, 1, v___x_302_);
lean_ctor_set(v___x_305_, 2, v___x_301_);
v___x_306_ = l_String_Slice_trimAscii(v___x_305_);
v___x_307_ = l_String_Slice_toString(v___x_306_);
lean_dec_ref(v___x_306_);
v___x_308_ = lean_string_append(v___x_304_, v___x_307_);
lean_dec_ref(v___x_307_);
v___x_309_ = 1;
v___x_310_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_310_, 0, v___x_308_);
lean_ctor_set_uint8(v___x_310_, sizeof(void*)*1, v___x_309_);
v___x_311_ = lean_box(0);
v___x_312_ = lean_array_push(v___x_278_, v___x_310_);
v___x_313_ = l_Lake_proc___lam__1(v_stderr_283_, v___x_311_, v___x_312_);
v___y_285_ = v___x_313_;
goto v___jp_284_;
}
else
{
lean_object* v___x_314_; lean_object* v___x_315_; 
lean_dec_ref(v_stdout_282_);
v___x_314_ = lean_box(0);
v___x_315_ = l_Lake_proc___lam__1(v_stderr_283_, v___x_314_, v___x_278_);
v___y_285_ = v___x_315_;
goto v___jp_284_;
}
}
else
{
lean_object* v___x_316_; lean_object* v___x_317_; uint8_t v___x_318_; 
lean_dec_ref(v_args_261_);
v___x_316_ = lean_string_utf8_byte_size(v_stdout_282_);
v___x_317_ = lean_unsigned_to_nat(0u);
v___x_318_ = lean_nat_dec_eq(v___x_316_, v___x_317_);
if (v___x_318_ == 0)
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v_a_325_; lean_object* v_a_326_; lean_object* v___x_327_; 
v___x_319_ = ((lean_object*)(l_Lake_logOutput___redArg___closed__0));
v___x_320_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_320_, 0, v_stdout_282_);
lean_ctor_set(v___x_320_, 1, v___x_317_);
lean_ctor_set(v___x_320_, 2, v___x_316_);
v___x_321_ = l_String_Slice_trimAscii(v___x_320_);
v___x_322_ = l_String_Slice_toString(v___x_321_);
lean_dec_ref(v___x_321_);
v___x_323_ = lean_string_append(v___x_319_, v___x_322_);
lean_dec_ref(v___x_322_);
v___x_324_ = l_Lake_proc___lam__0(v_quiet_262_, v___x_323_, v___x_278_);
v_a_325_ = lean_ctor_get(v___x_324_, 0);
lean_inc(v_a_325_);
v_a_326_ = lean_ctor_get(v___x_324_, 1);
lean_inc(v_a_326_);
lean_dec_ref(v___x_324_);
v___x_327_ = l_Lake_proc___lam__2(v_stderr_283_, v___y_267_, v_a_325_, v_a_326_);
v___y_273_ = v___x_327_;
goto v___jp_272_;
}
else
{
lean_object* v___x_328_; lean_object* v___x_329_; 
lean_dec_ref(v_stdout_282_);
v___x_328_ = lean_box(0);
v___x_329_ = l_Lake_proc___lam__2(v_stderr_283_, v___y_267_, v___x_328_, v___x_278_);
v___y_273_ = v___x_329_;
goto v___jp_272_;
}
}
v___jp_284_:
{
if (lean_ptr_tag(v___y_285_) == 0)
{
lean_object* v_a_286_; lean_object* v_cmd_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; uint8_t v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v_a_286_ = lean_ctor_get(v___y_285_, 1);
lean_inc(v_a_286_);
lean_dec_ref_known(v___y_285_, 2);
v_cmd_287_ = lean_ctor_get(v_args_261_, 1);
lean_inc_ref(v_cmd_287_);
lean_dec_ref(v_args_261_);
v___x_288_ = ((lean_object*)(l_Lake_proc___closed__0));
v___x_289_ = lean_string_append(v___x_288_, v_cmd_287_);
lean_dec_ref(v_cmd_287_);
v___x_290_ = ((lean_object*)(l_Lake_proc___closed__1));
v___x_291_ = lean_string_append(v___x_289_, v___x_290_);
v___x_292_ = lean_uint32_to_nat(v_exitCode_281_);
v___x_293_ = l_Nat_reprFast(v___x_292_);
lean_dec(v___x_292_);
v___x_294_ = lean_string_append(v___x_291_, v___x_293_);
lean_dec_ref(v___x_293_);
v___x_295_ = 3;
v___x_296_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_296_, 0, v___x_294_);
lean_ctor_set_uint8(v___x_296_, sizeof(void*)*1, v___x_295_);
v___x_297_ = lean_array_push(v_a_286_, v___x_296_);
v_a_270_ = v___x_297_;
goto v___jp_269_;
}
else
{
lean_object* v_a_298_; 
lean_dec_ref(v_args_261_);
v_a_298_ = lean_ctor_get(v___y_285_, 1);
lean_inc(v_a_298_);
lean_dec_ref_known(v___y_285_, 2);
v_a_270_ = v_a_298_;
goto v___jp_269_;
}
}
}
else
{
lean_object* v_cmd_330_; lean_object* v___x_331_; lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; lean_object* v___x_338_; lean_object* v___x_339_; 
lean_dec_ref(v___y_267_);
v_cmd_330_ = lean_ctor_get(v_args_261_, 1);
lean_inc_ref(v_cmd_330_);
lean_dec_ref(v_args_261_);
v___x_331_ = ((lean_object*)(l_Lake_rawProc___lam__0___closed__0));
v___x_332_ = lean_string_append(v___x_331_, v_cmd_330_);
lean_dec_ref(v_cmd_330_);
v___x_333_ = ((lean_object*)(l_Lake_rawProc___lam__0___closed__1));
v___x_334_ = lean_string_append(v___x_332_, v___x_333_);
v___x_335_ = lean_io_error_to_string(v___y_279_);
v___x_336_ = lean_string_append(v___x_334_, v___x_335_);
lean_dec_ref(v___x_335_);
v___x_337_ = 3;
v___x_338_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_338_, 0, v___x_336_);
lean_ctor_set_uint8(v___x_338_, sizeof(void*)*1, v___x_337_);
v___x_339_ = lean_array_push(v___x_278_, v___x_338_);
v_a_270_ = v___x_339_;
goto v___jp_269_;
}
v___jp_269_:
{
lean_object* v___x_271_; 
v___x_271_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_271_, 0, v___x_268_);
lean_ctor_set(v___x_271_, 1, v_a_270_);
return v___x_271_;
}
v___jp_272_:
{
if (lean_ptr_tag(v___y_273_) == 0)
{
return v___y_273_;
}
else
{
lean_object* v_a_274_; 
v_a_274_ = lean_ctor_get(v___y_273_, 1);
lean_inc(v_a_274_);
lean_dec_ref_known(v___y_273_, 2);
v_a_270_ = v_a_274_;
goto v___jp_269_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_proc___boxed(lean_object* v_args_340_, lean_object* v_quiet_341_, lean_object* v_input_x3f_342_, lean_object* v_a_343_, lean_object* v_a_344_){
_start:
{
uint8_t v_quiet_boxed_345_; lean_object* v_res_346_; 
v_quiet_boxed_345_ = lean_unbox(v_quiet_341_);
v_res_346_ = l_Lake_proc(v_args_340_, v_quiet_boxed_345_, v_input_x3f_342_, v_a_343_);
return v_res_346_;
}
}
LEAN_EXPORT lean_object* l_Lake_captureProc_x27(lean_object* v_args_347_, lean_object* v_a_348_){
_start:
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v_a_353_; lean_object* v___y_355_; uint8_t v___y_356_; 
v___x_350_ = lean_box(0);
v___x_351_ = lean_array_get_size(v_a_348_);
lean_inc_ref(v_args_347_);
{
struct lean_results_1 _res = l_IO_Process_output(v_args_347_, v___x_350_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
uint32_t v_exitCode_357_; lean_object* v_stdout_358_; lean_object* v_stderr_359_; lean_object* v___y_361_; uint32_t v___x_375_; uint8_t v___x_376_; 
v_exitCode_357_ = lean_ctor_get_uint32(v___y_355_, sizeof(void*)*2);
v_stdout_358_ = lean_ctor_get(v___y_355_, 0);
v_stderr_359_ = lean_ctor_get(v___y_355_, 1);
v___x_375_ = 0;
v___x_376_ = lean_uint32_dec_eq(v_exitCode_357_, v___x_375_);
if (v___x_376_ == 0)
{
lean_object* v___x_377_; uint8_t v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; uint8_t v___x_383_; 
lean_inc_ref(v_stderr_359_);
lean_inc_ref(v_stdout_358_);
lean_dec(v___y_355_);
lean_inc_ref(v_args_347_);
v___x_377_ = l_Lake_mkCmdLog(v_args_347_);
v___x_378_ = 0;
v___x_379_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_379_, 0, v___x_377_);
lean_ctor_set_uint8(v___x_379_, sizeof(void*)*1, v___x_378_);
v___x_380_ = lean_array_push(v_a_348_, v___x_379_);
v___x_381_ = lean_string_utf8_byte_size(v_stdout_358_);
v___x_382_ = lean_unsigned_to_nat(0u);
v___x_383_ = lean_nat_dec_eq(v___x_381_, v___x_382_);
if (v___x_383_ == 0)
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_384_ = ((lean_object*)(l_Lake_logOutput___redArg___closed__0));
v___x_385_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_385_, 0, v_stdout_358_);
lean_ctor_set(v___x_385_, 1, v___x_382_);
lean_ctor_set(v___x_385_, 2, v___x_381_);
v___x_386_ = l_String_Slice_trimAscii(v___x_385_);
v___x_387_ = l_String_Slice_toString(v___x_386_);
lean_dec_ref(v___x_386_);
v___x_388_ = lean_string_append(v___x_384_, v___x_387_);
lean_dec_ref(v___x_387_);
v___x_389_ = 1;
v___x_390_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_390_, 0, v___x_388_);
lean_ctor_set_uint8(v___x_390_, sizeof(void*)*1, v___x_389_);
v___x_391_ = lean_box(0);
v___x_392_ = lean_array_push(v___x_380_, v___x_390_);
v___x_393_ = l_Lake_proc___lam__1(v_stderr_359_, v___x_391_, v___x_392_);
v___y_361_ = v___x_393_;
goto v___jp_360_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; 
lean_dec_ref(v_stdout_358_);
v___x_394_ = lean_box(0);
v___x_395_ = l_Lake_proc___lam__1(v_stderr_359_, v___x_394_, v___x_380_);
v___y_361_ = v___x_395_;
goto v___jp_360_;
}
}
else
{
lean_object* v___x_396_; 
lean_dec_ref(v_args_347_);
v___x_396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_396_, 0, v___y_355_);
lean_ctor_set(v___x_396_, 1, v_a_348_);
return v___x_396_;
}
v___jp_360_:
{
if (lean_ptr_tag(v___y_361_) == 0)
{
lean_object* v_a_362_; lean_object* v_cmd_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; 
v_a_362_ = lean_ctor_get(v___y_361_, 1);
lean_inc(v_a_362_);
lean_dec_ref_known(v___y_361_, 2);
v_cmd_363_ = lean_ctor_get(v_args_347_, 1);
lean_inc_ref(v_cmd_363_);
lean_dec_ref(v_args_347_);
v___x_364_ = ((lean_object*)(l_Lake_proc___closed__0));
v___x_365_ = lean_string_append(v___x_364_, v_cmd_363_);
lean_dec_ref(v_cmd_363_);
v___x_366_ = ((lean_object*)(l_Lake_proc___closed__1));
v___x_367_ = lean_string_append(v___x_365_, v___x_366_);
v___x_368_ = lean_uint32_to_nat(v_exitCode_357_);
v___x_369_ = l_Nat_reprFast(v___x_368_);
lean_dec(v___x_368_);
v___x_370_ = lean_string_append(v___x_367_, v___x_369_);
lean_dec_ref(v___x_369_);
v___x_371_ = 3;
v___x_372_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_372_, 0, v___x_370_);
lean_ctor_set_uint8(v___x_372_, sizeof(void*)*1, v___x_371_);
v___x_373_ = lean_array_push(v_a_362_, v___x_372_);
v_a_353_ = v___x_373_;
goto v___jp_352_;
}
else
{
lean_object* v_a_374_; 
lean_dec_ref(v_args_347_);
v_a_374_ = lean_ctor_get(v___y_361_, 1);
lean_inc(v_a_374_);
lean_dec_ref_known(v___y_361_, 2);
v_a_353_ = v_a_374_;
goto v___jp_352_;
}
}
}
else
{
lean_object* v_cmd_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; uint8_t v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v_cmd_397_ = lean_ctor_get(v_args_347_, 1);
lean_inc_ref(v_cmd_397_);
lean_dec_ref(v_args_347_);
v___x_398_ = ((lean_object*)(l_Lake_rawProc___lam__0___closed__0));
v___x_399_ = lean_string_append(v___x_398_, v_cmd_397_);
lean_dec_ref(v_cmd_397_);
v___x_400_ = ((lean_object*)(l_Lake_rawProc___lam__0___closed__1));
v___x_401_ = lean_string_append(v___x_399_, v___x_400_);
v___x_402_ = lean_io_error_to_string(v___y_355_);
v___x_403_ = lean_string_append(v___x_401_, v___x_402_);
lean_dec_ref(v___x_402_);
v___x_404_ = 3;
v___x_405_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_405_, 0, v___x_403_);
lean_ctor_set_uint8(v___x_405_, sizeof(void*)*1, v___x_404_);
v___x_406_ = lean_array_push(v_a_348_, v___x_405_);
v___x_407_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_351_);
lean_ctor_set(v___x_407_, 1, v___x_406_);
return v___x_407_;
}
v___jp_352_:
{
lean_object* v___x_354_; 
v___x_354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_354_, 0, v___x_351_);
lean_ctor_set(v___x_354_, 1, v_a_353_);
return v___x_354_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_captureProc_x27___boxed(lean_object* v_args_408_, lean_object* v_a_409_, lean_object* v_a_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = l_Lake_captureProc_x27(v_args_408_, v_a_409_);
return v_res_411_;
}
}
LEAN_EXPORT lean_object* l_Lake_captureProc(lean_object* v_args_412_, lean_object* v_a_413_){
_start:
{
lean_object* v___x_415_; 
v___x_415_ = l_Lake_captureProc_x27(v_args_412_, v_a_413_);
if (lean_ptr_tag(v___x_415_) == 0)
{
lean_object* v_a_416_; lean_object* v_a_417_; lean_object* v___x_419_; uint8_t v_isShared_420_; uint8_t v_isSharedCheck_433_; 
v_a_416_ = lean_ctor_get(v___x_415_, 0);
v_a_417_ = lean_ctor_get(v___x_415_, 1);
v_isSharedCheck_433_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_433_ == 0)
{
v___x_419_ = v___x_415_;
v_isShared_420_ = v_isSharedCheck_433_;
goto v_resetjp_418_;
}
else
{
lean_inc(v_a_417_);
lean_inc(v_a_416_);
lean_dec(v___x_415_);
v___x_419_ = lean_box(0);
v_isShared_420_ = v_isSharedCheck_433_;
goto v_resetjp_418_;
}
v_resetjp_418_:
{
lean_object* v_stdout_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v_str_426_; lean_object* v_startInclusive_427_; lean_object* v_endExclusive_428_; lean_object* v___x_429_; lean_object* v___x_431_; 
v_stdout_421_ = lean_ctor_get(v_a_416_, 0);
lean_inc_ref(v_stdout_421_);
lean_dec(v_a_416_);
v___x_422_ = lean_unsigned_to_nat(0u);
v___x_423_ = lean_string_utf8_byte_size(v_stdout_421_);
v___x_424_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_424_, 0, v_stdout_421_);
lean_ctor_set(v___x_424_, 1, v___x_422_);
lean_ctor_set(v___x_424_, 2, v___x_423_);
v___x_425_ = l_String_Slice_trimAscii(v___x_424_);
v_str_426_ = lean_ctor_get(v___x_425_, 0);
lean_inc_ref(v_str_426_);
v_startInclusive_427_ = lean_ctor_get(v___x_425_, 1);
lean_inc(v_startInclusive_427_);
v_endExclusive_428_ = lean_ctor_get(v___x_425_, 2);
lean_inc(v_endExclusive_428_);
lean_dec_ref(v___x_425_);
v___x_429_ = lean_string_utf8_extract_fast(v_str_426_, v_startInclusive_427_, v_endExclusive_428_);
lean_dec(v_endExclusive_428_);
lean_dec(v_startInclusive_427_);
lean_dec_ref(v_str_426_);
if (v_isShared_420_ == 0)
{
lean_ctor_set(v___x_419_, 0, v___x_429_);
v___x_431_ = v___x_419_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_432_; 
v_reuseFailAlloc_432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_432_, 0, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_432_, 1, v_a_417_);
v___x_431_ = v_reuseFailAlloc_432_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
return v___x_431_;
}
}
}
else
{
lean_object* v_a_434_; lean_object* v_a_435_; lean_object* v___x_437_; uint8_t v_isShared_438_; uint8_t v_isSharedCheck_442_; 
v_a_434_ = lean_ctor_get(v___x_415_, 0);
v_a_435_ = lean_ctor_get(v___x_415_, 1);
v_isSharedCheck_442_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_442_ == 0)
{
v___x_437_ = v___x_415_;
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
else
{
lean_inc(v_a_435_);
lean_inc(v_a_434_);
lean_dec(v___x_415_);
v___x_437_ = lean_box(0);
v_isShared_438_ = v_isSharedCheck_442_;
goto v_resetjp_436_;
}
v_resetjp_436_:
{
lean_object* v___x_440_; 
if (v_isShared_438_ == 0)
{
v___x_440_ = v___x_437_;
goto v_reusejp_439_;
}
else
{
lean_object* v_reuseFailAlloc_441_; 
v_reuseFailAlloc_441_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_441_, 0, v_a_434_);
lean_ctor_set(v_reuseFailAlloc_441_, 1, v_a_435_);
v___x_440_ = v_reuseFailAlloc_441_;
goto v_reusejp_439_;
}
v_reusejp_439_:
{
return v___x_440_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_captureProc___boxed(lean_object* v_args_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
v_res_446_ = l_Lake_captureProc(v_args_443_, v_a_444_);
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l_Lake_captureProc_x3f(lean_object* v_args_447_){
_start:
{
lean_object* v___x_449_; lean_object* v___y_450_; uint8_t v___y_451_; 
v___x_449_ = lean_box(0);
{
struct lean_results_1 _res = l_IO_Process_output(v_args_447_, v___x_449_);
v___y_450_ = _res.v0;
v___y_451_ = _res.v1;
}
if (v___y_451_ == 0)
{
uint32_t v_exitCode_452_; lean_object* v_stdout_453_; uint32_t v___x_454_; uint8_t v___x_455_; 
v_exitCode_452_ = lean_ctor_get_uint32(v___y_450_, sizeof(void*)*2);
v_stdout_453_ = lean_ctor_get(v___y_450_, 0);
lean_inc_ref(v_stdout_453_);
lean_dec(v___y_450_);
v___x_454_ = 0;
v___x_455_ = lean_uint32_dec_eq(v_exitCode_452_, v___x_454_);
if (v___x_455_ == 0)
{
lean_dec_ref(v_stdout_453_);
return v___x_449_;
}
else
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; lean_object* v_str_460_; lean_object* v_startInclusive_461_; lean_object* v_endExclusive_462_; lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_456_ = lean_unsigned_to_nat(0u);
v___x_457_ = lean_string_utf8_byte_size(v_stdout_453_);
v___x_458_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_458_, 0, v_stdout_453_);
lean_ctor_set(v___x_458_, 1, v___x_456_);
lean_ctor_set(v___x_458_, 2, v___x_457_);
v___x_459_ = l_String_Slice_trimAscii(v___x_458_);
v_str_460_ = lean_ctor_get(v___x_459_, 0);
lean_inc_ref(v_str_460_);
v_startInclusive_461_ = lean_ctor_get(v___x_459_, 1);
lean_inc(v_startInclusive_461_);
v_endExclusive_462_ = lean_ctor_get(v___x_459_, 2);
lean_inc(v_endExclusive_462_);
lean_dec_ref(v___x_459_);
v___x_463_ = lean_string_utf8_extract_fast(v_str_460_, v_startInclusive_461_, v_endExclusive_462_);
lean_dec(v_endExclusive_462_);
lean_dec(v_startInclusive_461_);
lean_dec_ref(v_str_460_);
v___x_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_464_, 0, v___x_463_);
return v___x_464_;
}
}
else
{
lean_dec(v___y_450_);
return v___x_449_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_captureProc_x3f___boxed(lean_object* v_args_465_, lean_object* v_a_466_){
_start:
{
lean_object* v_res_467_; 
v_res_467_ = l_Lake_captureProc_x3f(v_args_465_);
return v_res_467_;
}
}
LEAN_EXPORT uint8_t l_Lake_testProc(lean_object* v_args_470_){
_start:
{
lean_object* v___x_474_; lean_object* v_cmd_475_; lean_object* v_args_476_; lean_object* v_cwd_477_; lean_object* v_env_478_; uint8_t v_inheritEnv_479_; uint8_t v_setsid_480_; lean_object* v___x_482_; uint8_t v_isShared_483_; uint8_t v_isSharedCheck_494_; 
v___x_474_ = ((lean_object*)(l_Lake_testProc___closed__0));
v_cmd_475_ = lean_ctor_get(v_args_470_, 1);
v_args_476_ = lean_ctor_get(v_args_470_, 2);
v_cwd_477_ = lean_ctor_get(v_args_470_, 3);
v_env_478_ = lean_ctor_get(v_args_470_, 4);
v_inheritEnv_479_ = lean_ctor_get_uint8(v_args_470_, sizeof(void*)*5);
v_setsid_480_ = lean_ctor_get_uint8(v_args_470_, sizeof(void*)*5 + 1);
v_isSharedCheck_494_ = !lean_is_exclusive(v_args_470_);
if (v_isSharedCheck_494_ == 0)
{
lean_object* v_unused_495_; 
v_unused_495_ = lean_ctor_get(v_args_470_, 0);
lean_dec(v_unused_495_);
v___x_482_ = v_args_470_;
v_isShared_483_ = v_isSharedCheck_494_;
goto v_resetjp_481_;
}
else
{
lean_inc(v_env_478_);
lean_inc(v_cwd_477_);
lean_inc(v_args_476_);
lean_inc(v_cmd_475_);
lean_dec(v_args_470_);
v___x_482_ = lean_box(0);
v_isShared_483_ = v_isSharedCheck_494_;
goto v_resetjp_481_;
}
v___jp_472_:
{
uint8_t v___x_473_; 
v___x_473_ = 0;
return v___x_473_;
}
v_resetjp_481_:
{
lean_object* v___x_485_; 
if (v_isShared_483_ == 0)
{
lean_ctor_set(v___x_482_, 0, v___x_474_);
v___x_485_ = v___x_482_;
goto v_reusejp_484_;
}
else
{
lean_object* v_reuseFailAlloc_493_; 
v_reuseFailAlloc_493_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_reuseFailAlloc_493_, 0, v___x_474_);
lean_ctor_set(v_reuseFailAlloc_493_, 1, v_cmd_475_);
lean_ctor_set(v_reuseFailAlloc_493_, 2, v_args_476_);
lean_ctor_set(v_reuseFailAlloc_493_, 3, v_cwd_477_);
lean_ctor_set(v_reuseFailAlloc_493_, 4, v_env_478_);
lean_ctor_set_uint8(v_reuseFailAlloc_493_, sizeof(void*)*5, v_inheritEnv_479_);
lean_ctor_set_uint8(v_reuseFailAlloc_493_, sizeof(void*)*5 + 1, v_setsid_480_);
v___x_485_ = v_reuseFailAlloc_493_;
goto v_reusejp_484_;
}
v_reusejp_484_:
{
lean_object* v___x_486_; 
v___x_486_ = lean_io_process_spawn(v___x_485_);
if (lean_ptr_tag(v___x_486_) == 0)
{
lean_object* v_a_487_; lean_object* v___y_488_; uint8_t v___y_489_; 
v_a_487_ = lean_ctor_get(v___x_486_, 0);
lean_inc(v_a_487_);
lean_dec_ref_known(v___x_486_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_474_, v_a_487_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
lean_dec(v_a_487_);
if (v___y_489_ == 0)
{
uint32_t v___x_490_; uint32_t v___x_491_; uint8_t v___x_492_; 
v___x_490_ = 0;
v___x_491_ = lean_unbox_uint32(v___y_488_);
lean_dec(v___y_488_);
v___x_492_ = lean_uint32_dec_eq(v___x_491_, v___x_490_);
return v___x_492_;
}
else
{
lean_dec(v___y_488_);
goto v___jp_472_;
}
}
else
{
lean_dec_ref_known(v___x_486_, 1);
goto v___jp_472_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_testProc___boxed(lean_object* v_args_496_, lean_object* v_a_497_){
_start:
{
uint8_t v_res_498_; lean_object* v_r_499_; 
v_res_498_ = l_Lake_testProc(v_args_496_);
v_r_499_ = lean_box(v_res_498_);
return v_r_499_;
}
}
lean_object* runtime_initialize_Lake_Util_Log(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Util_Proc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Util_Proc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Util_Log(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Util_Proc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Util_Proc(builtin);
}
#ifdef __cplusplus
}
#endif
