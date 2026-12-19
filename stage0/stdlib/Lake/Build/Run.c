// Lean compiler output
// Module: Lake.Build.Run
// Imports: public import Lake.Config.Workspace import Lake.Config.Monad import Lake.Build.Job.Monad import Lake.Build.Index import Init.Omega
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
lean_object* l_Lake_OutStream_get(lean_object*);
uint8_t l_Lake_AnsiMode_isEnabled(lean_object*, uint8_t);
uint8_t l_Lake_BuildConfig_showProgress(lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_String_quote(lean_object*);
extern lean_object* l_Std_Format_defWidth;
lean_object* l_Std_Format_pretty(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___redArg(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lake_logToStream(lean_object*, lean_object*, uint8_t, uint8_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_io_exit(uint8_t, uint32_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_CacheMap_writeFile(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* l_Std_Mutex_new___redArg(lean_object*);
lean_object* l___private_Lake_Build_Index_0__Lake_recFetchWithIndex___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Job_async___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_io_basemutex_lock(lean_object*);
lean_object* lean_io_basemutex_unlock(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Fin_add(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Bool_decEq___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t lean_io_get_task_state(lean_object*);
lean_object* l_Lake_Ansi_chalk(lean_object*, lean_object*);
lean_object* l_Lake_LogLevel_ansiColor(uint8_t);
lean_object* lean_nat_div(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
uint32_t l_Lake_LogLevel_icon(uint8_t);
lean_object* l_Lake_JobAction_verb(uint8_t, uint8_t);
uint8_t l_Lake_instOrdJobAction_ord(uint8_t, uint8_t);
uint8_t l_Lake_instOrdLogLevel_ord(uint8_t, uint8_t);
uint8_t lean_strict_and(uint8_t, uint8_t);
uint8_t l_Lake_Log_maxLv(lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
uint32_t lean_uint32_of_nat(lean_object*);
lean_object* l_IO_sleep(uint32_t);
lean_object* l_IO_CancelToken_set(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* l_Lake_computeTextFileHash(lean_object*);
lean_object* lean_io_metadata(lean_object*);
lean_object* l_Lake_BuildTrace_mix(lean_object*, lean_object*);
lean_object* l_Lake_Env_leanGithash(lean_object*);
extern uint64_t l_Lake_Hash_nil;
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
extern lean_object* l_Lean_versionStringCore;
lean_object* lean_nat_to_int(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern uint8_t l_System_Platform_isOSX;
lean_object* lean_io_getenv(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* lean_io_wait(lean_object*);
lean_object* l_IO_CancelToken_new();
extern lean_object* l_Lake_defaultMaxRevs;
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorContext_logger___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorContext_logger___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorContext_logger(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Ansi_resetLine___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "\033[2K\r"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Ansi_resetLine___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Ansi_resetLine___closed__0_value;
LEAN_EXPORT const lean_object* l___private_Lake_Build_Run_0__Lake_Ansi_resetLine = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Ansi_resetLine___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_flush(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_flush___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__0;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lake.Build.Run"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__1_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "_private.Lake.Build.Run.0.Lake.print!"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__2 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__2_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__3 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__3_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__4 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__4_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__4_value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__5 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__5_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lake"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__6 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__6_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__5_value),((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__6_value),LEAN_SCALAR_PTR_LITERAL(91, 223, 152, 205, 91, 21, 95, 180)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__7 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__7_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Build"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__8 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__8_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__7_value),((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__8_value),LEAN_SCALAR_PTR_LITERAL(2, 137, 78, 165, 26, 100, 189, 141)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__9 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__9_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Run"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__10 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__10_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__9_value),((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__10_value),LEAN_SCALAR_PTR_LITERAL(54, 210, 138, 215, 143, 190, 184, 44)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__11 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__11_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__11_value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(223, 16, 116, 91, 164, 49, 31, 222)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__12 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__12_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__12_value),((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__6_value),LEAN_SCALAR_PTR_LITERAL(227, 129, 2, 182, 107, 115, 87, 113)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__13 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__13_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "print!"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__14 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__14_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__13_value),((lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__14_value),LEAN_SCALAR_PTR_LITERAL(171, 56, 2, 158, 131, 186, 32, 163)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__15 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__15_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_print_x21___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__16;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_print_x21___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__17;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " failed: "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__18 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__18_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__19;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_print_x21___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "] "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___closed__20 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_print_x21___closed__20_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_print_x21(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_print(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_print___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_flush(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_flush___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0___boxed(lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__0;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ["};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__2_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__3_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Running "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__4 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__4_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " (+ "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__5 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__5_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " more)"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__6 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__6_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ms"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__0_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__1_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "s"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__2 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg(lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__0_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__1_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__2 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__2_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "32"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__3 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__3_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "33"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__4 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__4_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " ("};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__5 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__5_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__6 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__6_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " (Optional)"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__7 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__7_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Canceled"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__8 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0_value),((lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0_value)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_sleep(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_sleep___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_loop(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_main(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_main___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_Build_Run_0__Lake_MonitorResult_isOk(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorResult_isOk___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkMonitorContext(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkMonitorContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJobs_x27(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJobs_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_monitorJobs(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_monitorJobs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint32_t l_Lake_noBuildCode;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "Tracked package not found. (This is likely a bug in Lake.)\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__1;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__2;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3;
static const lean_closure_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Bool_decEq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__4 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__4_value;
static const lean_closure_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instBEqOfDecidableEq___redArg___lam__0___boxed, .m_arity = 3, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__4_value)} };
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__5 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__5_value;
static const lean_array_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__6 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__6_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 67, .m_capacity = 67, .m_length = 66, .m_data = "There were issues saving input-to-output mappings from the build:\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__7 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__7_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__8;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__9;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 57, .m_capacity = 57, .m_length = 56, .m_data = "Failed to save input-to-output mappings from the build.\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__11 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__11_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__12;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__13;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 162, .m_capacity = 162, .m_length = 161, .m_data = ": the artifact cache is not enabled for this package, so the artifacts described by the mappings produced by `-o` will not necessarily be available in the cache."};
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__15 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__15_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 73, .m_capacity = 73, .m_length = 72, .m_data = "Build missing input-to-output mappings. (This is likely a bug in Lake.)\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__16 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__16_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__17;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__18;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "- "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "Some required targets logged failures:\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_reportResult___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__1;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_reportResult___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__2;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_reportResult___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__3;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Build completed successfully ("};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__4 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__4_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = ").\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__5 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__5_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "All targets up-to-date ("};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__6 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__6_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " jobs"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__7 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__7_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "1 job"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__8 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__8_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_reportResult___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Nothing to build.\n"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__9 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_reportResult___closed__9_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_reportResult___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__10;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_reportResult___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__11;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_reportResult___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___closed__12;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_reportResult(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___lam__0___boxed(lean_object*);
static const lean_closure_object l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg();
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult(lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lake_Build_Run_0__Lake_BuildResult_isOk(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___boxed(lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "build failed"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__1_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__1_value)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__2_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "uncaught top-level build failure (this is likely a bug in Lake)"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__3_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__3_value)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__4 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "include"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Lean includes"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "lean.h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "config.h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "version.h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "mimalloc.h"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__6_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*4, .m_other = 0, .m_tag = 246}, .m_size = 4, .m_capacity = 4, .m_data = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__3_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__4_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__5_value),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__6_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__7_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__8;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static size_t l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__9;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Lean "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__1;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ", commit "};
static const lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__2 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__2_value;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__3;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__4;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__5;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__6;
static lean_once_cell_t l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__7;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "MACOSX_DEPLOYMENT_TARGET"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__8 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__8_value;
static const lean_string_object l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "99.0"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__9 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__9_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__0_value;
static const lean_closure_object l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Index_0__Lake_recFetchWithIndex___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1(lean_object*, uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0(lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "uncaught top-level build failure (this is likely a bug in the build script)"};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__0_value;
static const lean_ctor_object l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__0_value)}};
static const lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lake_Workspace_checkNoBuild___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(3, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_Workspace_checkNoBuild___redArg___closed__0 = (const lean_object*)&l_Lake_Workspace_checkNoBuild___redArg___closed__0_value;
static lean_once_cell_t l_Lake_Workspace_checkNoBuild___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Workspace_checkNoBuild___redArg___closed__1;
static const lean_string_object l_Lake_Workspace_checkNoBuild___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "job computation"};
static const lean_object* l_Lake_Workspace_checkNoBuild___redArg___closed__2 = (const lean_object*)&l_Lake_Workspace_checkNoBuild___redArg___closed__2_value;
LEAN_EXPORT uint8_t l_Lake_Workspace_checkNoBuild___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_checkNoBuild___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_Workspace_checkNoBuild(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_checkNoBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_runBuild___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_runBuild___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_runBuild(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_runBuild___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1(void){
_start:
{
uint32_t v___x_1_; lean_object* v___x_2_; 
v___x_1_ = 10493;
v___x_2_ = lean_box_uint32(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2(void){
_start:
{
uint32_t v___x_3_; lean_object* v___x_4_; 
v___x_3_ = 10491;
v___x_4_ = lean_box_uint32(v___x_3_);
return v___x_4_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3(void){
_start:
{
uint32_t v___x_5_; lean_object* v___x_6_; 
v___x_5_ = 10431;
v___x_6_ = lean_box_uint32(v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4(void){
_start:
{
uint32_t v___x_7_; lean_object* v___x_8_; 
v___x_7_ = 10367;
v___x_8_ = lean_box_uint32(v___x_7_);
return v___x_8_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5(void){
_start:
{
uint32_t v___x_9_; lean_object* v___x_10_; 
v___x_9_ = 10463;
v___x_10_ = lean_box_uint32(v___x_9_);
return v___x_10_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6(void){
_start:
{
uint32_t v___x_11_; lean_object* v___x_12_; 
v___x_11_ = 10479;
v___x_12_ = lean_box_uint32(v___x_11_);
return v___x_12_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7(void){
_start:
{
uint32_t v___x_13_; lean_object* v___x_14_; 
v___x_13_ = 10487;
v___x_14_ = lean_box_uint32(v___x_13_);
return v___x_14_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8(void){
_start:
{
uint32_t v___x_15_; lean_object* v___x_16_; 
v___x_15_ = 10494;
v___x_16_ = lean_box_uint32(v___x_15_);
return v___x_16_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0(void){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_17_ = lean_unsigned_to_nat(8u);
v___x_18_ = lean_mk_empty_array_with_capacity(v___x_17_);
v___x_19_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8;
v___x_20_ = lean_array_push(v___x_18_, v___x_19_);
v___x_21_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7;
v___x_22_ = lean_array_push(v___x_20_, v___x_21_);
v___x_23_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6;
v___x_24_ = lean_array_push(v___x_22_, v___x_23_);
v___x_25_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5;
v___x_26_ = lean_array_push(v___x_24_, v___x_25_);
v___x_27_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4;
v___x_28_ = lean_array_push(v___x_26_, v___x_27_);
v___x_29_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3;
v___x_30_ = lean_array_push(v___x_28_, v___x_29_);
v___x_31_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2;
v___x_32_ = lean_array_push(v___x_30_, v___x_31_);
v___x_33_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1;
v___x_34_ = lean_array_push(v___x_32_, v___x_33_);
return v___x_34_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames(void){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0, &l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorContext_logger___lam__0(lean_object* v_out_36_, uint8_t v_outLv_37_, uint8_t v_useAnsi_38_, lean_object* v_e_39_){
_start:
{
lean_object* v___x_41_; 
v___x_41_ = l_Lake_logToStream(v_e_39_, v_out_36_, v_outLv_37_, v_useAnsi_38_);
return v___x_41_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorContext_logger___lam__0___boxed(lean_object* v_out_42_, lean_object* v_outLv_43_, lean_object* v_useAnsi_44_, lean_object* v_e_45_, lean_object* v___y_46_){
_start:
{
uint8_t v_outLv_boxed_47_; uint8_t v_useAnsi_boxed_48_; lean_object* v_res_49_; 
v_outLv_boxed_47_ = lean_unbox(v_outLv_43_);
v_useAnsi_boxed_48_ = lean_unbox(v_useAnsi_44_);
v_res_49_ = l___private_Lake_Build_Run_0__Lake_MonitorContext_logger___lam__0(v_out_42_, v_outLv_boxed_47_, v_useAnsi_boxed_48_, v_e_45_);
lean_dec_ref(v_e_45_);
return v_res_49_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorContext_logger(lean_object* v_ctx_50_){
_start:
{
lean_object* v_out_51_; uint8_t v_outLv_52_; uint8_t v_useAnsi_53_; lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___f_56_; 
v_out_51_ = lean_ctor_get(v_ctx_50_, 1);
lean_inc_ref(v_out_51_);
v_outLv_52_ = lean_ctor_get_uint8(v_ctx_50_, sizeof(void*)*4);
v_useAnsi_53_ = lean_ctor_get_uint8(v_ctx_50_, sizeof(void*)*4 + 4);
lean_dec_ref(v_ctx_50_);
v___x_54_ = lean_box(v_outLv_52_);
v___x_55_ = lean_box(v_useAnsi_53_);
v___f_56_ = lean_alloc_closure((void*)(l___private_Lake_Build_Run_0__Lake_MonitorContext_logger___lam__0___boxed), 5, 3);
lean_closure_set(v___f_56_, 0, v_out_51_);
lean_closure_set(v___f_56_, 1, v___x_54_);
lean_closure_set(v___f_56_, 2, v___x_55_);
return v___f_56_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run___redArg(lean_object* v_ctx_57_, lean_object* v_s_58_, lean_object* v_self_59_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lean_apply_3(v_self_59_, v_ctx_57_, v_s_58_, lean_box(0));
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run___redArg___boxed(lean_object* v_ctx_62_, lean_object* v_s_63_, lean_object* v_self_64_, lean_object* v_a_65_){
_start:
{
lean_object* v_res_66_; 
v_res_66_ = l___private_Lake_Build_Run_0__Lake_MonitorM_run___redArg(v_ctx_62_, v_s_63_, v_self_64_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run(lean_object* v_00_u03b1_67_, lean_object* v_ctx_68_, lean_object* v_s_69_, lean_object* v_self_70_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = lean_apply_3(v_self_70_, v_ctx_68_, v_s_69_, lean_box(0));
return v___x_72_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorM_run___boxed(lean_object* v_00_u03b1_73_, lean_object* v_ctx_74_, lean_object* v_s_75_, lean_object* v_self_76_, lean_object* v_a_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l___private_Lake_Build_Run_0__Lake_MonitorM_run(v_00_u03b1_73_, v_ctx_74_, v_s_75_, v_self_76_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_flush(lean_object* v_out_81_){
_start:
{
lean_object* v_flush_83_; lean_object* v___x_84_; 
v_flush_83_ = lean_ctor_get(v_out_81_, 0);
lean_inc_ref(v_flush_83_);
lean_dec_ref(v_out_81_);
v___x_84_ = lean_apply_1(v_flush_83_, lean_box(0));
if (lean_obj_tag(v___x_84_) == 0)
{
lean_object* v_a_85_; 
v_a_85_ = lean_ctor_get(v___x_84_, 0);
lean_inc(v_a_85_);
lean_dec_ref_known(v___x_84_, 1);
return v_a_85_;
}
else
{
lean_object* v___x_86_; 
lean_dec_ref_known(v___x_84_, 1);
v___x_86_ = lean_box(0);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_flush___boxed(lean_object* v_out_87_, lean_object* v_a_88_){
_start:
{
lean_object* v_res_89_; 
v_res_89_ = l___private_Lake_Build_Run_0__Lake_flush(v_out_87_);
return v_res_89_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0(void){
_start:
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; 
v___x_90_ = lean_box(0);
v___x_91_ = l_instMonadBaseIO;
v___x_92_ = l_instInhabitedOfMonad___redArg(v___x_91_, v___x_90_);
return v___x_92_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__16(void){
_start:
{
uint8_t v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_122_ = 1;
v___x_123_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_124_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_123_, v___x_122_);
return v___x_124_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__17(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_125_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__16, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__16_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__16);
v___x_126_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_127_ = lean_string_append(v___x_126_, v___x_125_);
return v___x_127_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19(void){
_start:
{
lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; 
v___x_129_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_130_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__17, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__17_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__17);
v___x_131_ = lean_string_append(v___x_130_, v___x_129_);
return v___x_131_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_print_x21(lean_object* v_out_133_, lean_object* v_s_134_){
_start:
{
lean_object* v_putStr_136_; lean_object* v___x_137_; lean_object* v___x_138_; 
v_putStr_136_ = lean_ctor_get(v_out_133_, 4);
lean_inc_ref(v_putStr_136_);
lean_dec_ref(v_out_133_);
v___x_137_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
lean_inc_ref(v_s_134_);
v___x_138_ = lean_apply_2(v_putStr_136_, v_s_134_, lean_box(0));
if (lean_obj_tag(v___x_138_) == 0)
{
lean_object* v_a_139_; 
lean_dec_ref(v_s_134_);
v_a_139_ = lean_ctor_get(v___x_138_, 0);
lean_inc(v_a_139_);
lean_dec_ref_known(v___x_138_, 1);
return v_a_139_;
}
else
{
lean_object* v_a_140_; lean_object* v___x_142_; uint8_t v_isShared_143_; uint8_t v_isSharedCheck_164_; 
v_a_140_ = lean_ctor_get(v___x_138_, 0);
v_isSharedCheck_164_ = !lean_is_exclusive(v___x_138_);
if (v_isSharedCheck_164_ == 0)
{
v___x_142_ = v___x_138_;
v_isShared_143_ = v_isSharedCheck_164_;
goto v_resetjp_141_;
}
else
{
lean_inc(v_a_140_);
lean_dec(v___x_138_);
v___x_142_ = lean_box(0);
v_isShared_143_ = v_isSharedCheck_164_;
goto v_resetjp_141_;
}
v_resetjp_141_:
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_156_; 
v___x_144_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_145_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_146_ = lean_unsigned_to_nat(82u);
v___x_147_ = lean_unsigned_to_nat(4u);
v___x_148_ = lean_unsigned_to_nat(0u);
v___x_149_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_150_ = lean_io_error_to_string(v_a_140_);
v___x_151_ = lean_string_append(v___x_149_, v___x_150_);
lean_dec_ref(v___x_150_);
v___x_152_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_153_ = lean_string_append(v___x_151_, v___x_152_);
v___x_154_ = l_String_quote(v_s_134_);
if (v_isShared_143_ == 0)
{
lean_ctor_set_tag(v___x_142_, 3);
lean_ctor_set(v___x_142_, 0, v___x_154_);
v___x_156_ = v___x_142_;
goto v_reusejp_155_;
}
else
{
lean_object* v_reuseFailAlloc_163_; 
v_reuseFailAlloc_163_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_163_, 0, v___x_154_);
v___x_156_ = v_reuseFailAlloc_163_;
goto v_reusejp_155_;
}
v_reusejp_155_:
{
lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; lean_object* v___x_160_; lean_object* v___x_186__overap_161_; lean_object* v___x_162_; 
v___x_157_ = l_Std_Format_defWidth;
v___x_158_ = l_Std_Format_pretty(v___x_156_, v___x_157_, v___x_148_, v___x_148_);
v___x_159_ = lean_string_append(v___x_153_, v___x_158_);
lean_dec_ref(v___x_158_);
v___x_160_ = l_mkPanicMessageWithDecl(v___x_144_, v___x_145_, v___x_146_, v___x_147_, v___x_159_);
lean_dec_ref(v___x_159_);
v___x_186__overap_161_ = l_panic___redArg(v___x_137_, v___x_160_);
v___x_162_ = lean_apply_1(v___x_186__overap_161_, lean_box(0));
return v___x_162_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_print_x21___boxed(lean_object* v_out_165_, lean_object* v_s_166_, lean_object* v_a_167_){
_start:
{
lean_object* v_res_168_; 
v_res_168_ = l___private_Lake_Build_Run_0__Lake_print_x21(v_out_165_, v_s_166_);
return v_res_168_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_print(lean_object* v_s_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_val_174_; lean_object* v_out_176_; lean_object* v_putStr_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v_out_176_ = lean_ctor_get(v_a_170_, 1);
v_putStr_177_ = lean_ctor_get(v_out_176_, 4);
v___x_178_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
lean_inc_ref(v_putStr_177_);
lean_inc_ref(v_s_169_);
v___x_179_ = lean_apply_2(v_putStr_177_, v_s_169_, lean_box(0));
if (lean_obj_tag(v___x_179_) == 0)
{
lean_object* v_a_180_; 
lean_dec_ref(v_s_169_);
v_a_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc(v_a_180_);
lean_dec_ref_known(v___x_179_, 1);
v_val_174_ = v_a_180_;
goto v___jp_173_;
}
else
{
lean_object* v_a_181_; lean_object* v___x_183_; uint8_t v_isShared_184_; uint8_t v_isSharedCheck_205_; 
v_a_181_ = lean_ctor_get(v___x_179_, 0);
v_isSharedCheck_205_ = !lean_is_exclusive(v___x_179_);
if (v_isSharedCheck_205_ == 0)
{
v___x_183_ = v___x_179_;
v_isShared_184_ = v_isSharedCheck_205_;
goto v_resetjp_182_;
}
else
{
lean_inc(v_a_181_);
lean_dec(v___x_179_);
v___x_183_ = lean_box(0);
v_isShared_184_ = v_isSharedCheck_205_;
goto v_resetjp_182_;
}
v_resetjp_182_:
{
lean_object* v___x_185_; lean_object* v___x_186_; lean_object* v___x_187_; lean_object* v___x_188_; lean_object* v___x_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_195_; lean_object* v___x_197_; 
v___x_185_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_186_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_187_ = lean_unsigned_to_nat(82u);
v___x_188_ = lean_unsigned_to_nat(4u);
v___x_189_ = lean_unsigned_to_nat(0u);
v___x_190_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_191_ = lean_io_error_to_string(v_a_181_);
v___x_192_ = lean_string_append(v___x_190_, v___x_191_);
lean_dec_ref(v___x_191_);
v___x_193_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_194_ = lean_string_append(v___x_192_, v___x_193_);
v___x_195_ = l_String_quote(v_s_169_);
if (v_isShared_184_ == 0)
{
lean_ctor_set_tag(v___x_183_, 3);
lean_ctor_set(v___x_183_, 0, v___x_195_);
v___x_197_ = v___x_183_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v___x_195_);
v___x_197_ = v_reuseFailAlloc_204_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
lean_object* v___x_198_; lean_object* v___x_199_; lean_object* v___x_200_; lean_object* v___x_201_; lean_object* v___x_1132__overap_202_; lean_object* v___x_203_; 
v___x_198_ = l_Std_Format_defWidth;
v___x_199_ = l_Std_Format_pretty(v___x_197_, v___x_198_, v___x_189_, v___x_189_);
v___x_200_ = lean_string_append(v___x_194_, v___x_199_);
lean_dec_ref(v___x_199_);
v___x_201_ = l_mkPanicMessageWithDecl(v___x_185_, v___x_186_, v___x_187_, v___x_188_, v___x_200_);
lean_dec_ref(v___x_200_);
v___x_1132__overap_202_ = l_panic___redArg(v___x_178_, v___x_201_);
v___x_203_ = lean_apply_1(v___x_1132__overap_202_, lean_box(0));
v_val_174_ = v___x_203_;
goto v___jp_173_;
}
}
}
v___jp_173_:
{
lean_object* v___x_175_; 
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v_val_174_);
lean_ctor_set(v___x_175_, 1, v_a_171_);
return v___x_175_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_print___boxed(lean_object* v_s_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l___private_Lake_Build_Run_0__Lake_Monitor_print(v_s_206_, v_a_207_, v_a_208_);
lean_dec_ref(v_a_207_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_flush(lean_object* v_a_211_, lean_object* v_a_212_){
_start:
{
lean_object* v_val_215_; lean_object* v_out_217_; lean_object* v_flush_218_; lean_object* v___x_219_; 
v_out_217_ = lean_ctor_get(v_a_211_, 1);
v_flush_218_ = lean_ctor_get(v_out_217_, 0);
lean_inc_ref(v_flush_218_);
v___x_219_ = lean_apply_1(v_flush_218_, lean_box(0));
if (lean_obj_tag(v___x_219_) == 0)
{
lean_object* v_a_220_; 
v_a_220_ = lean_ctor_get(v___x_219_, 0);
lean_inc(v_a_220_);
lean_dec_ref_known(v___x_219_, 1);
v_val_215_ = v_a_220_;
goto v___jp_214_;
}
else
{
lean_object* v___x_221_; 
lean_dec_ref_known(v___x_219_, 1);
v___x_221_ = lean_box(0);
v_val_215_ = v___x_221_;
goto v___jp_214_;
}
v___jp_214_:
{
lean_object* v___x_216_; 
v___x_216_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_216_, 0, v_val_215_);
lean_ctor_set(v___x_216_, 1, v_a_212_);
return v___x_216_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_flush___boxed(lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_){
_start:
{
lean_object* v_res_225_; 
v_res_225_ = l___private_Lake_Build_Run_0__Lake_Monitor_flush(v_a_222_, v_a_223_);
lean_dec_ref(v_a_222_);
return v_res_225_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(lean_object* v_msg_226_){
_start:
{
lean_object* v___x_228_; lean_object* v___x_7771__overap_229_; lean_object* v___x_230_; 
v___x_228_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
v___x_7771__overap_229_ = lean_panic_fn_borrowed(v___x_228_, v_msg_226_);
v___x_230_ = lean_apply_1(v___x_7771__overap_229_, lean_box(0));
return v___x_230_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0___boxed(lean_object* v_msg_231_, lean_object* v___y_232_){
_start:
{
lean_object* v_res_233_; 
v_res_233_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v_msg_231_);
return v_res_233_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__0(void){
_start:
{
lean_object* v___x_234_; lean_object* v___x_235_; 
v___x_234_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames;
v___x_235_ = lean_array_get_size(v___x_234_);
return v___x_235_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg(lean_object* v_running_242_, lean_object* v_unfinished_243_, lean_object* v_a_244_, lean_object* v_a_245_){
_start:
{
uint8_t v_showProgress_250_; 
v_showProgress_250_ = lean_ctor_get_uint8(v_a_244_, sizeof(void*)*4 + 5);
if (v_showProgress_250_ == 0)
{
goto v___jp_247_;
}
else
{
uint8_t v_useAnsi_251_; 
v_useAnsi_251_ = lean_ctor_get_uint8(v_a_244_, sizeof(void*)*4 + 4);
if (v_useAnsi_251_ == 0)
{
goto v___jp_247_;
}
else
{
lean_object* v_jobNo_252_; lean_object* v_totalJobs_253_; uint8_t v_wantsRebuild_254_; lean_object* v_failures_255_; lean_object* v_resetCtrl_256_; lean_object* v_lastUpdate_257_; lean_object* v_spinnerIdx_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_347_; 
v_jobNo_252_ = lean_ctor_get(v_a_245_, 0);
v_totalJobs_253_ = lean_ctor_get(v_a_245_, 1);
v_wantsRebuild_254_ = lean_ctor_get_uint8(v_a_245_, sizeof(void*)*6);
v_failures_255_ = lean_ctor_get(v_a_245_, 2);
v_resetCtrl_256_ = lean_ctor_get(v_a_245_, 3);
v_lastUpdate_257_ = lean_ctor_get(v_a_245_, 4);
v_spinnerIdx_258_ = lean_ctor_get(v_a_245_, 5);
v_isSharedCheck_347_ = !lean_is_exclusive(v_a_245_);
if (v_isSharedCheck_347_ == 0)
{
v___x_260_ = v_a_245_;
v_isShared_261_ = v_isSharedCheck_347_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_spinnerIdx_258_);
lean_inc(v_lastUpdate_257_);
lean_inc(v_resetCtrl_256_);
lean_inc(v_failures_255_);
lean_inc(v_totalJobs_253_);
lean_inc(v_jobNo_252_);
lean_dec(v_a_245_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_347_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
lean_object* v_out_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_270_; 
v_out_262_ = lean_ctor_get(v_a_244_, 1);
v___x_263_ = l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames;
v___x_264_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__0, &l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__0);
v___x_265_ = lean_array_fget_borrowed(v___x_263_, v_spinnerIdx_258_);
v___x_266_ = lean_unsigned_to_nat(1u);
v___x_267_ = l_Fin_add(v___x_264_, v_spinnerIdx_258_, v___x_266_);
lean_dec(v_spinnerIdx_258_);
v___x_268_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Ansi_resetLine___closed__0));
lean_inc(v_totalJobs_253_);
lean_inc(v_jobNo_252_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 5, v___x_267_);
lean_ctor_set(v___x_260_, 3, v___x_268_);
v___x_270_ = v___x_260_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_346_; 
v_reuseFailAlloc_346_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_346_, 0, v_jobNo_252_);
lean_ctor_set(v_reuseFailAlloc_346_, 1, v_totalJobs_253_);
lean_ctor_set(v_reuseFailAlloc_346_, 2, v_failures_255_);
lean_ctor_set(v_reuseFailAlloc_346_, 3, v___x_268_);
lean_ctor_set(v_reuseFailAlloc_346_, 4, v_lastUpdate_257_);
lean_ctor_set(v_reuseFailAlloc_346_, 5, v___x_267_);
lean_ctor_set_uint8(v_reuseFailAlloc_346_, sizeof(void*)*6, v_wantsRebuild_254_);
v___x_270_ = v_reuseFailAlloc_346_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
lean_object* v_val_272_; lean_object* v___y_280_; lean_object* v___x_326_; lean_object* v___x_327_; uint8_t v___x_328_; 
v___x_326_ = lean_unsigned_to_nat(0u);
v___x_327_ = lean_array_get_size(v_running_242_);
v___x_328_ = lean_nat_dec_lt(v___x_326_, v___x_327_);
if (v___x_328_ == 0)
{
lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; lean_object* v_caption_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_329_ = lean_array_get_size(v_unfinished_243_);
v___x_330_ = lean_nat_sub(v___x_329_, v___x_266_);
v___x_331_ = lean_array_fget_borrowed(v_unfinished_243_, v___x_330_);
lean_dec(v___x_330_);
v_caption_332_ = lean_ctor_get(v___x_331_, 2);
v___x_333_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__4));
v___x_334_ = lean_string_append(v___x_333_, v_caption_332_);
v___y_280_ = v___x_334_;
goto v___jp_279_;
}
else
{
lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v_caption_337_; lean_object* v___x_338_; lean_object* v___x_339_; lean_object* v___x_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v___x_343_; lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_335_ = lean_nat_sub(v___x_327_, v___x_266_);
v___x_336_ = lean_array_fget_borrowed(v_running_242_, v___x_335_);
v_caption_337_ = lean_ctor_get(v___x_336_, 2);
v___x_338_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__4));
v___x_339_ = lean_string_append(v___x_338_, v_caption_337_);
v___x_340_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__5));
v___x_341_ = lean_string_append(v___x_339_, v___x_340_);
v___x_342_ = l_Nat_reprFast(v___x_335_);
lean_dec(v___x_335_);
v___x_343_ = lean_string_append(v___x_341_, v___x_342_);
lean_dec_ref(v___x_342_);
v___x_344_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__6));
v___x_345_ = lean_string_append(v___x_343_, v___x_344_);
v___y_280_ = v___x_345_;
goto v___jp_279_;
}
v___jp_271_:
{
lean_object* v___x_273_; 
v___x_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_273_, 0, v_val_272_);
lean_ctor_set(v___x_273_, 1, v___x_270_);
return v___x_273_;
}
v___jp_274_:
{
lean_object* v_flush_275_; lean_object* v___x_276_; 
v_flush_275_ = lean_ctor_get(v_out_262_, 0);
lean_inc_ref(v_flush_275_);
v___x_276_ = lean_apply_1(v_flush_275_, lean_box(0));
if (lean_obj_tag(v___x_276_) == 0)
{
lean_object* v_a_277_; 
v_a_277_ = lean_ctor_get(v___x_276_, 0);
lean_inc(v_a_277_);
lean_dec_ref_known(v___x_276_, 1);
v_val_272_ = v_a_277_;
goto v___jp_271_;
}
else
{
lean_object* v___x_278_; 
lean_dec_ref_known(v___x_276_, 1);
v___x_278_ = lean_box(0);
v_val_272_ = v___x_278_;
goto v___jp_271_;
}
}
v___jp_279_:
{
lean_object* v_putStr_281_; lean_object* v___x_282_; uint32_t v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___x_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v_putStr_281_ = lean_ctor_get(v_out_262_, 4);
v___x_282_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
v___x_283_ = lean_unbox_uint32(v___x_265_);
v___x_284_ = lean_string_push(v___x_282_, v___x_283_);
v___x_285_ = lean_string_append(v_resetCtrl_256_, v___x_284_);
lean_dec_ref(v___x_284_);
v___x_286_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__2));
v___x_287_ = lean_string_append(v___x_285_, v___x_286_);
v___x_288_ = l_Nat_reprFast(v_jobNo_252_);
lean_dec(v_jobNo_252_);
v___x_289_ = lean_string_append(v___x_287_, v___x_288_);
lean_dec_ref(v___x_288_);
v___x_290_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__3));
v___x_291_ = lean_string_append(v___x_289_, v___x_290_);
v___x_292_ = l_Nat_reprFast(v_totalJobs_253_);
lean_dec(v_totalJobs_253_);
v___x_293_ = lean_string_append(v___x_291_, v___x_292_);
lean_dec_ref(v___x_292_);
v___x_294_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_295_ = lean_string_append(v___x_293_, v___x_294_);
v___x_296_ = lean_string_append(v___x_295_, v___y_280_);
lean_dec_ref(v___y_280_);
lean_inc_ref(v_putStr_281_);
lean_inc_ref(v___x_296_);
v___x_297_ = lean_apply_2(v_putStr_281_, v___x_296_, lean_box(0));
if (lean_obj_tag(v___x_297_) == 0)
{
lean_dec_ref_known(v___x_297_, 1);
lean_dec_ref(v___x_296_);
goto v___jp_274_;
}
else
{
lean_object* v_a_298_; lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_325_; 
v_a_298_ = lean_ctor_get(v___x_297_, 0);
v_isSharedCheck_325_ = !lean_is_exclusive(v___x_297_);
if (v_isSharedCheck_325_ == 0)
{
v___x_300_ = v___x_297_;
v_isShared_301_ = v_isSharedCheck_325_;
goto v_resetjp_299_;
}
else
{
lean_inc(v_a_298_);
lean_dec(v___x_297_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_325_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_318_; 
v___x_302_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_303_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_304_ = lean_unsigned_to_nat(82u);
v___x_305_ = lean_unsigned_to_nat(4u);
v___x_306_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_307_ = lean_unsigned_to_nat(0u);
v___x_308_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_309_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_308_, v_useAnsi_251_);
v___x_310_ = lean_string_append(v___x_306_, v___x_309_);
lean_dec_ref(v___x_309_);
v___x_311_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_312_ = lean_string_append(v___x_310_, v___x_311_);
v___x_313_ = lean_io_error_to_string(v_a_298_);
v___x_314_ = lean_string_append(v___x_312_, v___x_313_);
lean_dec_ref(v___x_313_);
v___x_315_ = lean_string_append(v___x_314_, v___x_294_);
v___x_316_ = l_String_quote(v___x_296_);
if (v_isShared_301_ == 0)
{
lean_ctor_set_tag(v___x_300_, 3);
lean_ctor_set(v___x_300_, 0, v___x_316_);
v___x_318_ = v___x_300_;
goto v_reusejp_317_;
}
else
{
lean_object* v_reuseFailAlloc_324_; 
v_reuseFailAlloc_324_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_324_, 0, v___x_316_);
v___x_318_ = v_reuseFailAlloc_324_;
goto v_reusejp_317_;
}
v_reusejp_317_:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; 
v___x_319_ = l_Std_Format_defWidth;
v___x_320_ = l_Std_Format_pretty(v___x_318_, v___x_319_, v___x_307_, v___x_307_);
v___x_321_ = lean_string_append(v___x_315_, v___x_320_);
lean_dec_ref(v___x_320_);
v___x_322_ = l_mkPanicMessageWithDecl(v___x_302_, v___x_303_, v___x_304_, v___x_305_, v___x_321_);
lean_dec_ref(v___x_321_);
v___x_323_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_322_);
goto v___jp_274_;
}
}
}
}
}
}
}
}
v___jp_247_:
{
lean_object* v___x_248_; lean_object* v___x_249_; 
v___x_248_ = lean_box(0);
v___x_249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_249_, 0, v___x_248_);
lean_ctor_set(v___x_249_, 1, v_a_245_);
return v___x_249_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___boxed(lean_object* v_running_348_, lean_object* v_unfinished_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_){
_start:
{
lean_object* v_res_353_; 
v_res_353_ = l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg(v_running_348_, v_unfinished_349_, v_a_350_, v_a_351_);
lean_dec_ref(v_a_350_);
lean_dec_ref(v_unfinished_349_);
lean_dec_ref(v_running_348_);
return v_res_353_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress(lean_object* v_running_354_, lean_object* v_unfinished_355_, lean_object* v_h_356_, lean_object* v_a_357_, lean_object* v_a_358_){
_start:
{
lean_object* v___x_360_; 
v___x_360_ = l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg(v_running_354_, v_unfinished_355_, v_a_357_, v_a_358_);
return v___x_360_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___boxed(lean_object* v_running_361_, lean_object* v_unfinished_362_, lean_object* v_h_363_, lean_object* v_a_364_, lean_object* v_a_365_, lean_object* v_a_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress(v_running_361_, v_unfinished_362_, v_h_363_, v_a_364_, v_a_365_);
lean_dec_ref(v_a_364_);
lean_dec_ref(v_unfinished_362_);
lean_dec_ref(v_running_361_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime(lean_object* v_ms_371_){
_start:
{
lean_object* v___x_372_; uint8_t v___x_373_; 
v___x_372_ = lean_unsigned_to_nat(10000u);
v___x_373_ = lean_nat_dec_lt(v___x_372_, v_ms_371_);
if (v___x_373_ == 0)
{
lean_object* v___x_374_; uint8_t v___x_375_; 
v___x_374_ = lean_unsigned_to_nat(1000u);
v___x_375_ = lean_nat_dec_lt(v___x_374_, v_ms_371_);
if (v___x_375_ == 0)
{
lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; 
v___x_376_ = l_Nat_reprFast(v_ms_371_);
v___x_377_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__0));
v___x_378_ = lean_string_append(v___x_376_, v___x_377_);
return v___x_378_;
}
else
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; 
v___x_379_ = lean_nat_div(v_ms_371_, v___x_374_);
v___x_380_ = l_Nat_reprFast(v___x_379_);
lean_dec(v___x_379_);
v___x_381_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__1));
v___x_382_ = lean_string_append(v___x_380_, v___x_381_);
v___x_383_ = lean_unsigned_to_nat(50u);
v___x_384_ = lean_nat_add(v_ms_371_, v___x_383_);
v___x_385_ = lean_unsigned_to_nat(100u);
v___x_386_ = lean_nat_div(v___x_384_, v___x_385_);
lean_dec(v___x_384_);
v___x_387_ = lean_unsigned_to_nat(10u);
v___x_388_ = lean_nat_mod(v___x_386_, v___x_387_);
lean_dec(v___x_386_);
v___x_389_ = l_Nat_reprFast(v___x_388_);
lean_dec(v___x_388_);
v___x_390_ = lean_string_append(v___x_382_, v___x_389_);
lean_dec_ref(v___x_389_);
v___x_391_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__2));
v___x_392_ = lean_string_append(v___x_390_, v___x_391_);
return v___x_392_;
}
}
else
{
lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_393_ = lean_unsigned_to_nat(1000u);
v___x_394_ = lean_nat_div(v_ms_371_, v___x_393_);
v___x_395_ = l_Nat_reprFast(v___x_394_);
lean_dec(v___x_394_);
v___x_396_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___closed__2));
v___x_397_ = lean_string_append(v___x_395_, v___x_396_);
return v___x_397_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime___boxed(lean_object* v_ms_398_){
_start:
{
lean_object* v_res_399_; 
v_res_399_ = l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime(v_ms_398_);
lean_dec(v_ms_398_);
return v_res_399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg(lean_object* v_out_400_, uint8_t v___y_401_, uint8_t v_useAnsi_402_, lean_object* v_as_403_, size_t v_i_404_, size_t v_stop_405_, lean_object* v_b_406_, lean_object* v___y_407_){
_start:
{
uint8_t v___x_409_; 
v___x_409_ = lean_usize_dec_eq(v_i_404_, v_stop_405_);
if (v___x_409_ == 0)
{
lean_object* v___x_410_; lean_object* v___x_411_; size_t v___x_412_; size_t v___x_413_; 
v___x_410_ = lean_array_uget_borrowed(v_as_403_, v_i_404_);
lean_inc_ref(v_out_400_);
v___x_411_ = l_Lake_logToStream(v___x_410_, v_out_400_, v___y_401_, v_useAnsi_402_);
v___x_412_ = ((size_t)1ULL);
v___x_413_ = lean_usize_add(v_i_404_, v___x_412_);
v_i_404_ = v___x_413_;
v_b_406_ = v___x_411_;
goto _start;
}
else
{
lean_object* v___x_415_; 
lean_dec_ref(v_out_400_);
v___x_415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_415_, 0, v_b_406_);
lean_ctor_set(v___x_415_, 1, v___y_407_);
return v___x_415_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg___boxed(lean_object* v_out_416_, lean_object* v___y_417_, lean_object* v_useAnsi_418_, lean_object* v_as_419_, lean_object* v_i_420_, lean_object* v_stop_421_, lean_object* v_b_422_, lean_object* v___y_423_, lean_object* v___y_424_){
_start:
{
uint8_t v___y_14242__boxed_425_; uint8_t v_useAnsi_14243__boxed_426_; size_t v_i_boxed_427_; size_t v_stop_boxed_428_; lean_object* v_res_429_; 
v___y_14242__boxed_425_ = lean_unbox(v___y_417_);
v_useAnsi_14243__boxed_426_ = lean_unbox(v_useAnsi_418_);
v_i_boxed_427_ = lean_unbox_usize(v_i_420_);
lean_dec(v_i_420_);
v_stop_boxed_428_ = lean_unbox_usize(v_stop_421_);
lean_dec(v_stop_421_);
v_res_429_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg(v_out_416_, v___y_14242__boxed_425_, v_useAnsi_14243__boxed_426_, v_as_419_, v_i_boxed_427_, v_stop_boxed_428_, v_b_422_, v___y_423_);
lean_dec_ref(v_as_419_);
return v_res_429_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob(lean_object* v_job_439_, lean_object* v_a_440_, lean_object* v_a_441_){
_start:
{
lean_object* v___y_444_; lean_object* v___y_448_; lean_object* v_val_449_; lean_object* v___y_452_; lean_object* v___y_453_; lean_object* v_jobNo_459_; lean_object* v_totalJobs_460_; uint8_t v_wantsRebuild_461_; lean_object* v_failures_462_; lean_object* v_resetCtrl_463_; lean_object* v_lastUpdate_464_; lean_object* v_spinnerIdx_465_; lean_object* v_out_466_; uint8_t v_outLv_467_; uint8_t v_failLv_468_; uint8_t v_minAction_469_; uint8_t v_showOptional_470_; uint8_t v_useAnsi_471_; uint8_t v_showProgress_472_; uint8_t v_showTime_473_; lean_object* v___y_475_; lean_object* v___y_476_; lean_object* v___y_477_; lean_object* v___y_478_; lean_object* v___y_479_; uint8_t v___y_480_; uint8_t v___y_488_; lean_object* v___y_489_; uint8_t v___y_490_; lean_object* v___y_491_; lean_object* v___y_492_; lean_object* v___y_493_; lean_object* v___y_494_; uint8_t v___y_497_; uint8_t v___y_498_; lean_object* v___y_499_; uint8_t v___y_500_; lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; lean_object* v___y_505_; lean_object* v___y_561_; uint8_t v___y_562_; uint8_t v___y_563_; lean_object* v___y_564_; uint8_t v___y_565_; lean_object* v___y_566_; lean_object* v___y_567_; lean_object* v___y_568_; lean_object* v___y_569_; lean_object* v___y_570_; lean_object* v_task_572_; lean_object* v_caption_573_; uint8_t v_optional_574_; uint8_t v___y_576_; uint32_t v___y_577_; uint8_t v___y_578_; uint8_t v___y_579_; uint8_t v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; uint8_t v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___y_588_; lean_object* v___y_589_; uint8_t v___y_613_; uint32_t v___y_614_; uint8_t v___y_615_; uint8_t v___y_616_; uint8_t v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; uint8_t v___y_621_; lean_object* v___y_622_; lean_object* v___y_623_; lean_object* v___y_624_; lean_object* v___y_625_; uint8_t v___y_628_; uint32_t v___y_629_; uint8_t v___y_630_; uint8_t v___y_631_; uint8_t v___y_632_; lean_object* v___y_633_; lean_object* v___y_634_; uint8_t v___y_635_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; uint8_t v___y_649_; uint8_t v___y_650_; uint8_t v___y_651_; uint8_t v___y_652_; lean_object* v___y_653_; lean_object* v___y_654_; uint8_t v___y_655_; lean_object* v___y_656_; lean_object* v___y_657_; lean_object* v___y_658_; lean_object* v___y_659_; lean_object* v___y_660_; uint32_t v___y_661_; uint8_t v___y_665_; uint8_t v___y_666_; lean_object* v___y_667_; uint8_t v___y_668_; uint8_t v___y_669_; uint8_t v___y_670_; lean_object* v___y_671_; lean_object* v___y_672_; lean_object* v___y_673_; lean_object* v___y_674_; lean_object* v___y_675_; lean_object* v___y_676_; uint8_t v___y_681_; lean_object* v___y_682_; uint8_t v___y_683_; uint8_t v___y_684_; uint8_t v___y_685_; lean_object* v___y_686_; lean_object* v___y_687_; lean_object* v___y_688_; lean_object* v___y_689_; lean_object* v___y_690_; uint8_t v___y_691_; uint8_t v___y_694_; uint8_t v___y_695_; lean_object* v___y_696_; uint8_t v___y_697_; uint8_t v___y_698_; uint8_t v___y_699_; lean_object* v___y_700_; lean_object* v___y_701_; lean_object* v___y_702_; lean_object* v___y_703_; lean_object* v___y_704_; uint8_t v___y_705_; uint8_t v___y_708_; lean_object* v___y_709_; uint8_t v___y_710_; uint8_t v___y_711_; uint8_t v___y_712_; uint8_t v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v___y_716_; lean_object* v___y_717_; lean_object* v___y_718_; uint8_t v___y_721_; lean_object* v___y_722_; uint8_t v___y_723_; uint8_t v___y_724_; uint8_t v___y_725_; lean_object* v___y_726_; lean_object* v___y_727_; lean_object* v___y_728_; lean_object* v___y_729_; lean_object* v___y_730_; uint8_t v___y_731_; uint8_t v___y_733_; lean_object* v___y_734_; uint8_t v___y_735_; uint8_t v___y_736_; uint8_t v___y_737_; lean_object* v___y_738_; lean_object* v___y_739_; lean_object* v___y_740_; uint8_t v___y_741_; lean_object* v___y_742_; lean_object* v___y_743_; uint8_t v___y_761_; lean_object* v___y_762_; uint8_t v___y_763_; uint8_t v___y_764_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; uint8_t v___y_768_; uint8_t v___y_769_; uint8_t v___y_770_; uint8_t v___y_785_; lean_object* v___y_786_; uint8_t v___y_787_; lean_object* v___y_788_; lean_object* v___y_789_; uint8_t v___y_790_; lean_object* v___y_791_; uint8_t v___y_792_; uint8_t v___y_793_; uint8_t v___y_794_; lean_object* v___y_798_; uint8_t v___y_799_; uint8_t v___y_800_; lean_object* v___y_801_; lean_object* v___y_802_; uint8_t v___y_803_; lean_object* v___y_804_; uint8_t v___y_805_; uint8_t v___y_806_; lean_object* v___y_811_; lean_object* v___x_823_; lean_object* v_a_824_; 
v_jobNo_459_ = lean_ctor_get(v_a_441_, 0);
lean_inc(v_jobNo_459_);
v_totalJobs_460_ = lean_ctor_get(v_a_441_, 1);
lean_inc(v_totalJobs_460_);
v_wantsRebuild_461_ = lean_ctor_get_uint8(v_a_441_, sizeof(void*)*6);
v_failures_462_ = lean_ctor_get(v_a_441_, 2);
v_resetCtrl_463_ = lean_ctor_get(v_a_441_, 3);
v_lastUpdate_464_ = lean_ctor_get(v_a_441_, 4);
v_spinnerIdx_465_ = lean_ctor_get(v_a_441_, 5);
v_out_466_ = lean_ctor_get(v_a_440_, 1);
v_outLv_467_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4);
v_failLv_468_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4 + 1);
v_minAction_469_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4 + 2);
v_showOptional_470_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4 + 3);
v_useAnsi_471_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4 + 4);
v_showProgress_472_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4 + 5);
v_showTime_473_ = lean_ctor_get_uint8(v_a_440_, sizeof(void*)*4 + 6);
v_task_572_ = lean_ctor_get(v_job_439_, 0);
lean_inc_ref(v_task_572_);
v_caption_573_ = lean_ctor_get(v_job_439_, 2);
lean_inc_ref(v_caption_573_);
v_optional_574_ = lean_ctor_get_uint8(v_job_439_, sizeof(void*)*3);
lean_dec_ref(v_job_439_);
v___x_823_ = lean_task_get_own(v_task_572_);
v_a_824_ = lean_ctor_get(v___x_823_, 1);
lean_inc(v_a_824_);
lean_dec(v___x_823_);
v___y_811_ = v_a_824_;
goto v___jp_810_;
v___jp_443_:
{
lean_object* v___x_445_; lean_object* v___x_446_; 
v___x_445_ = lean_box(0);
v___x_446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_446_, 0, v___x_445_);
lean_ctor_set(v___x_446_, 1, v___y_444_);
return v___x_446_;
}
v___jp_447_:
{
lean_object* v___x_450_; 
v___x_450_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_450_, 0, v_val_449_);
lean_ctor_set(v___x_450_, 1, v___y_448_);
return v___x_450_;
}
v___jp_451_:
{
lean_object* v_out_454_; lean_object* v_flush_455_; lean_object* v___x_456_; 
v_out_454_ = lean_ctor_get(v___y_452_, 1);
v_flush_455_ = lean_ctor_get(v_out_454_, 0);
lean_inc_ref(v_flush_455_);
v___x_456_ = lean_apply_1(v_flush_455_, lean_box(0));
if (lean_obj_tag(v___x_456_) == 0)
{
lean_object* v_a_457_; 
v_a_457_ = lean_ctor_get(v___x_456_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v___x_456_, 1);
v___y_448_ = v___y_453_;
v_val_449_ = v_a_457_;
goto v___jp_447_;
}
else
{
lean_object* v___x_458_; 
lean_dec_ref_known(v___x_456_, 1);
v___x_458_ = lean_box(0);
v___y_448_ = v___y_453_;
v_val_449_ = v___x_458_;
goto v___jp_447_;
}
}
v___jp_474_:
{
uint8_t v___x_481_; 
v___x_481_ = lean_nat_dec_lt(v___y_475_, v___y_476_);
lean_dec(v___y_475_);
if (v___x_481_ == 0)
{
lean_dec_ref(v___y_479_);
lean_dec(v___y_476_);
v___y_452_ = v___y_478_;
v___y_453_ = v___y_477_;
goto v___jp_451_;
}
else
{
lean_object* v___x_482_; size_t v___x_483_; size_t v___x_484_; lean_object* v___x_485_; lean_object* v_snd_486_; 
v___x_482_ = lean_box(0);
v___x_483_ = ((size_t)0ULL);
v___x_484_ = lean_usize_of_nat(v___y_476_);
lean_dec(v___y_476_);
lean_inc_ref(v_out_466_);
v___x_485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg(v_out_466_, v___y_480_, v_useAnsi_471_, v___y_479_, v___x_483_, v___x_484_, v___x_482_, v___y_477_);
lean_dec_ref(v___y_479_);
v_snd_486_ = lean_ctor_get(v___x_485_, 1);
lean_inc(v_snd_486_);
lean_dec_ref(v___x_485_);
v___y_452_ = v___y_478_;
v___y_453_ = v_snd_486_;
goto v___jp_451_;
}
}
v___jp_487_:
{
if (v___y_490_ == 0)
{
lean_dec_ref(v___y_494_);
lean_dec(v___y_491_);
lean_dec(v___y_489_);
v___y_452_ = v___y_493_;
v___y_453_ = v___y_492_;
goto v___jp_451_;
}
else
{
if (v___y_488_ == 0)
{
v___y_475_ = v___y_489_;
v___y_476_ = v___y_491_;
v___y_477_ = v___y_492_;
v___y_478_ = v___y_493_;
v___y_479_ = v___y_494_;
v___y_480_ = v_outLv_467_;
goto v___jp_474_;
}
else
{
uint8_t v___x_495_; 
v___x_495_ = 0;
v___y_475_ = v___y_489_;
v___y_476_ = v___y_491_;
v___y_477_ = v___y_492_;
v___y_478_ = v___y_493_;
v___y_479_ = v___y_494_;
v___y_480_ = v___x_495_;
goto v___jp_474_;
}
}
}
v___jp_496_:
{
lean_object* v_out_506_; lean_object* v_jobNo_507_; lean_object* v_totalJobs_508_; uint8_t v_wantsRebuild_509_; lean_object* v_failures_510_; lean_object* v_resetCtrl_511_; lean_object* v_lastUpdate_512_; lean_object* v_spinnerIdx_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_559_; 
v_out_506_ = lean_ctor_get(v___y_502_, 1);
v_jobNo_507_ = lean_ctor_get(v___y_503_, 0);
v_totalJobs_508_ = lean_ctor_get(v___y_503_, 1);
v_wantsRebuild_509_ = lean_ctor_get_uint8(v___y_503_, sizeof(void*)*6);
v_failures_510_ = lean_ctor_get(v___y_503_, 2);
v_resetCtrl_511_ = lean_ctor_get(v___y_503_, 3);
v_lastUpdate_512_ = lean_ctor_get(v___y_503_, 4);
v_spinnerIdx_513_ = lean_ctor_get(v___y_503_, 5);
v_isSharedCheck_559_ = !lean_is_exclusive(v___y_503_);
if (v_isSharedCheck_559_ == 0)
{
v___x_515_ = v___y_503_;
v_isShared_516_ = v_isSharedCheck_559_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_spinnerIdx_513_);
lean_inc(v_lastUpdate_512_);
lean_inc(v_resetCtrl_511_);
lean_inc(v_failures_510_);
lean_inc(v_totalJobs_508_);
lean_inc(v_jobNo_507_);
lean_dec(v___y_503_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_559_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v_putStr_517_; lean_object* v___x_518_; lean_object* v___x_520_; 
v_putStr_517_ = lean_ctor_get(v_out_506_, 4);
v___x_518_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
if (v_isShared_516_ == 0)
{
lean_ctor_set(v___x_515_, 3, v___x_518_);
v___x_520_ = v___x_515_;
goto v_reusejp_519_;
}
else
{
lean_object* v_reuseFailAlloc_558_; 
v_reuseFailAlloc_558_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_558_, 0, v_jobNo_507_);
lean_ctor_set(v_reuseFailAlloc_558_, 1, v_totalJobs_508_);
lean_ctor_set(v_reuseFailAlloc_558_, 2, v_failures_510_);
lean_ctor_set(v_reuseFailAlloc_558_, 3, v___x_518_);
lean_ctor_set(v_reuseFailAlloc_558_, 4, v_lastUpdate_512_);
lean_ctor_set(v_reuseFailAlloc_558_, 5, v_spinnerIdx_513_);
lean_ctor_set_uint8(v_reuseFailAlloc_558_, sizeof(void*)*6, v_wantsRebuild_509_);
v___x_520_ = v_reuseFailAlloc_558_;
goto v_reusejp_519_;
}
v_reusejp_519_:
{
lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v___x_521_ = lean_string_append(v_resetCtrl_511_, v___y_505_);
lean_dec_ref(v___y_505_);
v___x_522_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__0));
v___x_523_ = lean_string_append(v___x_521_, v___x_522_);
lean_inc_ref(v_putStr_517_);
lean_inc_ref(v___x_523_);
v___x_524_ = lean_apply_2(v_putStr_517_, v___x_523_, lean_box(0));
if (lean_obj_tag(v___x_524_) == 0)
{
lean_dec_ref_known(v___x_524_, 1);
lean_dec_ref(v___x_523_);
v___y_488_ = v___y_498_;
v___y_489_ = v___y_499_;
v___y_490_ = v___y_500_;
v___y_491_ = v___y_501_;
v___y_492_ = v___x_520_;
v___y_493_ = v___y_502_;
v___y_494_ = v___y_504_;
goto v___jp_487_;
}
else
{
lean_object* v_a_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_557_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
v_isSharedCheck_557_ = !lean_is_exclusive(v___x_524_);
if (v_isSharedCheck_557_ == 0)
{
v___x_527_ = v___x_524_;
v_isShared_528_ = v_isSharedCheck_557_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_a_525_);
lean_dec(v___x_524_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_557_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_550_; 
v___x_529_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_530_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_531_ = lean_unsigned_to_nat(82u);
v___x_532_ = lean_unsigned_to_nat(4u);
v___x_533_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_534_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__6));
v___x_535_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__11));
lean_inc(v___y_499_);
v___x_536_ = l_Lean_Name_num___override(v___x_535_, v___y_499_);
v___x_537_ = l_Lean_Name_str___override(v___x_536_, v___x_534_);
v___x_538_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__14));
v___x_539_ = l_Lean_Name_str___override(v___x_537_, v___x_538_);
v___x_540_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_539_, v___y_497_);
v___x_541_ = lean_string_append(v___x_533_, v___x_540_);
lean_dec_ref(v___x_540_);
v___x_542_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_543_ = lean_string_append(v___x_541_, v___x_542_);
v___x_544_ = lean_io_error_to_string(v_a_525_);
v___x_545_ = lean_string_append(v___x_543_, v___x_544_);
lean_dec_ref(v___x_544_);
v___x_546_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_547_ = lean_string_append(v___x_545_, v___x_546_);
v___x_548_ = l_String_quote(v___x_523_);
if (v_isShared_528_ == 0)
{
lean_ctor_set_tag(v___x_527_, 3);
lean_ctor_set(v___x_527_, 0, v___x_548_);
v___x_550_ = v___x_527_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_556_; 
v_reuseFailAlloc_556_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_556_, 0, v___x_548_);
v___x_550_ = v_reuseFailAlloc_556_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
lean_object* v___x_551_; lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v___x_554_; lean_object* v___x_555_; 
v___x_551_ = l_Std_Format_defWidth;
lean_inc_n(v___y_499_, 2);
v___x_552_ = l_Std_Format_pretty(v___x_550_, v___x_551_, v___y_499_, v___y_499_);
v___x_553_ = lean_string_append(v___x_547_, v___x_552_);
lean_dec_ref(v___x_552_);
v___x_554_ = l_mkPanicMessageWithDecl(v___x_529_, v___x_530_, v___x_531_, v___x_532_, v___x_553_);
lean_dec_ref(v___x_553_);
v___x_555_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_554_);
v___y_488_ = v___y_498_;
v___y_489_ = v___y_499_;
v___y_490_ = v___y_500_;
v___y_491_ = v___y_501_;
v___y_492_ = v___x_520_;
v___y_493_ = v___y_502_;
v___y_494_ = v___y_504_;
goto v___jp_487_;
}
}
}
}
}
}
v___jp_560_:
{
lean_object* v___x_571_; 
v___x_571_ = l_Lake_Ansi_chalk(v___y_570_, v___y_561_);
lean_dec_ref(v___y_561_);
lean_dec_ref(v___y_570_);
v___y_497_ = v___y_563_;
v___y_498_ = v___y_562_;
v___y_499_ = v___y_564_;
v___y_500_ = v___y_565_;
v___y_501_ = v___y_566_;
v___y_502_ = v___y_568_;
v___y_503_ = v___y_567_;
v___y_504_ = v___y_569_;
v___y_505_ = v___x_571_;
goto v___jp_496_;
}
v___jp_575_:
{
lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; 
v___x_590_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
v___x_591_ = lean_string_push(v___x_590_, v___y_577_);
v___x_592_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__2));
v___x_593_ = lean_string_append(v___x_591_, v___x_592_);
v___x_594_ = l_Nat_reprFast(v_jobNo_459_);
lean_dec(v_jobNo_459_);
v___x_595_ = lean_string_append(v___x_593_, v___x_594_);
lean_dec_ref(v___x_594_);
v___x_596_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__3));
v___x_597_ = lean_string_append(v___x_595_, v___x_596_);
v___x_598_ = l_Nat_reprFast(v_totalJobs_460_);
lean_dec(v_totalJobs_460_);
v___x_599_ = lean_string_append(v___x_597_, v___x_598_);
lean_dec_ref(v___x_598_);
v___x_600_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__1));
v___x_601_ = lean_string_append(v___x_599_, v___x_600_);
v___x_602_ = lean_string_append(v___x_601_, v___y_583_);
v___x_603_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__2));
v___x_604_ = lean_string_append(v___x_602_, v___x_603_);
v___x_605_ = lean_string_append(v___x_604_, v___y_587_);
lean_dec_ref(v___y_587_);
v___x_606_ = lean_string_append(v___x_605_, v___x_603_);
v___x_607_ = lean_string_append(v___x_606_, v_caption_573_);
lean_dec_ref(v_caption_573_);
v___x_608_ = lean_string_append(v___x_607_, v___y_589_);
lean_dec_ref(v___y_589_);
if (v_useAnsi_471_ == 0)
{
v___y_497_ = v___y_576_;
v___y_498_ = v___y_584_;
v___y_499_ = v___y_585_;
v___y_500_ = v___y_578_;
v___y_501_ = v___y_581_;
v___y_502_ = v___y_582_;
v___y_503_ = v___y_586_;
v___y_504_ = v___y_588_;
v___y_505_ = v___x_608_;
goto v___jp_496_;
}
else
{
if (v___y_578_ == 0)
{
if (v___y_579_ == 0)
{
lean_object* v___x_609_; 
v___x_609_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__3));
v___y_561_ = v___x_608_;
v___y_562_ = v___y_584_;
v___y_563_ = v___y_576_;
v___y_564_ = v___y_585_;
v___y_565_ = v___y_578_;
v___y_566_ = v___y_581_;
v___y_567_ = v___y_586_;
v___y_568_ = v___y_582_;
v___y_569_ = v___y_588_;
v___y_570_ = v___x_609_;
goto v___jp_560_;
}
else
{
lean_object* v___x_610_; 
v___x_610_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__4));
v___y_561_ = v___x_608_;
v___y_562_ = v___y_584_;
v___y_563_ = v___y_576_;
v___y_564_ = v___y_585_;
v___y_565_ = v___y_578_;
v___y_566_ = v___y_581_;
v___y_567_ = v___y_586_;
v___y_568_ = v___y_582_;
v___y_569_ = v___y_588_;
v___y_570_ = v___x_610_;
goto v___jp_560_;
}
}
else
{
lean_object* v___x_611_; 
v___x_611_ = l_Lake_LogLevel_ansiColor(v___y_580_);
v___y_561_ = v___x_608_;
v___y_562_ = v___y_584_;
v___y_563_ = v___y_576_;
v___y_564_ = v___y_585_;
v___y_565_ = v___y_578_;
v___y_566_ = v___y_581_;
v___y_567_ = v___y_586_;
v___y_568_ = v___y_582_;
v___y_569_ = v___y_588_;
v___y_570_ = v___x_611_;
goto v___jp_560_;
}
}
}
v___jp_612_:
{
lean_object* v___x_626_; 
v___x_626_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
v___y_576_ = v___y_613_;
v___y_577_ = v___y_614_;
v___y_578_ = v___y_615_;
v___y_579_ = v___y_616_;
v___y_580_ = v___y_617_;
v___y_581_ = v___y_618_;
v___y_582_ = v___y_619_;
v___y_583_ = v___y_620_;
v___y_584_ = v___y_621_;
v___y_585_ = v___y_622_;
v___y_586_ = v___y_623_;
v___y_587_ = v___y_624_;
v___y_588_ = v___y_625_;
v___y_589_ = v___x_626_;
goto v___jp_575_;
}
v___jp_627_:
{
if (v_showTime_473_ == 0)
{
lean_dec(v___y_637_);
v___y_613_ = v___y_628_;
v___y_614_ = v___y_629_;
v___y_615_ = v___y_630_;
v___y_616_ = v___y_631_;
v___y_617_ = v___y_632_;
v___y_618_ = v___y_633_;
v___y_619_ = v___y_634_;
v___y_620_ = v___y_641_;
v___y_621_ = v___y_635_;
v___y_622_ = v___y_636_;
v___y_623_ = v___y_638_;
v___y_624_ = v___y_639_;
v___y_625_ = v___y_640_;
goto v___jp_612_;
}
else
{
uint8_t v___x_642_; 
v___x_642_ = lean_nat_dec_lt(v___y_636_, v___y_637_);
if (v___x_642_ == 0)
{
lean_dec(v___y_637_);
v___y_613_ = v___y_628_;
v___y_614_ = v___y_629_;
v___y_615_ = v___y_630_;
v___y_616_ = v___y_631_;
v___y_617_ = v___y_632_;
v___y_618_ = v___y_633_;
v___y_619_ = v___y_634_;
v___y_620_ = v___y_641_;
v___y_621_ = v___y_635_;
v___y_622_ = v___y_636_;
v___y_623_ = v___y_638_;
v___y_624_ = v___y_639_;
v___y_625_ = v___y_640_;
goto v___jp_612_;
}
else
{
lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; 
v___x_643_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__5));
v___x_644_ = l___private_Lake_Build_Run_0__Lake_Monitor_reportJob_formatTime(v___y_637_);
lean_dec(v___y_637_);
v___x_645_ = lean_string_append(v___x_643_, v___x_644_);
lean_dec_ref(v___x_644_);
v___x_646_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__6));
v___x_647_ = lean_string_append(v___x_645_, v___x_646_);
v___y_576_ = v___y_628_;
v___y_577_ = v___y_629_;
v___y_578_ = v___y_630_;
v___y_579_ = v___y_631_;
v___y_580_ = v___y_632_;
v___y_581_ = v___y_633_;
v___y_582_ = v___y_634_;
v___y_583_ = v___y_641_;
v___y_584_ = v___y_635_;
v___y_585_ = v___y_636_;
v___y_586_ = v___y_638_;
v___y_587_ = v___y_639_;
v___y_588_ = v___y_640_;
v___y_589_ = v___x_647_;
goto v___jp_575_;
}
}
}
v___jp_648_:
{
if (v_optional_574_ == 0)
{
lean_object* v___x_662_; 
v___x_662_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
v___y_628_ = v___y_649_;
v___y_629_ = v___y_661_;
v___y_630_ = v___y_650_;
v___y_631_ = v___y_651_;
v___y_632_ = v___y_652_;
v___y_633_ = v___y_653_;
v___y_634_ = v___y_654_;
v___y_635_ = v___y_655_;
v___y_636_ = v___y_656_;
v___y_637_ = v___y_657_;
v___y_638_ = v___y_658_;
v___y_639_ = v___y_659_;
v___y_640_ = v___y_660_;
v___y_641_ = v___x_662_;
goto v___jp_627_;
}
else
{
lean_object* v___x_663_; 
v___x_663_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__7));
v___y_628_ = v___y_649_;
v___y_629_ = v___y_661_;
v___y_630_ = v___y_650_;
v___y_631_ = v___y_651_;
v___y_632_ = v___y_652_;
v___y_633_ = v___y_653_;
v___y_634_ = v___y_654_;
v___y_635_ = v___y_655_;
v___y_636_ = v___y_656_;
v___y_637_ = v___y_657_;
v___y_638_ = v___y_658_;
v___y_639_ = v___y_659_;
v___y_640_ = v___y_660_;
v___y_641_ = v___x_663_;
goto v___jp_627_;
}
}
v___jp_664_:
{
if (v___y_669_ == 0)
{
if (v___y_668_ == 0)
{
uint32_t v___x_677_; 
v___x_677_ = 10004;
v___y_649_ = v___y_666_;
v___y_650_ = v___y_669_;
v___y_651_ = v___y_668_;
v___y_652_ = v___y_670_;
v___y_653_ = v___y_672_;
v___y_654_ = v___y_674_;
v___y_655_ = v___y_665_;
v___y_656_ = v___y_667_;
v___y_657_ = v___y_671_;
v___y_658_ = v___y_673_;
v___y_659_ = v___y_676_;
v___y_660_ = v___y_675_;
v___y_661_ = v___x_677_;
goto v___jp_648_;
}
else
{
uint32_t v___x_678_; 
v___x_678_ = 8856;
v___y_649_ = v___y_666_;
v___y_650_ = v___y_669_;
v___y_651_ = v___y_668_;
v___y_652_ = v___y_670_;
v___y_653_ = v___y_672_;
v___y_654_ = v___y_674_;
v___y_655_ = v___y_665_;
v___y_656_ = v___y_667_;
v___y_657_ = v___y_671_;
v___y_658_ = v___y_673_;
v___y_659_ = v___y_676_;
v___y_660_ = v___y_675_;
v___y_661_ = v___x_678_;
goto v___jp_648_;
}
}
else
{
uint32_t v___x_679_; 
v___x_679_ = l_Lake_LogLevel_icon(v___y_670_);
v___y_649_ = v___y_666_;
v___y_650_ = v___y_669_;
v___y_651_ = v___y_668_;
v___y_652_ = v___y_670_;
v___y_653_ = v___y_672_;
v___y_654_ = v___y_674_;
v___y_655_ = v___y_665_;
v___y_656_ = v___y_667_;
v___y_657_ = v___y_671_;
v___y_658_ = v___y_673_;
v___y_659_ = v___y_676_;
v___y_660_ = v___y_675_;
v___y_661_ = v___x_679_;
goto v___jp_648_;
}
}
v___jp_680_:
{
lean_object* v___x_692_; 
v___x_692_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__8));
v___y_665_ = v___y_681_;
v___y_666_ = v___y_691_;
v___y_667_ = v___y_682_;
v___y_668_ = v___y_683_;
v___y_669_ = v___y_684_;
v___y_670_ = v___y_685_;
v___y_671_ = v___y_686_;
v___y_672_ = v___y_687_;
v___y_673_ = v___y_688_;
v___y_674_ = v___y_689_;
v___y_675_ = v___y_690_;
v___y_676_ = v___x_692_;
goto v___jp_664_;
}
v___jp_693_:
{
lean_object* v___x_706_; 
v___x_706_ = l_Lake_JobAction_verb(v___y_694_, v___y_695_);
v___y_665_ = v___y_694_;
v___y_666_ = v___y_705_;
v___y_667_ = v___y_696_;
v___y_668_ = v___y_697_;
v___y_669_ = v___y_698_;
v___y_670_ = v___y_699_;
v___y_671_ = v___y_700_;
v___y_672_ = v___y_701_;
v___y_673_ = v___y_702_;
v___y_674_ = v___y_703_;
v___y_675_ = v___y_704_;
v___y_676_ = v___x_706_;
goto v___jp_664_;
}
v___jp_707_:
{
if (v___y_712_ == 0)
{
if (v___y_711_ == 0)
{
if (v_showProgress_472_ == 0)
{
lean_dec_ref(v___y_718_);
lean_dec(v___y_715_);
lean_dec(v___y_714_);
lean_dec(v___y_709_);
lean_dec_ref(v_caption_573_);
lean_dec(v_totalJobs_460_);
lean_dec(v_jobNo_459_);
v___y_444_ = v___y_717_;
goto v___jp_443_;
}
else
{
if (v_useAnsi_471_ == 0)
{
uint8_t v___x_719_; 
v___x_719_ = l_Lake_instOrdJobAction_ord(v_minAction_469_, v___y_710_);
if (v___x_719_ == 2)
{
lean_dec_ref(v___y_718_);
lean_dec(v___y_715_);
lean_dec(v___y_714_);
lean_dec(v___y_709_);
lean_dec_ref(v_caption_573_);
lean_dec(v_totalJobs_460_);
lean_dec(v_jobNo_459_);
v___y_444_ = v___y_717_;
goto v___jp_443_;
}
else
{
v___y_694_ = v___y_708_;
v___y_695_ = v___y_710_;
v___y_696_ = v___y_709_;
v___y_697_ = v___y_711_;
v___y_698_ = v___y_712_;
v___y_699_ = v___y_713_;
v___y_700_ = v___y_714_;
v___y_701_ = v___y_715_;
v___y_702_ = v___y_717_;
v___y_703_ = v___y_716_;
v___y_704_ = v___y_718_;
v___y_705_ = v_showProgress_472_;
goto v___jp_693_;
}
}
else
{
lean_dec_ref(v___y_718_);
lean_dec(v___y_715_);
lean_dec(v___y_714_);
lean_dec(v___y_709_);
lean_dec_ref(v_caption_573_);
lean_dec(v_totalJobs_460_);
lean_dec(v_jobNo_459_);
v___y_444_ = v___y_717_;
goto v___jp_443_;
}
}
}
else
{
v___y_681_ = v___y_708_;
v___y_682_ = v___y_709_;
v___y_683_ = v___y_711_;
v___y_684_ = v___y_712_;
v___y_685_ = v___y_713_;
v___y_686_ = v___y_714_;
v___y_687_ = v___y_715_;
v___y_688_ = v___y_717_;
v___y_689_ = v___y_716_;
v___y_690_ = v___y_718_;
v___y_691_ = v___y_711_;
goto v___jp_680_;
}
}
else
{
if (v___y_711_ == 0)
{
v___y_694_ = v___y_708_;
v___y_695_ = v___y_710_;
v___y_696_ = v___y_709_;
v___y_697_ = v___y_711_;
v___y_698_ = v___y_712_;
v___y_699_ = v___y_713_;
v___y_700_ = v___y_714_;
v___y_701_ = v___y_715_;
v___y_702_ = v___y_717_;
v___y_703_ = v___y_716_;
v___y_704_ = v___y_718_;
v___y_705_ = v___y_712_;
goto v___jp_693_;
}
else
{
v___y_681_ = v___y_708_;
v___y_682_ = v___y_709_;
v___y_683_ = v___y_711_;
v___y_684_ = v___y_712_;
v___y_685_ = v___y_713_;
v___y_686_ = v___y_714_;
v___y_687_ = v___y_715_;
v___y_688_ = v___y_717_;
v___y_689_ = v___y_716_;
v___y_690_ = v___y_718_;
v___y_691_ = v___y_712_;
goto v___jp_680_;
}
}
}
v___jp_720_:
{
if (v_optional_574_ == 0)
{
v___y_708_ = v___y_721_;
v___y_709_ = v___y_722_;
v___y_710_ = v___y_723_;
v___y_711_ = v___y_724_;
v___y_712_ = v___y_731_;
v___y_713_ = v___y_725_;
v___y_714_ = v___y_726_;
v___y_715_ = v___y_727_;
v___y_716_ = v___y_728_;
v___y_717_ = v___y_729_;
v___y_718_ = v___y_730_;
goto v___jp_707_;
}
else
{
if (v_showOptional_470_ == 0)
{
lean_dec_ref(v___y_730_);
lean_dec(v___y_727_);
lean_dec(v___y_726_);
lean_dec(v___y_722_);
lean_dec_ref(v_caption_573_);
lean_dec(v_totalJobs_460_);
lean_dec(v_jobNo_459_);
v___y_444_ = v___y_729_;
goto v___jp_443_;
}
else
{
v___y_708_ = v___y_721_;
v___y_709_ = v___y_722_;
v___y_710_ = v___y_723_;
v___y_711_ = v___y_724_;
v___y_712_ = v___y_731_;
v___y_713_ = v___y_725_;
v___y_714_ = v___y_726_;
v___y_715_ = v___y_727_;
v___y_716_ = v___y_728_;
v___y_717_ = v___y_729_;
v___y_718_ = v___y_730_;
goto v___jp_707_;
}
}
}
v___jp_732_:
{
if (v___y_733_ == 0)
{
if (v___y_741_ == 0)
{
v___y_721_ = v___y_733_;
v___y_722_ = v___y_734_;
v___y_723_ = v___y_735_;
v___y_724_ = v___y_736_;
v___y_725_ = v___y_737_;
v___y_726_ = v___y_738_;
v___y_727_ = v___y_739_;
v___y_728_ = v___y_742_;
v___y_729_ = v___y_743_;
v___y_730_ = v___y_740_;
v___y_731_ = v___y_741_;
goto v___jp_720_;
}
else
{
uint8_t v___x_744_; 
v___x_744_ = l_Lake_instOrdLogLevel_ord(v_outLv_467_, v___y_737_);
if (v___x_744_ == 2)
{
v___y_721_ = v___y_733_;
v___y_722_ = v___y_734_;
v___y_723_ = v___y_735_;
v___y_724_ = v___y_736_;
v___y_725_ = v___y_737_;
v___y_726_ = v___y_738_;
v___y_727_ = v___y_739_;
v___y_728_ = v___y_742_;
v___y_729_ = v___y_743_;
v___y_730_ = v___y_740_;
v___y_731_ = v___y_733_;
goto v___jp_720_;
}
else
{
v___y_721_ = v___y_733_;
v___y_722_ = v___y_734_;
v___y_723_ = v___y_735_;
v___y_724_ = v___y_736_;
v___y_725_ = v___y_737_;
v___y_726_ = v___y_738_;
v___y_727_ = v___y_739_;
v___y_728_ = v___y_742_;
v___y_729_ = v___y_743_;
v___y_730_ = v___y_740_;
v___y_731_ = v___y_741_;
goto v___jp_720_;
}
}
}
else
{
if (v_optional_574_ == 0)
{
lean_object* v_jobNo_745_; lean_object* v_totalJobs_746_; uint8_t v_wantsRebuild_747_; lean_object* v_failures_748_; lean_object* v_resetCtrl_749_; lean_object* v_lastUpdate_750_; lean_object* v_spinnerIdx_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_759_; 
v_jobNo_745_ = lean_ctor_get(v___y_743_, 0);
v_totalJobs_746_ = lean_ctor_get(v___y_743_, 1);
v_wantsRebuild_747_ = lean_ctor_get_uint8(v___y_743_, sizeof(void*)*6);
v_failures_748_ = lean_ctor_get(v___y_743_, 2);
v_resetCtrl_749_ = lean_ctor_get(v___y_743_, 3);
v_lastUpdate_750_ = lean_ctor_get(v___y_743_, 4);
v_spinnerIdx_751_ = lean_ctor_get(v___y_743_, 5);
v_isSharedCheck_759_ = !lean_is_exclusive(v___y_743_);
if (v_isSharedCheck_759_ == 0)
{
v___x_753_ = v___y_743_;
v_isShared_754_ = v_isSharedCheck_759_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_spinnerIdx_751_);
lean_inc(v_lastUpdate_750_);
lean_inc(v_resetCtrl_749_);
lean_inc(v_failures_748_);
lean_inc(v_totalJobs_746_);
lean_inc(v_jobNo_745_);
lean_dec(v___y_743_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_759_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_755_; lean_object* v___x_757_; 
lean_inc_ref(v_caption_573_);
v___x_755_ = lean_array_push(v_failures_748_, v_caption_573_);
if (v_isShared_754_ == 0)
{
lean_ctor_set(v___x_753_, 2, v___x_755_);
v___x_757_ = v___x_753_;
goto v_reusejp_756_;
}
else
{
lean_object* v_reuseFailAlloc_758_; 
v_reuseFailAlloc_758_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_758_, 0, v_jobNo_745_);
lean_ctor_set(v_reuseFailAlloc_758_, 1, v_totalJobs_746_);
lean_ctor_set(v_reuseFailAlloc_758_, 2, v___x_755_);
lean_ctor_set(v_reuseFailAlloc_758_, 3, v_resetCtrl_749_);
lean_ctor_set(v_reuseFailAlloc_758_, 4, v_lastUpdate_750_);
lean_ctor_set(v_reuseFailAlloc_758_, 5, v_spinnerIdx_751_);
lean_ctor_set_uint8(v_reuseFailAlloc_758_, sizeof(void*)*6, v_wantsRebuild_747_);
v___x_757_ = v_reuseFailAlloc_758_;
goto v_reusejp_756_;
}
v_reusejp_756_:
{
v___y_721_ = v___y_733_;
v___y_722_ = v___y_734_;
v___y_723_ = v___y_735_;
v___y_724_ = v___y_736_;
v___y_725_ = v___y_737_;
v___y_726_ = v___y_738_;
v___y_727_ = v___y_739_;
v___y_728_ = v___y_742_;
v___y_729_ = v___x_757_;
v___y_730_ = v___y_740_;
v___y_731_ = v___y_733_;
goto v___jp_720_;
}
}
}
else
{
v___y_721_ = v___y_733_;
v___y_722_ = v___y_734_;
v___y_723_ = v___y_735_;
v___y_724_ = v___y_736_;
v___y_725_ = v___y_737_;
v___y_726_ = v___y_738_;
v___y_727_ = v___y_739_;
v___y_728_ = v___y_742_;
v___y_729_ = v___y_743_;
v___y_730_ = v___y_740_;
v___y_731_ = v___y_733_;
goto v___jp_720_;
}
}
}
v___jp_760_:
{
if (v___y_768_ == 0)
{
v___y_733_ = v___y_761_;
v___y_734_ = v___y_762_;
v___y_735_ = v___y_763_;
v___y_736_ = v___y_770_;
v___y_737_ = v___y_764_;
v___y_738_ = v___y_765_;
v___y_739_ = v___y_766_;
v___y_740_ = v___y_767_;
v___y_741_ = v___y_769_;
v___y_742_ = v_a_440_;
v___y_743_ = v_a_441_;
goto v___jp_732_;
}
else
{
if (v_wantsRebuild_461_ == 0)
{
lean_object* v___x_772_; uint8_t v_isShared_773_; uint8_t v_isSharedCheck_777_; 
lean_inc(v_spinnerIdx_465_);
lean_inc(v_lastUpdate_464_);
lean_inc_ref(v_resetCtrl_463_);
lean_inc_ref(v_failures_462_);
v_isSharedCheck_777_ = !lean_is_exclusive(v_a_441_);
if (v_isSharedCheck_777_ == 0)
{
lean_object* v_unused_778_; lean_object* v_unused_779_; lean_object* v_unused_780_; lean_object* v_unused_781_; lean_object* v_unused_782_; lean_object* v_unused_783_; 
v_unused_778_ = lean_ctor_get(v_a_441_, 5);
lean_dec(v_unused_778_);
v_unused_779_ = lean_ctor_get(v_a_441_, 4);
lean_dec(v_unused_779_);
v_unused_780_ = lean_ctor_get(v_a_441_, 3);
lean_dec(v_unused_780_);
v_unused_781_ = lean_ctor_get(v_a_441_, 2);
lean_dec(v_unused_781_);
v_unused_782_ = lean_ctor_get(v_a_441_, 1);
lean_dec(v_unused_782_);
v_unused_783_ = lean_ctor_get(v_a_441_, 0);
lean_dec(v_unused_783_);
v___x_772_ = v_a_441_;
v_isShared_773_ = v_isSharedCheck_777_;
goto v_resetjp_771_;
}
else
{
lean_dec(v_a_441_);
v___x_772_ = lean_box(0);
v_isShared_773_ = v_isSharedCheck_777_;
goto v_resetjp_771_;
}
v_resetjp_771_:
{
lean_object* v___x_775_; 
lean_inc(v_totalJobs_460_);
lean_inc(v_jobNo_459_);
if (v_isShared_773_ == 0)
{
v___x_775_ = v___x_772_;
goto v_reusejp_774_;
}
else
{
lean_object* v_reuseFailAlloc_776_; 
v_reuseFailAlloc_776_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_776_, 0, v_jobNo_459_);
lean_ctor_set(v_reuseFailAlloc_776_, 1, v_totalJobs_460_);
lean_ctor_set(v_reuseFailAlloc_776_, 2, v_failures_462_);
lean_ctor_set(v_reuseFailAlloc_776_, 3, v_resetCtrl_463_);
lean_ctor_set(v_reuseFailAlloc_776_, 4, v_lastUpdate_464_);
lean_ctor_set(v_reuseFailAlloc_776_, 5, v_spinnerIdx_465_);
v___x_775_ = v_reuseFailAlloc_776_;
goto v_reusejp_774_;
}
v_reusejp_774_:
{
lean_ctor_set_uint8(v___x_775_, sizeof(void*)*6, v___y_768_);
v___y_733_ = v___y_761_;
v___y_734_ = v___y_762_;
v___y_735_ = v___y_763_;
v___y_736_ = v___y_770_;
v___y_737_ = v___y_764_;
v___y_738_ = v___y_765_;
v___y_739_ = v___y_766_;
v___y_740_ = v___y_767_;
v___y_741_ = v___y_769_;
v___y_742_ = v_a_440_;
v___y_743_ = v___x_775_;
goto v___jp_732_;
}
}
}
else
{
v___y_733_ = v___y_761_;
v___y_734_ = v___y_762_;
v___y_735_ = v___y_763_;
v___y_736_ = v___y_770_;
v___y_737_ = v___y_764_;
v___y_738_ = v___y_765_;
v___y_739_ = v___y_766_;
v___y_740_ = v___y_767_;
v___y_741_ = v___y_769_;
v___y_742_ = v_a_440_;
v___y_743_ = v_a_441_;
goto v___jp_732_;
}
}
}
v___jp_784_:
{
uint8_t v___x_795_; 
v___x_795_ = lean_strict_and(v___y_793_, v___y_794_);
if (v___y_790_ == 0)
{
v___y_761_ = v___x_795_;
v___y_762_ = v___y_786_;
v___y_763_ = v___y_785_;
v___y_764_ = v___y_787_;
v___y_765_ = v___y_788_;
v___y_766_ = v___y_789_;
v___y_767_ = v___y_791_;
v___y_768_ = v___y_792_;
v___y_769_ = v___y_793_;
v___y_770_ = v___y_790_;
goto v___jp_760_;
}
else
{
if (v___x_795_ == 0)
{
v___y_761_ = v___x_795_;
v___y_762_ = v___y_786_;
v___y_763_ = v___y_785_;
v___y_764_ = v___y_787_;
v___y_765_ = v___y_788_;
v___y_766_ = v___y_789_;
v___y_767_ = v___y_791_;
v___y_768_ = v___y_792_;
v___y_769_ = v___y_793_;
v___y_770_ = v___y_790_;
goto v___jp_760_;
}
else
{
uint8_t v___x_796_; 
v___x_796_ = 0;
v___y_761_ = v___x_795_;
v___y_762_ = v___y_786_;
v___y_763_ = v___y_785_;
v___y_764_ = v___y_787_;
v___y_765_ = v___y_788_;
v___y_766_ = v___y_789_;
v___y_767_ = v___y_791_;
v___y_768_ = v___y_792_;
v___y_769_ = v___y_793_;
v___y_770_ = v___x_796_;
goto v___jp_760_;
}
}
}
v___jp_797_:
{
uint8_t v___x_807_; 
v___x_807_ = l_Lake_instOrdLogLevel_ord(v_failLv_468_, v___y_800_);
if (v___x_807_ == 2)
{
uint8_t v___x_808_; 
v___x_808_ = 0;
v___y_785_ = v___y_799_;
v___y_786_ = v___y_798_;
v___y_787_ = v___y_800_;
v___y_788_ = v___y_801_;
v___y_789_ = v___y_802_;
v___y_790_ = v___y_803_;
v___y_791_ = v___y_804_;
v___y_792_ = v___y_805_;
v___y_793_ = v___y_806_;
v___y_794_ = v___x_808_;
goto v___jp_784_;
}
else
{
uint8_t v___x_809_; 
v___x_809_ = 1;
v___y_785_ = v___y_799_;
v___y_786_ = v___y_798_;
v___y_787_ = v___y_800_;
v___y_788_ = v___y_801_;
v___y_789_ = v___y_802_;
v___y_790_ = v___y_803_;
v___y_791_ = v___y_804_;
v___y_792_ = v___y_805_;
v___y_793_ = v___y_806_;
v___y_794_ = v___x_809_;
goto v___jp_784_;
}
}
v___jp_810_:
{
lean_object* v_log_812_; uint8_t v_action_813_; uint8_t v_wantsRebuild_814_; uint8_t v_canceled_815_; lean_object* v_buildTime_816_; uint8_t v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; uint8_t v___x_820_; 
v_log_812_ = lean_ctor_get(v___y_811_, 0);
lean_inc_ref(v_log_812_);
v_action_813_ = lean_ctor_get_uint8(v___y_811_, sizeof(void*)*3);
v_wantsRebuild_814_ = lean_ctor_get_uint8(v___y_811_, sizeof(void*)*3 + 1);
v_canceled_815_ = lean_ctor_get_uint8(v___y_811_, sizeof(void*)*3 + 2);
v_buildTime_816_ = lean_ctor_get(v___y_811_, 2);
lean_inc(v_buildTime_816_);
lean_dec_ref(v___y_811_);
v___x_817_ = l_Lake_Log_maxLv(v_log_812_);
v___x_818_ = lean_array_get_size(v_log_812_);
v___x_819_ = lean_unsigned_to_nat(0u);
v___x_820_ = lean_nat_dec_eq(v___x_818_, v___x_819_);
if (v___x_820_ == 0)
{
uint8_t v___x_821_; 
v___x_821_ = 1;
v___y_798_ = v___x_819_;
v___y_799_ = v_action_813_;
v___y_800_ = v___x_817_;
v___y_801_ = v_buildTime_816_;
v___y_802_ = v___x_818_;
v___y_803_ = v_canceled_815_;
v___y_804_ = v_log_812_;
v___y_805_ = v_wantsRebuild_814_;
v___y_806_ = v___x_821_;
goto v___jp_797_;
}
else
{
uint8_t v___x_822_; 
v___x_822_ = 0;
v___y_798_ = v___x_819_;
v___y_799_ = v_action_813_;
v___y_800_ = v___x_817_;
v___y_801_ = v_buildTime_816_;
v___y_802_ = v___x_818_;
v___y_803_ = v_canceled_815_;
v___y_804_ = v_log_812_;
v___y_805_ = v_wantsRebuild_814_;
v___y_806_ = v___x_822_;
goto v___jp_797_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___boxed(lean_object* v_job_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_){
_start:
{
lean_object* v_res_829_; 
v_res_829_ = l___private_Lake_Build_Run_0__Lake_Monitor_reportJob(v_job_825_, v_a_826_, v_a_827_);
lean_dec_ref(v_a_826_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0(lean_object* v_out_830_, uint8_t v___y_831_, uint8_t v_useAnsi_832_, lean_object* v_as_833_, size_t v_i_834_, size_t v_stop_835_, lean_object* v_b_836_, lean_object* v___y_837_, lean_object* v___y_838_){
_start:
{
lean_object* v___x_840_; 
v___x_840_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___redArg(v_out_830_, v___y_831_, v_useAnsi_832_, v_as_833_, v_i_834_, v_stop_835_, v_b_836_, v___y_838_);
return v___x_840_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0___boxed(lean_object* v_out_841_, lean_object* v___y_842_, lean_object* v_useAnsi_843_, lean_object* v_as_844_, lean_object* v_i_845_, lean_object* v_stop_846_, lean_object* v_b_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_){
_start:
{
uint8_t v___y_15072__boxed_851_; uint8_t v_useAnsi_15073__boxed_852_; size_t v_i_boxed_853_; size_t v_stop_boxed_854_; lean_object* v_res_855_; 
v___y_15072__boxed_851_ = lean_unbox(v___y_842_);
v_useAnsi_15073__boxed_852_ = lean_unbox(v_useAnsi_843_);
v_i_boxed_853_ = lean_unbox_usize(v_i_845_);
lean_dec(v_i_845_);
v_stop_boxed_854_ = lean_unbox_usize(v_stop_846_);
lean_dec(v_stop_846_);
v_res_855_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_reportJob_spec__0(v_out_841_, v___y_15072__boxed_851_, v_useAnsi_15073__boxed_852_, v_as_844_, v_i_boxed_853_, v_stop_boxed_854_, v_b_847_, v___y_848_, v___y_849_);
lean_dec_ref(v___y_848_);
lean_dec_ref(v_as_844_);
return v_res_855_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue(lean_object* v_a_858_, lean_object* v_a_859_){
_start:
{
lean_object* v_jobs_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v_jobNo_865_; lean_object* v_totalJobs_866_; uint8_t v_wantsRebuild_867_; lean_object* v_failures_868_; lean_object* v_resetCtrl_869_; lean_object* v_lastUpdate_870_; lean_object* v_spinnerIdx_871_; lean_object* v___x_873_; uint8_t v_isShared_874_; uint8_t v_isSharedCheck_881_; 
v_jobs_861_ = lean_ctor_get(v_a_858_, 0);
v___x_862_ = lean_st_ref_take(v_jobs_861_);
v___x_863_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0));
v___x_864_ = lean_st_ref_put(v_jobs_861_, v___x_863_);
v_jobNo_865_ = lean_ctor_get(v_a_859_, 0);
v_totalJobs_866_ = lean_ctor_get(v_a_859_, 1);
v_wantsRebuild_867_ = lean_ctor_get_uint8(v_a_859_, sizeof(void*)*6);
v_failures_868_ = lean_ctor_get(v_a_859_, 2);
v_resetCtrl_869_ = lean_ctor_get(v_a_859_, 3);
v_lastUpdate_870_ = lean_ctor_get(v_a_859_, 4);
v_spinnerIdx_871_ = lean_ctor_get(v_a_859_, 5);
v_isSharedCheck_881_ = !lean_is_exclusive(v_a_859_);
if (v_isSharedCheck_881_ == 0)
{
v___x_873_ = v_a_859_;
v_isShared_874_ = v_isSharedCheck_881_;
goto v_resetjp_872_;
}
else
{
lean_inc(v_spinnerIdx_871_);
lean_inc(v_lastUpdate_870_);
lean_inc(v_resetCtrl_869_);
lean_inc(v_failures_868_);
lean_inc(v_totalJobs_866_);
lean_inc(v_jobNo_865_);
lean_dec(v_a_859_);
v___x_873_ = lean_box(0);
v_isShared_874_ = v_isSharedCheck_881_;
goto v_resetjp_872_;
}
v_resetjp_872_:
{
lean_object* v___x_875_; lean_object* v___x_876_; lean_object* v___x_878_; 
v___x_875_ = lean_array_get_size(v___x_862_);
v___x_876_ = lean_nat_add(v_totalJobs_866_, v___x_875_);
lean_dec(v_totalJobs_866_);
if (v_isShared_874_ == 0)
{
lean_ctor_set(v___x_873_, 1, v___x_876_);
v___x_878_ = v___x_873_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_880_; 
v_reuseFailAlloc_880_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_880_, 0, v_jobNo_865_);
lean_ctor_set(v_reuseFailAlloc_880_, 1, v___x_876_);
lean_ctor_set(v_reuseFailAlloc_880_, 2, v_failures_868_);
lean_ctor_set(v_reuseFailAlloc_880_, 3, v_resetCtrl_869_);
lean_ctor_set(v_reuseFailAlloc_880_, 4, v_lastUpdate_870_);
lean_ctor_set(v_reuseFailAlloc_880_, 5, v_spinnerIdx_871_);
lean_ctor_set_uint8(v_reuseFailAlloc_880_, sizeof(void*)*6, v_wantsRebuild_867_);
v___x_878_ = v_reuseFailAlloc_880_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
lean_object* v___x_879_; 
v___x_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_879_, 0, v___x_862_);
lean_ctor_set(v___x_879_, 1, v___x_878_);
return v___x_879_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___boxed(lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v_res_885_; 
v_res_885_ = l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue(v_a_882_, v_a_883_);
lean_dec_ref(v_a_882_);
return v_res_885_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0(lean_object* v_as_886_, size_t v_i_887_, size_t v_stop_888_, lean_object* v_b_889_, lean_object* v___y_890_, lean_object* v___y_891_){
_start:
{
lean_object* v_fst_894_; lean_object* v_snd_895_; uint8_t v___x_899_; 
v___x_899_ = lean_usize_dec_eq(v_i_887_, v_stop_888_);
if (v___x_899_ == 0)
{
lean_object* v_fst_900_; lean_object* v_snd_901_; lean_object* v___x_902_; lean_object* v_task_903_; uint8_t v___x_904_; 
v_fst_900_ = lean_ctor_get(v_b_889_, 0);
v_snd_901_ = lean_ctor_get(v_b_889_, 1);
v___x_902_ = lean_array_uget_borrowed(v_as_886_, v_i_887_);
v_task_903_ = lean_ctor_get(v___x_902_, 0);
v___x_904_ = lean_io_get_task_state(v_task_903_);
switch(v___x_904_)
{
case 0:
{
lean_object* v___x_906_; uint8_t v_isShared_907_; uint8_t v_isSharedCheck_912_; 
lean_inc(v_snd_901_);
lean_inc(v_fst_900_);
v_isSharedCheck_912_ = !lean_is_exclusive(v_b_889_);
if (v_isSharedCheck_912_ == 0)
{
lean_object* v_unused_913_; lean_object* v_unused_914_; 
v_unused_913_ = lean_ctor_get(v_b_889_, 1);
lean_dec(v_unused_913_);
v_unused_914_ = lean_ctor_get(v_b_889_, 0);
lean_dec(v_unused_914_);
v___x_906_ = v_b_889_;
v_isShared_907_ = v_isSharedCheck_912_;
goto v_resetjp_905_;
}
else
{
lean_dec(v_b_889_);
v___x_906_ = lean_box(0);
v_isShared_907_ = v_isSharedCheck_912_;
goto v_resetjp_905_;
}
v_resetjp_905_:
{
lean_object* v___x_908_; lean_object* v___x_910_; 
lean_inc(v___x_902_);
v___x_908_ = lean_array_push(v_snd_901_, v___x_902_);
if (v_isShared_907_ == 0)
{
lean_ctor_set(v___x_906_, 1, v___x_908_);
v___x_910_ = v___x_906_;
goto v_reusejp_909_;
}
else
{
lean_object* v_reuseFailAlloc_911_; 
v_reuseFailAlloc_911_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_911_, 0, v_fst_900_);
lean_ctor_set(v_reuseFailAlloc_911_, 1, v___x_908_);
v___x_910_ = v_reuseFailAlloc_911_;
goto v_reusejp_909_;
}
v_reusejp_909_:
{
v_fst_894_ = v___x_910_;
v_snd_895_ = v___y_891_;
goto v___jp_893_;
}
}
}
case 1:
{
lean_object* v___x_916_; uint8_t v_isShared_917_; uint8_t v_isSharedCheck_923_; 
lean_inc(v_snd_901_);
lean_inc(v_fst_900_);
v_isSharedCheck_923_ = !lean_is_exclusive(v_b_889_);
if (v_isSharedCheck_923_ == 0)
{
lean_object* v_unused_924_; lean_object* v_unused_925_; 
v_unused_924_ = lean_ctor_get(v_b_889_, 1);
lean_dec(v_unused_924_);
v_unused_925_ = lean_ctor_get(v_b_889_, 0);
lean_dec(v_unused_925_);
v___x_916_ = v_b_889_;
v_isShared_917_ = v_isSharedCheck_923_;
goto v_resetjp_915_;
}
else
{
lean_dec(v_b_889_);
v___x_916_ = lean_box(0);
v_isShared_917_ = v_isSharedCheck_923_;
goto v_resetjp_915_;
}
v_resetjp_915_:
{
lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_921_; 
lean_inc_n(v___x_902_, 2);
v___x_918_ = lean_array_push(v_fst_900_, v___x_902_);
v___x_919_ = lean_array_push(v_snd_901_, v___x_902_);
if (v_isShared_917_ == 0)
{
lean_ctor_set(v___x_916_, 1, v___x_919_);
lean_ctor_set(v___x_916_, 0, v___x_918_);
v___x_921_ = v___x_916_;
goto v_reusejp_920_;
}
else
{
lean_object* v_reuseFailAlloc_922_; 
v_reuseFailAlloc_922_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_922_, 0, v___x_918_);
lean_ctor_set(v_reuseFailAlloc_922_, 1, v___x_919_);
v___x_921_ = v_reuseFailAlloc_922_;
goto v_reusejp_920_;
}
v_reusejp_920_:
{
v_fst_894_ = v___x_921_;
v_snd_895_ = v___y_891_;
goto v___jp_893_;
}
}
}
default: 
{
lean_object* v___x_926_; lean_object* v_snd_927_; lean_object* v_jobNo_928_; lean_object* v_totalJobs_929_; uint8_t v_wantsRebuild_930_; lean_object* v_failures_931_; lean_object* v_resetCtrl_932_; lean_object* v_lastUpdate_933_; lean_object* v_spinnerIdx_934_; lean_object* v___x_936_; uint8_t v_isShared_937_; uint8_t v_isSharedCheck_943_; 
lean_inc(v___x_902_);
v___x_926_ = l___private_Lake_Build_Run_0__Lake_Monitor_reportJob(v___x_902_, v___y_890_, v___y_891_);
v_snd_927_ = lean_ctor_get(v___x_926_, 1);
lean_inc(v_snd_927_);
lean_dec_ref(v___x_926_);
v_jobNo_928_ = lean_ctor_get(v_snd_927_, 0);
v_totalJobs_929_ = lean_ctor_get(v_snd_927_, 1);
v_wantsRebuild_930_ = lean_ctor_get_uint8(v_snd_927_, sizeof(void*)*6);
v_failures_931_ = lean_ctor_get(v_snd_927_, 2);
v_resetCtrl_932_ = lean_ctor_get(v_snd_927_, 3);
v_lastUpdate_933_ = lean_ctor_get(v_snd_927_, 4);
v_spinnerIdx_934_ = lean_ctor_get(v_snd_927_, 5);
v_isSharedCheck_943_ = !lean_is_exclusive(v_snd_927_);
if (v_isSharedCheck_943_ == 0)
{
v___x_936_ = v_snd_927_;
v_isShared_937_ = v_isSharedCheck_943_;
goto v_resetjp_935_;
}
else
{
lean_inc(v_spinnerIdx_934_);
lean_inc(v_lastUpdate_933_);
lean_inc(v_resetCtrl_932_);
lean_inc(v_failures_931_);
lean_inc(v_totalJobs_929_);
lean_inc(v_jobNo_928_);
lean_dec(v_snd_927_);
v___x_936_ = lean_box(0);
v_isShared_937_ = v_isSharedCheck_943_;
goto v_resetjp_935_;
}
v_resetjp_935_:
{
lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_941_; 
v___x_938_ = lean_unsigned_to_nat(1u);
v___x_939_ = lean_nat_add(v_jobNo_928_, v___x_938_);
lean_dec(v_jobNo_928_);
if (v_isShared_937_ == 0)
{
lean_ctor_set(v___x_936_, 0, v___x_939_);
v___x_941_ = v___x_936_;
goto v_reusejp_940_;
}
else
{
lean_object* v_reuseFailAlloc_942_; 
v_reuseFailAlloc_942_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_942_, 0, v___x_939_);
lean_ctor_set(v_reuseFailAlloc_942_, 1, v_totalJobs_929_);
lean_ctor_set(v_reuseFailAlloc_942_, 2, v_failures_931_);
lean_ctor_set(v_reuseFailAlloc_942_, 3, v_resetCtrl_932_);
lean_ctor_set(v_reuseFailAlloc_942_, 4, v_lastUpdate_933_);
lean_ctor_set(v_reuseFailAlloc_942_, 5, v_spinnerIdx_934_);
lean_ctor_set_uint8(v_reuseFailAlloc_942_, sizeof(void*)*6, v_wantsRebuild_930_);
v___x_941_ = v_reuseFailAlloc_942_;
goto v_reusejp_940_;
}
v_reusejp_940_:
{
v_fst_894_ = v_b_889_;
v_snd_895_ = v___x_941_;
goto v___jp_893_;
}
}
}
}
}
else
{
lean_object* v___x_944_; 
v___x_944_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_944_, 0, v_b_889_);
lean_ctor_set(v___x_944_, 1, v___y_891_);
return v___x_944_;
}
v___jp_893_:
{
size_t v___x_896_; size_t v___x_897_; 
v___x_896_ = ((size_t)1ULL);
v___x_897_ = lean_usize_add(v_i_887_, v___x_896_);
v_i_887_ = v___x_897_;
v_b_889_ = v_fst_894_;
v___y_891_ = v_snd_895_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0___boxed(lean_object* v_as_945_, lean_object* v_i_946_, lean_object* v_stop_947_, lean_object* v_b_948_, lean_object* v___y_949_, lean_object* v___y_950_, lean_object* v___y_951_){
_start:
{
size_t v_i_boxed_952_; size_t v_stop_boxed_953_; lean_object* v_res_954_; 
v_i_boxed_952_ = lean_unbox_usize(v_i_946_);
lean_dec(v_i_946_);
v_stop_boxed_953_ = lean_unbox_usize(v_stop_947_);
lean_dec(v_stop_947_);
v_res_954_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0(v_as_945_, v_i_boxed_952_, v_stop_boxed_953_, v_b_948_, v___y_949_, v___y_950_);
lean_dec_ref(v___y_949_);
lean_dec_ref(v_as_945_);
return v_res_954_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs(lean_object* v_new_957_, lean_object* v_unfinished_958_, lean_object* v_a_959_, lean_object* v_a_960_){
_start:
{
lean_object* v___x_962_; lean_object* v___y_964_; lean_object* v_fst_965_; lean_object* v_snd_966_; lean_object* v___x_972_; lean_object* v___x_973_; uint8_t v___x_974_; 
v___x_962_ = lean_unsigned_to_nat(0u);
v___x_972_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs___closed__0));
v___x_973_ = lean_array_get_size(v_unfinished_958_);
v___x_974_ = lean_nat_dec_lt(v___x_962_, v___x_973_);
if (v___x_974_ == 0)
{
lean_object* v___x_975_; 
lean_inc_ref(v_a_960_);
v___x_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_972_);
lean_ctor_set(v___x_975_, 1, v_a_960_);
v___y_964_ = v___x_975_;
v_fst_965_ = v___x_972_;
v_snd_966_ = v_a_960_;
goto v___jp_963_;
}
else
{
size_t v___x_976_; size_t v___x_977_; lean_object* v___x_978_; lean_object* v_fst_979_; lean_object* v_snd_980_; 
v___x_976_ = ((size_t)0ULL);
v___x_977_ = lean_usize_of_nat(v___x_973_);
v___x_978_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0(v_unfinished_958_, v___x_976_, v___x_977_, v___x_972_, v_a_959_, v_a_960_);
v_fst_979_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_fst_979_);
v_snd_980_ = lean_ctor_get(v___x_978_, 1);
lean_inc(v_snd_980_);
v___y_964_ = v___x_978_;
v_fst_965_ = v_fst_979_;
v_snd_966_ = v_snd_980_;
goto v___jp_963_;
}
v___jp_963_:
{
lean_object* v___x_967_; uint8_t v___x_968_; 
v___x_967_ = lean_array_get_size(v_new_957_);
v___x_968_ = lean_nat_dec_lt(v___x_962_, v___x_967_);
if (v___x_968_ == 0)
{
lean_dec_ref(v_snd_966_);
lean_dec_ref(v_fst_965_);
return v___y_964_;
}
else
{
size_t v___x_969_; size_t v___x_970_; lean_object* v___x_971_; 
lean_dec_ref(v___y_964_);
v___x_969_ = ((size_t)0ULL);
v___x_970_ = lean_usize_of_nat(v___x_967_);
v___x_971_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_Monitor_scanJobs_spec__0(v_new_957_, v___x_969_, v___x_970_, v_fst_965_, v_a_959_, v_snd_966_);
return v___x_971_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs___boxed(lean_object* v_new_981_, lean_object* v_unfinished_982_, lean_object* v_a_983_, lean_object* v_a_984_, lean_object* v_a_985_){
_start:
{
lean_object* v_res_986_; 
v_res_986_ = l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs(v_new_981_, v_unfinished_982_, v_a_983_, v_a_984_);
lean_dec_ref(v_a_983_);
lean_dec_ref(v_unfinished_982_);
lean_dec_ref(v_new_981_);
return v_res_986_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_sleep(lean_object* v_a_987_, lean_object* v_a_988_){
_start:
{
lean_object* v___y_991_; lean_object* v___x_1009_; lean_object* v_lastUpdate_1010_; lean_object* v_updateFrequency_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; uint8_t v___x_1015_; 
v___x_1009_ = lean_io_mono_ms_now();
v_lastUpdate_1010_ = lean_ctor_get(v_a_988_, 4);
v_updateFrequency_1011_ = lean_ctor_get(v_a_987_, 2);
v___x_1012_ = lean_nat_sub(v___x_1009_, v_lastUpdate_1010_);
lean_dec(v___x_1009_);
v___x_1013_ = lean_nat_sub(v_updateFrequency_1011_, v___x_1012_);
lean_dec(v___x_1012_);
v___x_1014_ = lean_unsigned_to_nat(0u);
v___x_1015_ = lean_nat_dec_lt(v___x_1014_, v___x_1013_);
if (v___x_1015_ == 0)
{
lean_dec(v___x_1013_);
v___y_991_ = v_a_988_;
goto v___jp_990_;
}
else
{
uint32_t v___x_1016_; lean_object* v___x_1017_; 
v___x_1016_ = lean_uint32_of_nat(v___x_1013_);
lean_dec(v___x_1013_);
v___x_1017_ = l_IO_sleep(v___x_1016_);
v___y_991_ = v_a_988_;
goto v___jp_990_;
}
v___jp_990_:
{
lean_object* v___x_992_; lean_object* v_jobNo_993_; lean_object* v_totalJobs_994_; uint8_t v_wantsRebuild_995_; lean_object* v_failures_996_; lean_object* v_resetCtrl_997_; lean_object* v_spinnerIdx_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1007_; 
v___x_992_ = lean_io_mono_ms_now();
v_jobNo_993_ = lean_ctor_get(v___y_991_, 0);
v_totalJobs_994_ = lean_ctor_get(v___y_991_, 1);
v_wantsRebuild_995_ = lean_ctor_get_uint8(v___y_991_, sizeof(void*)*6);
v_failures_996_ = lean_ctor_get(v___y_991_, 2);
v_resetCtrl_997_ = lean_ctor_get(v___y_991_, 3);
v_spinnerIdx_998_ = lean_ctor_get(v___y_991_, 5);
v_isSharedCheck_1007_ = !lean_is_exclusive(v___y_991_);
if (v_isSharedCheck_1007_ == 0)
{
lean_object* v_unused_1008_; 
v_unused_1008_ = lean_ctor_get(v___y_991_, 4);
lean_dec(v_unused_1008_);
v___x_1000_ = v___y_991_;
v_isShared_1001_ = v_isSharedCheck_1007_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_spinnerIdx_998_);
lean_inc(v_resetCtrl_997_);
lean_inc(v_failures_996_);
lean_inc(v_totalJobs_994_);
lean_inc(v_jobNo_993_);
lean_dec(v___y_991_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1007_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1002_; lean_object* v___x_1004_; 
v___x_1002_ = lean_box(0);
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 4, v___x_992_);
v___x_1004_ = v___x_1000_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1006_; 
v_reuseFailAlloc_1006_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1006_, 0, v_jobNo_993_);
lean_ctor_set(v_reuseFailAlloc_1006_, 1, v_totalJobs_994_);
lean_ctor_set(v_reuseFailAlloc_1006_, 2, v_failures_996_);
lean_ctor_set(v_reuseFailAlloc_1006_, 3, v_resetCtrl_997_);
lean_ctor_set(v_reuseFailAlloc_1006_, 4, v___x_992_);
lean_ctor_set(v_reuseFailAlloc_1006_, 5, v_spinnerIdx_998_);
lean_ctor_set_uint8(v_reuseFailAlloc_1006_, sizeof(void*)*6, v_wantsRebuild_995_);
v___x_1004_ = v_reuseFailAlloc_1006_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
lean_object* v___x_1005_; 
v___x_1005_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1005_, 0, v___x_1002_);
lean_ctor_set(v___x_1005_, 1, v___x_1004_);
return v___x_1005_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_sleep___boxed(lean_object* v_a_1018_, lean_object* v_a_1019_, lean_object* v_a_1020_){
_start:
{
lean_object* v_res_1021_; 
v_res_1021_ = l___private_Lake_Build_Run_0__Lake_Monitor_sleep(v_a_1018_, v_a_1019_);
lean_dec_ref(v_a_1018_);
return v_res_1021_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_loop(lean_object* v_new_1022_, lean_object* v_unfinished_1023_, lean_object* v_a_1024_, lean_object* v_a_1025_){
_start:
{
lean_object* v___x_1027_; lean_object* v_fst_1028_; lean_object* v_snd_1029_; lean_object* v_fst_1030_; lean_object* v_snd_1031_; lean_object* v___y_1033_; lean_object* v___y_1034_; uint8_t v_failFast_1060_; 
v___x_1027_ = l___private_Lake_Build_Run_0__Lake_Monitor_scanJobs(v_new_1022_, v_unfinished_1023_, v_a_1024_, v_a_1025_);
lean_dec_ref(v_unfinished_1023_);
lean_dec_ref(v_new_1022_);
v_fst_1028_ = lean_ctor_get(v___x_1027_, 0);
lean_inc(v_fst_1028_);
v_snd_1029_ = lean_ctor_get(v___x_1027_, 1);
lean_inc(v_snd_1029_);
lean_dec_ref(v___x_1027_);
v_fst_1030_ = lean_ctor_get(v_fst_1028_, 0);
lean_inc(v_fst_1030_);
v_snd_1031_ = lean_ctor_get(v_fst_1028_, 1);
lean_inc(v_snd_1031_);
lean_dec(v_fst_1028_);
v_failFast_1060_ = lean_ctor_get_uint8(v_a_1024_, sizeof(void*)*4 + 7);
if (v_failFast_1060_ == 0)
{
v___y_1033_ = v_a_1024_;
v___y_1034_ = v_snd_1029_;
goto v___jp_1032_;
}
else
{
lean_object* v_cancelTk_x3f_1061_; 
v_cancelTk_x3f_1061_ = lean_ctor_get(v_a_1024_, 3);
if (lean_obj_tag(v_cancelTk_x3f_1061_) == 1)
{
lean_object* v_val_1062_; lean_object* v_failures_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; uint8_t v___x_1066_; 
v_val_1062_ = lean_ctor_get(v_cancelTk_x3f_1061_, 0);
v_failures_1063_ = lean_ctor_get(v_snd_1029_, 2);
v___x_1064_ = lean_array_get_size(v_failures_1063_);
v___x_1065_ = lean_unsigned_to_nat(0u);
v___x_1066_ = lean_nat_dec_eq(v___x_1064_, v___x_1065_);
if (v___x_1066_ == 0)
{
lean_object* v___x_1067_; 
v___x_1067_ = l_IO_CancelToken_set(v_val_1062_);
v___y_1033_ = v_a_1024_;
v___y_1034_ = v_snd_1029_;
goto v___jp_1032_;
}
else
{
v___y_1033_ = v_a_1024_;
v___y_1034_ = v_snd_1029_;
goto v___jp_1032_;
}
}
else
{
v___y_1033_ = v_a_1024_;
v___y_1034_ = v_snd_1029_;
goto v___jp_1032_;
}
}
v___jp_1032_:
{
lean_object* v___x_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; 
v___x_1035_ = lean_unsigned_to_nat(0u);
v___x_1036_ = lean_array_get_size(v_snd_1031_);
v___x_1037_ = lean_nat_dec_lt(v___x_1035_, v___x_1036_);
if (v___x_1037_ == 0)
{
lean_object* v___x_1038_; lean_object* v_fst_1039_; lean_object* v_snd_1040_; lean_object* v___x_1042_; uint8_t v_isShared_1043_; uint8_t v_isSharedCheck_1051_; 
lean_dec(v_fst_1030_);
v___x_1038_ = l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue(v___y_1033_, v___y_1034_);
v_fst_1039_ = lean_ctor_get(v___x_1038_, 0);
v_snd_1040_ = lean_ctor_get(v___x_1038_, 1);
v_isSharedCheck_1051_ = !lean_is_exclusive(v___x_1038_);
if (v_isSharedCheck_1051_ == 0)
{
v___x_1042_ = v___x_1038_;
v_isShared_1043_ = v_isSharedCheck_1051_;
goto v_resetjp_1041_;
}
else
{
lean_inc(v_snd_1040_);
lean_inc(v_fst_1039_);
lean_dec(v___x_1038_);
v___x_1042_ = lean_box(0);
v_isShared_1043_ = v_isSharedCheck_1051_;
goto v_resetjp_1041_;
}
v_resetjp_1041_:
{
lean_object* v___x_1044_; uint8_t v___x_1045_; 
v___x_1044_ = lean_array_get_size(v_fst_1039_);
v___x_1045_ = lean_nat_dec_lt(v___x_1035_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_object* v___x_1046_; lean_object* v___x_1048_; 
lean_dec(v_fst_1039_);
lean_dec(v_snd_1031_);
v___x_1046_ = lean_box(0);
if (v_isShared_1043_ == 0)
{
lean_ctor_set(v___x_1042_, 0, v___x_1046_);
v___x_1048_ = v___x_1042_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1049_; 
v_reuseFailAlloc_1049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1049_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1049_, 1, v_snd_1040_);
v___x_1048_ = v_reuseFailAlloc_1049_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
return v___x_1048_;
}
}
else
{
lean_del_object(v___x_1042_);
v_new_1022_ = v_fst_1039_;
v_unfinished_1023_ = v_snd_1031_;
v_a_1024_ = v___y_1033_;
v_a_1025_ = v_snd_1040_;
goto _start;
}
}
}
else
{
lean_object* v___x_1052_; lean_object* v_snd_1053_; lean_object* v___x_1054_; lean_object* v_snd_1055_; lean_object* v___x_1056_; lean_object* v_fst_1057_; lean_object* v_snd_1058_; 
v___x_1052_ = l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg(v_fst_1030_, v_snd_1031_, v___y_1033_, v___y_1034_);
lean_dec(v_fst_1030_);
v_snd_1053_ = lean_ctor_get(v___x_1052_, 1);
lean_inc(v_snd_1053_);
lean_dec_ref(v___x_1052_);
v___x_1054_ = l___private_Lake_Build_Run_0__Lake_Monitor_sleep(v___y_1033_, v_snd_1053_);
v_snd_1055_ = lean_ctor_get(v___x_1054_, 1);
lean_inc(v_snd_1055_);
lean_dec_ref(v___x_1054_);
v___x_1056_ = l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue(v___y_1033_, v_snd_1055_);
v_fst_1057_ = lean_ctor_get(v___x_1056_, 0);
lean_inc(v_fst_1057_);
v_snd_1058_ = lean_ctor_get(v___x_1056_, 1);
lean_inc(v_snd_1058_);
lean_dec_ref(v___x_1056_);
v_new_1022_ = v_fst_1057_;
v_unfinished_1023_ = v_snd_1031_;
v_a_1024_ = v___y_1033_;
v_a_1025_ = v_snd_1058_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_loop___boxed(lean_object* v_new_1068_, lean_object* v_unfinished_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_){
_start:
{
lean_object* v_res_1073_; 
v_res_1073_ = l___private_Lake_Build_Run_0__Lake_Monitor_loop(v_new_1068_, v_unfinished_1069_, v_a_1070_, v_a_1071_);
lean_dec_ref(v_a_1070_);
return v_res_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_main(lean_object* v_init_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v_fst_1079_; lean_object* v_snd_1080_; lean_object* v___x_1082_; uint8_t v_isShared_1083_; uint8_t v_isSharedCheck_1149_; 
v___x_1078_ = l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue(v_a_1075_, v_a_1076_);
v_fst_1079_ = lean_ctor_get(v___x_1078_, 0);
v_snd_1080_ = lean_ctor_get(v___x_1078_, 1);
v_isSharedCheck_1149_ = !lean_is_exclusive(v___x_1078_);
if (v_isSharedCheck_1149_ == 0)
{
v___x_1082_ = v___x_1078_;
v_isShared_1083_ = v_isSharedCheck_1149_;
goto v_resetjp_1081_;
}
else
{
lean_inc(v_snd_1080_);
lean_inc(v_fst_1079_);
lean_dec(v___x_1078_);
v___x_1082_ = lean_box(0);
v_isShared_1083_ = v_isSharedCheck_1149_;
goto v_resetjp_1081_;
}
v_resetjp_1081_:
{
lean_object* v___x_1084_; lean_object* v_snd_1085_; lean_object* v___x_1087_; uint8_t v_isShared_1088_; uint8_t v_isSharedCheck_1147_; 
v___x_1084_ = l___private_Lake_Build_Run_0__Lake_Monitor_loop(v_fst_1079_, v_init_1074_, v_a_1075_, v_snd_1080_);
v_snd_1085_ = lean_ctor_get(v___x_1084_, 1);
v_isSharedCheck_1147_ = !lean_is_exclusive(v___x_1084_);
if (v_isSharedCheck_1147_ == 0)
{
lean_object* v_unused_1148_; 
v_unused_1148_ = lean_ctor_get(v___x_1084_, 0);
lean_dec(v_unused_1148_);
v___x_1087_ = v___x_1084_;
v_isShared_1088_ = v_isSharedCheck_1147_;
goto v_resetjp_1086_;
}
else
{
lean_inc(v_snd_1085_);
lean_dec(v___x_1084_);
v___x_1087_ = lean_box(0);
v_isShared_1088_ = v_isSharedCheck_1147_;
goto v_resetjp_1086_;
}
v_resetjp_1086_:
{
lean_object* v_jobNo_1089_; lean_object* v_totalJobs_1090_; uint8_t v_wantsRebuild_1091_; lean_object* v_failures_1092_; lean_object* v_resetCtrl_1093_; lean_object* v_lastUpdate_1094_; lean_object* v_spinnerIdx_1095_; lean_object* v___x_1097_; uint8_t v_isShared_1098_; uint8_t v_isSharedCheck_1146_; 
v_jobNo_1089_ = lean_ctor_get(v_snd_1085_, 0);
v_totalJobs_1090_ = lean_ctor_get(v_snd_1085_, 1);
v_wantsRebuild_1091_ = lean_ctor_get_uint8(v_snd_1085_, sizeof(void*)*6);
v_failures_1092_ = lean_ctor_get(v_snd_1085_, 2);
v_resetCtrl_1093_ = lean_ctor_get(v_snd_1085_, 3);
v_lastUpdate_1094_ = lean_ctor_get(v_snd_1085_, 4);
v_spinnerIdx_1095_ = lean_ctor_get(v_snd_1085_, 5);
v_isSharedCheck_1146_ = !lean_is_exclusive(v_snd_1085_);
if (v_isSharedCheck_1146_ == 0)
{
v___x_1097_ = v_snd_1085_;
v_isShared_1098_ = v_isSharedCheck_1146_;
goto v_resetjp_1096_;
}
else
{
lean_inc(v_spinnerIdx_1095_);
lean_inc(v_lastUpdate_1094_);
lean_inc(v_resetCtrl_1093_);
lean_inc(v_failures_1092_);
lean_inc(v_totalJobs_1090_);
lean_inc(v_jobNo_1089_);
lean_dec(v_snd_1085_);
v___x_1097_ = lean_box(0);
v_isShared_1098_ = v_isSharedCheck_1146_;
goto v_resetjp_1096_;
}
v_resetjp_1096_:
{
lean_object* v___x_1099_; lean_object* v___x_1101_; 
v___x_1099_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
if (v_isShared_1098_ == 0)
{
lean_ctor_set(v___x_1097_, 3, v___x_1099_);
v___x_1101_ = v___x_1097_;
goto v_reusejp_1100_;
}
else
{
lean_object* v_reuseFailAlloc_1145_; 
v_reuseFailAlloc_1145_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v_reuseFailAlloc_1145_, 0, v_jobNo_1089_);
lean_ctor_set(v_reuseFailAlloc_1145_, 1, v_totalJobs_1090_);
lean_ctor_set(v_reuseFailAlloc_1145_, 2, v_failures_1092_);
lean_ctor_set(v_reuseFailAlloc_1145_, 3, v___x_1099_);
lean_ctor_set(v_reuseFailAlloc_1145_, 4, v_lastUpdate_1094_);
lean_ctor_set(v_reuseFailAlloc_1145_, 5, v_spinnerIdx_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1145_, sizeof(void*)*6, v_wantsRebuild_1091_);
v___x_1101_ = v_reuseFailAlloc_1145_;
goto v_reusejp_1100_;
}
v_reusejp_1100_:
{
lean_object* v_val_1103_; lean_object* v___x_1107_; lean_object* v___x_1108_; uint8_t v___x_1109_; 
v___x_1107_ = lean_string_utf8_byte_size(v_resetCtrl_1093_);
v___x_1108_ = lean_unsigned_to_nat(0u);
v___x_1109_ = lean_nat_dec_eq(v___x_1107_, v___x_1108_);
if (v___x_1109_ == 0)
{
lean_object* v_out_1110_; lean_object* v_flush_1111_; lean_object* v_putStr_1112_; lean_object* v___x_1117_; 
lean_del_object(v___x_1082_);
v_out_1110_ = lean_ctor_get(v_a_1075_, 1);
v_flush_1111_ = lean_ctor_get(v_out_1110_, 0);
v_putStr_1112_ = lean_ctor_get(v_out_1110_, 4);
lean_inc_ref(v_putStr_1112_);
lean_inc_ref(v_resetCtrl_1093_);
v___x_1117_ = lean_apply_2(v_putStr_1112_, v_resetCtrl_1093_, lean_box(0));
if (lean_obj_tag(v___x_1117_) == 0)
{
lean_dec_ref_known(v___x_1117_, 1);
lean_dec_ref(v_resetCtrl_1093_);
goto v___jp_1113_;
}
else
{
lean_object* v_a_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1140_; 
v_a_1118_ = lean_ctor_get(v___x_1117_, 0);
v_isSharedCheck_1140_ = !lean_is_exclusive(v___x_1117_);
if (v_isSharedCheck_1140_ == 0)
{
v___x_1120_ = v___x_1117_;
v_isShared_1121_ = v_isSharedCheck_1140_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_a_1118_);
lean_dec(v___x_1117_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1140_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1122_; lean_object* v___x_1123_; lean_object* v___x_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1133_; 
v___x_1122_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1123_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1124_ = lean_unsigned_to_nat(82u);
v___x_1125_ = lean_unsigned_to_nat(4u);
v___x_1126_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_1127_ = lean_io_error_to_string(v_a_1118_);
v___x_1128_ = lean_string_append(v___x_1126_, v___x_1127_);
lean_dec_ref(v___x_1127_);
v___x_1129_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1130_ = lean_string_append(v___x_1128_, v___x_1129_);
v___x_1131_ = l_String_quote(v_resetCtrl_1093_);
if (v_isShared_1121_ == 0)
{
lean_ctor_set_tag(v___x_1120_, 3);
lean_ctor_set(v___x_1120_, 0, v___x_1131_);
v___x_1133_ = v___x_1120_;
goto v_reusejp_1132_;
}
else
{
lean_object* v_reuseFailAlloc_1139_; 
v_reuseFailAlloc_1139_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1139_, 0, v___x_1131_);
v___x_1133_ = v_reuseFailAlloc_1139_;
goto v_reusejp_1132_;
}
v_reusejp_1132_:
{
lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; 
v___x_1134_ = l_Std_Format_defWidth;
v___x_1135_ = l_Std_Format_pretty(v___x_1133_, v___x_1134_, v___x_1108_, v___x_1108_);
v___x_1136_ = lean_string_append(v___x_1130_, v___x_1135_);
lean_dec_ref(v___x_1135_);
v___x_1137_ = l_mkPanicMessageWithDecl(v___x_1122_, v___x_1123_, v___x_1124_, v___x_1125_, v___x_1136_);
lean_dec_ref(v___x_1136_);
v___x_1138_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_1137_);
goto v___jp_1113_;
}
}
}
v___jp_1113_:
{
lean_object* v___x_1114_; 
lean_inc_ref(v_flush_1111_);
v___x_1114_ = lean_apply_1(v_flush_1111_, lean_box(0));
if (lean_obj_tag(v___x_1114_) == 0)
{
lean_object* v_a_1115_; 
v_a_1115_ = lean_ctor_get(v___x_1114_, 0);
lean_inc(v_a_1115_);
lean_dec_ref_known(v___x_1114_, 1);
v_val_1103_ = v_a_1115_;
goto v___jp_1102_;
}
else
{
lean_object* v___x_1116_; 
lean_dec_ref_known(v___x_1114_, 1);
v___x_1116_ = lean_box(0);
v_val_1103_ = v___x_1116_;
goto v___jp_1102_;
}
}
}
else
{
lean_object* v___x_1141_; lean_object* v___x_1143_; 
lean_dec_ref(v_resetCtrl_1093_);
lean_del_object(v___x_1087_);
v___x_1141_ = lean_box(0);
if (v_isShared_1083_ == 0)
{
lean_ctor_set(v___x_1082_, 1, v___x_1101_);
lean_ctor_set(v___x_1082_, 0, v___x_1141_);
v___x_1143_ = v___x_1082_;
goto v_reusejp_1142_;
}
else
{
lean_object* v_reuseFailAlloc_1144_; 
v_reuseFailAlloc_1144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1144_, 0, v___x_1141_);
lean_ctor_set(v_reuseFailAlloc_1144_, 1, v___x_1101_);
v___x_1143_ = v_reuseFailAlloc_1144_;
goto v_reusejp_1142_;
}
v_reusejp_1142_:
{
return v___x_1143_;
}
}
v___jp_1102_:
{
lean_object* v___x_1105_; 
if (v_isShared_1088_ == 0)
{
lean_ctor_set(v___x_1087_, 1, v___x_1101_);
lean_ctor_set(v___x_1087_, 0, v_val_1103_);
v___x_1105_ = v___x_1087_;
goto v_reusejp_1104_;
}
else
{
lean_object* v_reuseFailAlloc_1106_; 
v_reuseFailAlloc_1106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1106_, 0, v_val_1103_);
lean_ctor_set(v_reuseFailAlloc_1106_, 1, v___x_1101_);
v___x_1105_ = v_reuseFailAlloc_1106_;
goto v_reusejp_1104_;
}
v_reusejp_1104_:
{
return v___x_1105_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Monitor_main___boxed(lean_object* v_init_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_){
_start:
{
lean_object* v_res_1154_; 
v_res_1154_ = l___private_Lake_Build_Run_0__Lake_Monitor_main(v_init_1150_, v_a_1151_, v_a_1152_);
lean_dec_ref(v_a_1151_);
return v_res_1154_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Build_Run_0__Lake_MonitorResult_isOk(lean_object* v_self_1155_){
_start:
{
lean_object* v_failures_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; uint8_t v___x_1159_; 
v_failures_1156_ = lean_ctor_get(v_self_1155_, 0);
v___x_1157_ = lean_array_get_size(v_failures_1156_);
v___x_1158_ = lean_unsigned_to_nat(0u);
v___x_1159_ = lean_nat_dec_eq(v___x_1157_, v___x_1158_);
return v___x_1159_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_MonitorResult_isOk___boxed(lean_object* v_self_1160_){
_start:
{
uint8_t v_res_1161_; lean_object* v_r_1162_; 
v_res_1161_ = l___private_Lake_Build_Run_0__Lake_MonitorResult_isOk(v_self_1160_);
lean_dec_ref(v_self_1160_);
v_r_1162_ = lean_box(v_res_1161_);
return v_r_1162_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkMonitorContext(lean_object* v_cfg_1163_, lean_object* v_jobs_1164_, lean_object* v_cancelTk_x3f_1165_){
_start:
{
lean_object* v_toLogConfig_1167_; uint8_t v_failFast_1168_; uint8_t v_verbosity_1169_; uint8_t v_failLv_1170_; uint8_t v_outLv_1171_; uint8_t v_ansiMode_1172_; lean_object* v_out_1173_; lean_object* v___x_1174_; uint8_t v___x_1175_; uint8_t v___x_1176_; lean_object* v___x_1177_; lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; uint8_t v___y_1182_; uint8_t v___y_1183_; uint8_t v___y_1187_; 
v_toLogConfig_1167_ = lean_ctor_get(v_cfg_1163_, 0);
v_failFast_1168_ = lean_ctor_get_uint8(v_cfg_1163_, sizeof(void*)*6 + 3);
v_verbosity_1169_ = lean_ctor_get_uint8(v_cfg_1163_, sizeof(void*)*6 + 4);
v_failLv_1170_ = lean_ctor_get_uint8(v_toLogConfig_1167_, sizeof(void*)*1);
v_outLv_1171_ = lean_ctor_get_uint8(v_toLogConfig_1167_, sizeof(void*)*1 + 1);
v_ansiMode_1172_ = lean_ctor_get_uint8(v_toLogConfig_1167_, sizeof(void*)*1 + 2);
v_out_1173_ = lean_ctor_get(v_toLogConfig_1167_, 0);
v___x_1174_ = l_Lake_OutStream_get(v_out_1173_);
lean_inc_ref(v___x_1174_);
v___x_1175_ = l_Lake_AnsiMode_isEnabled(v___x_1174_, v_ansiMode_1172_);
v___x_1176_ = l_Lake_BuildConfig_showProgress(v_cfg_1163_);
v___x_1177_ = lean_box(v_verbosity_1169_);
v___x_1178_ = lean_obj_tag_nat(v___x_1177_);
lean_dec(v___x_1177_);
v___x_1179_ = lean_unsigned_to_nat(2u);
v___x_1180_ = lean_nat_dec_eq(v___x_1178_, v___x_1179_);
if (v___x_1180_ == 0)
{
uint8_t v___x_1189_; 
v___x_1189_ = 3;
v___y_1187_ = v___x_1189_;
goto v___jp_1186_;
}
else
{
uint8_t v___x_1190_; 
v___x_1190_ = 0;
v___y_1187_ = v___x_1190_;
goto v___jp_1186_;
}
v___jp_1181_:
{
lean_object* v___x_1184_; lean_object* v___x_1185_; 
v___x_1184_ = lean_unsigned_to_nat(100u);
v___x_1185_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v___x_1185_, 0, v_jobs_1164_);
lean_ctor_set(v___x_1185_, 1, v___x_1174_);
lean_ctor_set(v___x_1185_, 2, v___x_1184_);
lean_ctor_set(v___x_1185_, 3, v_cancelTk_x3f_1165_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4, v_outLv_1171_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 1, v_failLv_1170_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 2, v___y_1182_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 3, v___x_1180_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 4, v___x_1175_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 5, v___x_1176_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 6, v___y_1183_);
lean_ctor_set_uint8(v___x_1185_, sizeof(void*)*4 + 7, v_failFast_1168_);
return v___x_1185_;
}
v___jp_1186_:
{
if (v___x_1180_ == 0)
{
if (v___x_1175_ == 0)
{
uint8_t v___x_1188_; 
v___x_1188_ = 1;
v___y_1182_ = v___y_1187_;
v___y_1183_ = v___x_1188_;
goto v___jp_1181_;
}
else
{
v___y_1182_ = v___y_1187_;
v___y_1183_ = v___x_1180_;
goto v___jp_1181_;
}
}
else
{
v___y_1182_ = v___y_1187_;
v___y_1183_ = v___x_1180_;
goto v___jp_1181_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkMonitorContext___boxed(lean_object* v_cfg_1191_, lean_object* v_jobs_1192_, lean_object* v_cancelTk_x3f_1193_, lean_object* v_a_1194_){
_start:
{
lean_object* v_res_1195_; 
v_res_1195_ = l___private_Lake_Build_Run_0__Lake_mkMonitorContext(v_cfg_1191_, v_jobs_1192_, v_cancelTk_x3f_1193_);
lean_dec_ref(v_cfg_1191_);
return v_res_1195_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJobs_x27(lean_object* v_ctx_1196_, lean_object* v_initJobs_1197_, lean_object* v_initFailures_1198_, lean_object* v_resetCtrl_1199_){
_start:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; uint8_t v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v_snd_1206_; lean_object* v_totalJobs_1207_; uint8_t v_wantsRebuild_1208_; lean_object* v_failures_1209_; lean_object* v___x_1210_; 
v___x_1201_ = lean_io_mono_ms_now();
v___x_1202_ = lean_unsigned_to_nat(0u);
v___x_1203_ = 0;
v___x_1204_ = lean_alloc_ctor(0, 6, 1);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1202_);
lean_ctor_set(v___x_1204_, 2, v_initFailures_1198_);
lean_ctor_set(v___x_1204_, 3, v_resetCtrl_1199_);
lean_ctor_set(v___x_1204_, 4, v___x_1201_);
lean_ctor_set(v___x_1204_, 5, v___x_1202_);
lean_ctor_set_uint8(v___x_1204_, sizeof(void*)*6, v___x_1203_);
v___x_1205_ = l___private_Lake_Build_Run_0__Lake_Monitor_main(v_initJobs_1197_, v_ctx_1196_, v___x_1204_);
v_snd_1206_ = lean_ctor_get(v___x_1205_, 1);
lean_inc(v_snd_1206_);
lean_dec_ref(v___x_1205_);
v_totalJobs_1207_ = lean_ctor_get(v_snd_1206_, 1);
lean_inc(v_totalJobs_1207_);
v_wantsRebuild_1208_ = lean_ctor_get_uint8(v_snd_1206_, sizeof(void*)*6);
v_failures_1209_ = lean_ctor_get(v_snd_1206_, 2);
lean_inc_ref(v_failures_1209_);
lean_dec(v_snd_1206_);
v___x_1210_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_1210_, 0, v_failures_1209_);
lean_ctor_set(v___x_1210_, 1, v_totalJobs_1207_);
lean_ctor_set_uint8(v___x_1210_, sizeof(void*)*2, v_wantsRebuild_1208_);
return v___x_1210_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJobs_x27___boxed(lean_object* v_ctx_1211_, lean_object* v_initJobs_1212_, lean_object* v_initFailures_1213_, lean_object* v_resetCtrl_1214_, lean_object* v_a_1215_){
_start:
{
lean_object* v_res_1216_; 
v_res_1216_ = l___private_Lake_Build_Run_0__Lake_monitorJobs_x27(v_ctx_1211_, v_initJobs_1212_, v_initFailures_1213_, v_resetCtrl_1214_);
lean_dec_ref(v_ctx_1211_);
return v_res_1216_;
}
}
LEAN_EXPORT lean_object* l_Lake_monitorJobs(lean_object* v_initJobs_1217_, lean_object* v_jobs_1218_, lean_object* v_out_1219_, uint8_t v_failLv_1220_, uint8_t v_outLv_1221_, uint8_t v_minAction_1222_, uint8_t v_showOptional_1223_, uint8_t v_useAnsi_1224_, uint8_t v_showProgress_1225_, uint8_t v_showTime_1226_, lean_object* v_resetCtrl_1227_, lean_object* v_initFailures_1228_, lean_object* v_updateFrequency_1229_){
_start:
{
uint8_t v___x_1231_; lean_object* v___x_1232_; lean_object* v_ctx_1233_; lean_object* v___x_1234_; 
v___x_1231_ = 0;
v___x_1232_ = lean_box(0);
v_ctx_1233_ = lean_alloc_ctor(0, 4, 8);
lean_ctor_set(v_ctx_1233_, 0, v_jobs_1218_);
lean_ctor_set(v_ctx_1233_, 1, v_out_1219_);
lean_ctor_set(v_ctx_1233_, 2, v_updateFrequency_1229_);
lean_ctor_set(v_ctx_1233_, 3, v___x_1232_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4, v_outLv_1221_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 1, v_failLv_1220_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 2, v_minAction_1222_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 3, v_showOptional_1223_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 4, v_useAnsi_1224_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 5, v_showProgress_1225_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 6, v_showTime_1226_);
lean_ctor_set_uint8(v_ctx_1233_, sizeof(void*)*4 + 7, v___x_1231_);
v___x_1234_ = l___private_Lake_Build_Run_0__Lake_monitorJobs_x27(v_ctx_1233_, v_initJobs_1217_, v_initFailures_1228_, v_resetCtrl_1227_);
lean_dec_ref_known(v_ctx_1233_, 4);
return v___x_1234_;
}
}
LEAN_EXPORT lean_object* l_Lake_monitorJobs___boxed(lean_object* v_initJobs_1235_, lean_object* v_jobs_1236_, lean_object* v_out_1237_, lean_object* v_failLv_1238_, lean_object* v_outLv_1239_, lean_object* v_minAction_1240_, lean_object* v_showOptional_1241_, lean_object* v_useAnsi_1242_, lean_object* v_showProgress_1243_, lean_object* v_showTime_1244_, lean_object* v_resetCtrl_1245_, lean_object* v_initFailures_1246_, lean_object* v_updateFrequency_1247_, lean_object* v_a_1248_){
_start:
{
uint8_t v_failLv_boxed_1249_; uint8_t v_outLv_boxed_1250_; uint8_t v_minAction_boxed_1251_; uint8_t v_showOptional_boxed_1252_; uint8_t v_useAnsi_boxed_1253_; uint8_t v_showProgress_boxed_1254_; uint8_t v_showTime_boxed_1255_; lean_object* v_res_1256_; 
v_failLv_boxed_1249_ = lean_unbox(v_failLv_1238_);
v_outLv_boxed_1250_ = lean_unbox(v_outLv_1239_);
v_minAction_boxed_1251_ = lean_unbox(v_minAction_1240_);
v_showOptional_boxed_1252_ = lean_unbox(v_showOptional_1241_);
v_useAnsi_boxed_1253_ = lean_unbox(v_useAnsi_1242_);
v_showProgress_boxed_1254_ = lean_unbox(v_showProgress_1243_);
v_showTime_boxed_1255_ = lean_unbox(v_showTime_1244_);
v_res_1256_ = l_Lake_monitorJobs(v_initJobs_1235_, v_jobs_1236_, v_out_1237_, v_failLv_boxed_1249_, v_outLv_boxed_1250_, v_minAction_boxed_1251_, v_showOptional_boxed_1252_, v_useAnsi_boxed_1253_, v_showProgress_boxed_1254_, v_showTime_boxed_1255_, v_resetCtrl_1245_, v_initFailures_1246_, v_updateFrequency_1247_);
return v_res_1256_;
}
}
static uint32_t _init_l_Lake_noBuildCode(void){
_start:
{
uint32_t v___x_1257_; 
v___x_1257_ = 3;
return v___x_1257_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___lam__0(lean_object* v_logger_1258_, lean_object* v_x_1259_, lean_object* v___y_1260_){
_start:
{
lean_object* v___x_1262_; 
v___x_1262_ = lean_apply_2(v_logger_1258_, v___y_1260_, lean_box(0));
return v___x_1262_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___lam__0___boxed(lean_object* v_logger_1263_, lean_object* v_x_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_){
_start:
{
lean_object* v_res_1267_; 
v_res_1267_ = l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___lam__0(v_logger_1263_, v_x_1264_, v___y_1265_);
return v_res_1267_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__1(void){
_start:
{
lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1269_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__0));
v___x_1270_ = l_String_quote(v___x_1269_);
return v___x_1270_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__2(void){
_start:
{
lean_object* v___x_1271_; lean_object* v___x_1272_; 
v___x_1271_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__1, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__1_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__1);
v___x_1272_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1272_, 0, v___x_1271_);
return v___x_1272_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3(void){
_start:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; lean_object* v___x_1276_; 
v___x_1273_ = lean_unsigned_to_nat(0u);
v___x_1274_ = l_Std_Format_defWidth;
v___x_1275_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__2, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__2_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__2);
v___x_1276_ = l_Std_Format_pretty(v___x_1275_, v___x_1274_, v___x_1273_, v___x_1273_);
return v___x_1276_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__8(void){
_start:
{
lean_object* v___x_1283_; lean_object* v___x_1284_; 
v___x_1283_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__7));
v___x_1284_ = l_String_quote(v___x_1283_);
return v___x_1284_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__9(void){
_start:
{
lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1285_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__8, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__8_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__8);
v___x_1286_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1285_);
return v___x_1286_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10(void){
_start:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1287_ = lean_unsigned_to_nat(0u);
v___x_1288_ = l_Std_Format_defWidth;
v___x_1289_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__9, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__9_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__9);
v___x_1290_ = l_Std_Format_pretty(v___x_1289_, v___x_1288_, v___x_1287_, v___x_1287_);
return v___x_1290_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__12(void){
_start:
{
lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1292_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__11));
v___x_1293_ = l_String_quote(v___x_1292_);
return v___x_1293_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__13(void){
_start:
{
lean_object* v___x_1294_; lean_object* v___x_1295_; 
v___x_1294_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__12, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__12_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__12);
v___x_1295_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1295_, 0, v___x_1294_);
return v___x_1295_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14(void){
_start:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; 
v___x_1296_ = lean_unsigned_to_nat(0u);
v___x_1297_ = l_Std_Format_defWidth;
v___x_1298_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__13, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__13_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__13);
v___x_1299_ = l_Std_Format_pretty(v___x_1298_, v___x_1297_, v___x_1296_, v___x_1296_);
return v___x_1299_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__17(void){
_start:
{
lean_object* v___x_1302_; lean_object* v___x_1303_; 
v___x_1302_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__16));
v___x_1303_ = l_String_quote(v___x_1302_);
return v___x_1303_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__18(void){
_start:
{
lean_object* v___x_1304_; lean_object* v___x_1305_; 
v___x_1304_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__17, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__17_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__17);
v___x_1305_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
return v___x_1305_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19(void){
_start:
{
lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; 
v___x_1306_ = lean_unsigned_to_nat(0u);
v___x_1307_ = l_Std_Format_defWidth;
v___x_1308_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__18, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__18_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__18);
v___x_1309_ = l_Std_Format_pretty(v___x_1308_, v___x_1307_, v___x_1306_, v___x_1306_);
return v___x_1309_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs(lean_object* v_logger_1310_, lean_object* v_bctx_1311_, lean_object* v_out_1312_, lean_object* v_outputsFile_1313_){
_start:
{
lean_object* v___x_1321_; lean_object* v_outputsRef_x3f_1322_; 
v___x_1321_ = l_instMonadBaseIO;
v_outputsRef_x3f_1322_ = lean_ctor_get(v_bctx_1311_, 5);
lean_inc(v_outputsRef_x3f_1322_);
if (lean_obj_tag(v_outputsRef_x3f_1322_) == 1)
{
lean_object* v_toContext_1323_; lean_object* v_toBuildConfig_1324_; lean_object* v_val_1325_; lean_object* v___x_1327_; uint8_t v_isShared_1328_; uint8_t v_isSharedCheck_1471_; 
v_toContext_1323_ = lean_ctor_get(v_bctx_1311_, 1);
lean_inc(v_toContext_1323_);
v_toBuildConfig_1324_ = lean_ctor_get(v_bctx_1311_, 0);
lean_inc_ref(v_toBuildConfig_1324_);
lean_dec_ref(v_bctx_1311_);
v_val_1325_ = lean_ctor_get(v_outputsRef_x3f_1322_, 0);
v_isSharedCheck_1471_ = !lean_is_exclusive(v_outputsRef_x3f_1322_);
if (v_isSharedCheck_1471_ == 0)
{
v___x_1327_ = v_outputsRef_x3f_1322_;
v_isShared_1328_ = v_isSharedCheck_1471_;
goto v_resetjp_1326_;
}
else
{
lean_inc(v_val_1325_);
lean_dec(v_outputsRef_x3f_1322_);
v___x_1327_ = lean_box(0);
v_isShared_1328_ = v_isSharedCheck_1471_;
goto v_resetjp_1326_;
}
v_resetjp_1326_:
{
lean_object* v_lakeEnv_1329_; lean_object* v_packages_1330_; uint8_t v_verbosity_1331_; lean_object* v_outputsIdx_1332_; lean_object* v___x_1333_; uint8_t v___x_1334_; 
v_lakeEnv_1329_ = lean_ctor_get(v_toContext_1323_, 0);
lean_inc_ref(v_lakeEnv_1329_);
v_packages_1330_ = lean_ctor_get(v_toContext_1323_, 4);
lean_inc_ref(v_packages_1330_);
lean_dec(v_toContext_1323_);
v_verbosity_1331_ = lean_ctor_get_uint8(v_toBuildConfig_1324_, sizeof(void*)*6 + 4);
v_outputsIdx_1332_ = lean_ctor_get(v_toBuildConfig_1324_, 2);
lean_inc(v_outputsIdx_1332_);
lean_dec_ref(v_toBuildConfig_1324_);
v___x_1333_ = lean_array_get_size(v_packages_1330_);
v___x_1334_ = lean_nat_dec_lt(v_outputsIdx_1332_, v___x_1333_);
if (v___x_1334_ == 0)
{
lean_object* v_putStr_1335_; lean_object* v___x_1336_; lean_object* v___x_1337_; lean_object* v___x_1338_; 
lean_dec(v_outputsIdx_1332_);
lean_dec_ref(v_packages_1330_);
lean_dec_ref(v_lakeEnv_1329_);
lean_del_object(v___x_1327_);
lean_dec(v_val_1325_);
lean_dec_ref(v_outputsFile_1313_);
lean_dec_ref(v_logger_1310_);
v_putStr_1335_ = lean_ctor_get(v_out_1312_, 4);
lean_inc_ref(v_putStr_1335_);
lean_dec_ref(v_out_1312_);
v___x_1336_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__0));
v___x_1337_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
v___x_1338_ = lean_apply_2(v_putStr_1335_, v___x_1336_, lean_box(0));
if (lean_obj_tag(v___x_1338_) == 0)
{
lean_dec_ref_known(v___x_1338_, 1);
goto v___jp_1317_;
}
else
{
lean_object* v_a_1339_; lean_object* v___x_1340_; lean_object* v___x_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; lean_object* v___x_1344_; lean_object* v___x_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_2543__overap_1352_; lean_object* v___x_1353_; 
v_a_1339_ = lean_ctor_get(v___x_1338_, 0);
lean_inc(v_a_1339_);
lean_dec_ref_known(v___x_1338_, 1);
v___x_1340_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1341_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1342_ = lean_unsigned_to_nat(82u);
v___x_1343_ = lean_unsigned_to_nat(4u);
v___x_1344_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_1345_ = lean_io_error_to_string(v_a_1339_);
v___x_1346_ = lean_string_append(v___x_1344_, v___x_1345_);
lean_dec_ref(v___x_1345_);
v___x_1347_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1348_ = lean_string_append(v___x_1346_, v___x_1347_);
v___x_1349_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3);
v___x_1350_ = lean_string_append(v___x_1348_, v___x_1349_);
v___x_1351_ = l_mkPanicMessageWithDecl(v___x_1340_, v___x_1341_, v___x_1342_, v___x_1343_, v___x_1350_);
lean_dec_ref(v___x_1350_);
v___x_2543__overap_1352_ = l_panic___redArg(v___x_1337_, v___x_1351_);
v___x_1353_ = lean_apply_1(v___x_2543__overap_1352_, lean_box(0));
lean_dec(v___x_1353_);
goto v___jp_1317_;
}
}
else
{
lean_object* v___x_1354_; lean_object* v_config_1355_; lean_object* v_baseName_1356_; lean_object* v_toLeanConfig_1357_; lean_object* v_enableArtifactCache_x3f_1358_; lean_object* v___f_1359_; lean_object* v___y_1361_; lean_object* v___y_1362_; uint8_t v___y_1363_; lean_object* v___y_1373_; lean_object* v___y_1374_; uint8_t v___y_1383_; uint8_t v___y_1450_; uint8_t v___y_1458_; 
v___x_1354_ = lean_array_fget_borrowed(v_packages_1330_, v_outputsIdx_1332_);
lean_dec(v_outputsIdx_1332_);
v_config_1355_ = lean_ctor_get(v___x_1354_, 6);
v_baseName_1356_ = lean_ctor_get(v___x_1354_, 1);
lean_inc(v_baseName_1356_);
v_toLeanConfig_1357_ = lean_ctor_get(v_config_1355_, 1);
lean_inc_ref(v_toLeanConfig_1357_);
v_enableArtifactCache_x3f_1358_ = lean_ctor_get(v_config_1355_, 25);
lean_inc_ref(v_logger_1310_);
v___f_1359_ = lean_alloc_closure((void*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___lam__0___boxed), 4, 1);
lean_closure_set(v___f_1359_, 0, v_logger_1310_);
if (lean_obj_tag(v_enableArtifactCache_x3f_1358_) == 0)
{
lean_object* v_enableArtifactCache_x3f_1459_; 
v_enableArtifactCache_x3f_1459_ = lean_ctor_get(v_lakeEnv_1329_, 6);
lean_inc(v_enableArtifactCache_x3f_1459_);
lean_dec_ref(v_lakeEnv_1329_);
if (lean_obj_tag(v_enableArtifactCache_x3f_1459_) == 0)
{
lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v_config_1462_; lean_object* v_enableArtifactCache_x3f_1463_; 
v___x_1460_ = lean_unsigned_to_nat(0u);
v___x_1461_ = lean_array_fget(v_packages_1330_, v___x_1460_);
lean_dec_ref(v_packages_1330_);
v_config_1462_ = lean_ctor_get(v___x_1461_, 6);
lean_inc_ref(v_config_1462_);
lean_dec(v___x_1461_);
v_enableArtifactCache_x3f_1463_ = lean_ctor_get(v_config_1462_, 25);
lean_inc(v_enableArtifactCache_x3f_1463_);
lean_dec_ref(v_config_1462_);
if (lean_obj_tag(v_enableArtifactCache_x3f_1463_) == 0)
{
uint8_t v___x_1464_; 
v___x_1464_ = 0;
v___y_1450_ = v___x_1464_;
goto v___jp_1449_;
}
else
{
lean_object* v_val_1465_; uint8_t v___x_1466_; 
v_val_1465_ = lean_ctor_get(v_enableArtifactCache_x3f_1463_, 0);
lean_inc(v_val_1465_);
lean_dec_ref_known(v_enableArtifactCache_x3f_1463_, 1);
v___x_1466_ = lean_unbox(v_val_1465_);
lean_dec(v_val_1465_);
v___y_1458_ = v___x_1466_;
goto v___jp_1457_;
}
}
else
{
lean_object* v_val_1467_; uint8_t v___x_1468_; 
lean_dec_ref(v_packages_1330_);
v_val_1467_ = lean_ctor_get(v_enableArtifactCache_x3f_1459_, 0);
lean_inc(v_val_1467_);
lean_dec_ref_known(v_enableArtifactCache_x3f_1459_, 1);
v___x_1468_ = lean_unbox(v_val_1467_);
lean_dec(v_val_1467_);
v___y_1458_ = v___x_1468_;
goto v___jp_1457_;
}
}
else
{
lean_object* v_val_1469_; uint8_t v___x_1470_; 
lean_inc_ref(v_enableArtifactCache_x3f_1358_);
lean_dec_ref(v_packages_1330_);
lean_dec_ref(v_lakeEnv_1329_);
v_val_1469_ = lean_ctor_get(v_enableArtifactCache_x3f_1358_, 0);
lean_inc(v_val_1469_);
lean_dec_ref_known(v_enableArtifactCache_x3f_1358_, 1);
v___x_1470_ = lean_unbox(v_val_1469_);
lean_dec(v_val_1469_);
v___y_1458_ = v___x_1470_;
goto v___jp_1457_;
}
v___jp_1360_:
{
if (v___y_1363_ == 0)
{
lean_object* v___x_1364_; 
lean_dec_ref(v___y_1362_);
lean_dec_ref(v___f_1359_);
v___x_1364_ = lean_box(0);
return v___x_1364_;
}
else
{
lean_object* v___x_1365_; lean_object* v___x_1366_; uint8_t v___x_1367_; 
v___x_1365_ = lean_array_get_size(v___y_1362_);
v___x_1366_ = lean_box(0);
v___x_1367_ = lean_nat_dec_lt(v___y_1361_, v___x_1365_);
if (v___x_1367_ == 0)
{
lean_dec_ref(v___y_1362_);
lean_dec_ref(v___f_1359_);
return v___x_1366_;
}
else
{
size_t v___x_1368_; size_t v___x_1369_; lean_object* v___x_2357__overap_1370_; lean_object* v___x_1371_; 
v___x_1368_ = ((size_t)0ULL);
v___x_1369_ = lean_usize_of_nat(v___x_1365_);
v___x_2357__overap_1370_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1321_, v___f_1359_, v___y_1362_, v___x_1368_, v___x_1369_, v___x_1366_);
v___x_1371_ = lean_apply_1(v___x_2357__overap_1370_, lean_box(0));
return v___x_1371_;
}
}
}
v___jp_1372_:
{
lean_object* v___x_1375_; lean_object* v___x_1376_; uint8_t v___x_1377_; 
v___x_1375_ = lean_array_get_size(v___y_1374_);
v___x_1376_ = lean_box(0);
v___x_1377_ = lean_nat_dec_lt(v___y_1373_, v___x_1375_);
if (v___x_1377_ == 0)
{
lean_dec_ref(v___y_1374_);
lean_dec_ref(v___f_1359_);
return v___x_1376_;
}
else
{
size_t v___x_1378_; size_t v___x_1379_; lean_object* v___x_2287__overap_1380_; lean_object* v___x_1381_; 
v___x_1378_ = ((size_t)0ULL);
v___x_1379_ = lean_usize_of_nat(v___x_1375_);
v___x_2287__overap_1380_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1321_, v___f_1359_, v___y_1374_, v___x_1378_, v___x_1379_, v___x_1376_);
v___x_1381_ = lean_apply_1(v___x_2287__overap_1380_, lean_box(0));
return v___x_1381_;
}
}
v___jp_1382_:
{
lean_object* v___x_1384_; lean_object* v_platformIndependent_1385_; lean_object* v___f_1386_; lean_object* v___x_1387_; lean_object* v___x_1389_; 
v___x_1384_ = lean_st_ref_get(v_val_1325_);
lean_dec(v_val_1325_);
v_platformIndependent_1385_ = lean_ctor_get(v_toLeanConfig_1357_, 10);
lean_inc(v_platformIndependent_1385_);
lean_dec_ref(v_toLeanConfig_1357_);
v___f_1386_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__5));
v___x_1387_ = lean_box(v___x_1334_);
if (v_isShared_1328_ == 0)
{
lean_ctor_set(v___x_1327_, 0, v___x_1387_);
v___x_1389_ = v___x_1327_;
goto v_reusejp_1388_;
}
else
{
lean_object* v_reuseFailAlloc_1446_; 
v_reuseFailAlloc_1446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1446_, 0, v___x_1387_);
v___x_1389_ = v_reuseFailAlloc_1446_;
goto v_reusejp_1388_;
}
v_reusejp_1388_:
{
uint8_t v___x_1390_; lean_object* v___x_1391_; lean_object* v___x_1392_; lean_object* v___x_1393_; 
v___x_1390_ = l_instBEqOption_beq___redArg(v___f_1386_, v_platformIndependent_1385_, v___x_1389_);
v___x_1391_ = lean_unsigned_to_nat(0u);
v___x_1392_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__6));
v___x_1393_ = l_Lake_CacheMap_writeFile(v_outputsFile_1313_, v___x_1384_, v___x_1390_, v___x_1392_);
if (lean_obj_tag(v___x_1393_) == 0)
{
lean_object* v_a_1394_; lean_object* v___x_1395_; uint8_t v___x_1396_; 
v_a_1394_ = lean_ctor_get(v___x_1393_, 1);
lean_inc(v_a_1394_);
lean_dec_ref_known(v___x_1393_, 2);
v___x_1395_ = lean_array_get_size(v_a_1394_);
v___x_1396_ = lean_nat_dec_eq(v___x_1395_, v___x_1391_);
if (v___x_1396_ == 0)
{
if (v___y_1383_ == 0)
{
lean_dec(v_a_1394_);
lean_dec_ref(v___f_1359_);
lean_dec_ref(v_out_1312_);
goto v___jp_1315_;
}
else
{
lean_object* v_putStr_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; 
v_putStr_1397_ = lean_ctor_get(v_out_1312_, 4);
lean_inc_ref(v_putStr_1397_);
lean_dec_ref(v_out_1312_);
v___x_1398_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__7));
v___x_1399_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
v___x_1400_ = lean_apply_2(v_putStr_1397_, v___x_1398_, lean_box(0));
if (lean_obj_tag(v___x_1400_) == 0)
{
lean_dec_ref_known(v___x_1400_, 1);
v___y_1373_ = v___x_1391_;
v___y_1374_ = v_a_1394_;
goto v___jp_1372_;
}
else
{
lean_object* v_a_1401_; lean_object* v___x_1402_; lean_object* v___x_1403_; lean_object* v___x_1404_; lean_object* v___x_1405_; lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___x_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_2551__overap_1419_; lean_object* v___x_1420_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
v___x_1402_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1403_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1404_ = lean_unsigned_to_nat(82u);
v___x_1405_ = lean_unsigned_to_nat(4u);
v___x_1406_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_1407_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_1408_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1407_, v___y_1383_);
v___x_1409_ = lean_string_append(v___x_1406_, v___x_1408_);
lean_dec_ref(v___x_1408_);
v___x_1410_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_1411_ = lean_string_append(v___x_1409_, v___x_1410_);
v___x_1412_ = lean_io_error_to_string(v_a_1401_);
v___x_1413_ = lean_string_append(v___x_1411_, v___x_1412_);
lean_dec_ref(v___x_1412_);
v___x_1414_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1415_ = lean_string_append(v___x_1413_, v___x_1414_);
v___x_1416_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10);
v___x_1417_ = lean_string_append(v___x_1415_, v___x_1416_);
v___x_1418_ = l_mkPanicMessageWithDecl(v___x_1402_, v___x_1403_, v___x_1404_, v___x_1405_, v___x_1417_);
lean_dec_ref(v___x_1417_);
v___x_2551__overap_1419_ = l_panic___redArg(v___x_1399_, v___x_1418_);
v___x_1420_ = lean_apply_1(v___x_2551__overap_1419_, lean_box(0));
lean_dec(v___x_1420_);
v___y_1373_ = v___x_1391_;
v___y_1374_ = v_a_1394_;
goto v___jp_1372_;
}
}
}
else
{
lean_dec(v_a_1394_);
lean_dec_ref(v___f_1359_);
lean_dec_ref(v_out_1312_);
goto v___jp_1315_;
}
}
else
{
lean_object* v_a_1421_; lean_object* v_putStr_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; 
v_a_1421_ = lean_ctor_get(v___x_1393_, 1);
lean_inc(v_a_1421_);
lean_dec_ref_known(v___x_1393_, 2);
v_putStr_1422_ = lean_ctor_get(v_out_1312_, 4);
lean_inc_ref(v_putStr_1422_);
lean_dec_ref(v_out_1312_);
v___x_1423_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__11));
v___x_1424_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
v___x_1425_ = lean_apply_2(v_putStr_1422_, v___x_1423_, lean_box(0));
if (lean_obj_tag(v___x_1425_) == 0)
{
lean_dec_ref_known(v___x_1425_, 1);
v___y_1361_ = v___x_1391_;
v___y_1362_ = v_a_1421_;
v___y_1363_ = v___y_1383_;
goto v___jp_1360_;
}
else
{
lean_object* v_a_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_2556__overap_1444_; lean_object* v___x_1445_; 
v_a_1426_ = lean_ctor_get(v___x_1425_, 0);
lean_inc(v_a_1426_);
lean_dec_ref_known(v___x_1425_, 1);
v___x_1427_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1428_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1429_ = lean_unsigned_to_nat(82u);
v___x_1430_ = lean_unsigned_to_nat(4u);
v___x_1431_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_1432_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_1433_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1432_, v___x_1334_);
v___x_1434_ = lean_string_append(v___x_1431_, v___x_1433_);
lean_dec_ref(v___x_1433_);
v___x_1435_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_1436_ = lean_string_append(v___x_1434_, v___x_1435_);
v___x_1437_ = lean_io_error_to_string(v_a_1426_);
v___x_1438_ = lean_string_append(v___x_1436_, v___x_1437_);
lean_dec_ref(v___x_1437_);
v___x_1439_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1440_ = lean_string_append(v___x_1438_, v___x_1439_);
v___x_1441_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14);
v___x_1442_ = lean_string_append(v___x_1440_, v___x_1441_);
v___x_1443_ = l_mkPanicMessageWithDecl(v___x_1427_, v___x_1428_, v___x_1429_, v___x_1430_, v___x_1442_);
lean_dec_ref(v___x_1442_);
v___x_2556__overap_1444_ = l_panic___redArg(v___x_1424_, v___x_1443_);
v___x_1445_ = lean_apply_1(v___x_2556__overap_1444_, lean_box(0));
lean_dec(v___x_1445_);
v___y_1361_ = v___x_1391_;
v___y_1362_ = v_a_1421_;
v___y_1363_ = v___y_1383_;
goto v___jp_1360_;
}
}
}
}
v___jp_1447_:
{
if (v_verbosity_1331_ == 2)
{
v___y_1383_ = v___x_1334_;
goto v___jp_1382_;
}
else
{
uint8_t v___x_1448_; 
v___x_1448_ = 0;
v___y_1383_ = v___x_1448_;
goto v___jp_1382_;
}
}
v___jp_1449_:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; uint8_t v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1451_ = l_Lean_Name_toString(v_baseName_1356_, v___y_1450_);
v___x_1452_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__15));
v___x_1453_ = lean_string_append(v___x_1451_, v___x_1452_);
v___x_1454_ = 2;
v___x_1455_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1455_, 0, v___x_1453_);
lean_ctor_set_uint8(v___x_1455_, sizeof(void*)*1, v___x_1454_);
v___x_1456_ = lean_apply_2(v_logger_1310_, v___x_1455_, lean_box(0));
goto v___jp_1447_;
}
v___jp_1457_:
{
if (v___y_1458_ == 0)
{
v___y_1450_ = v___y_1458_;
goto v___jp_1449_;
}
else
{
lean_dec(v_baseName_1356_);
lean_dec_ref(v_logger_1310_);
goto v___jp_1447_;
}
}
}
}
}
else
{
lean_object* v_putStr_1472_; lean_object* v___x_1473_; lean_object* v___x_1474_; lean_object* v___x_1475_; 
lean_dec(v_outputsRef_x3f_1322_);
lean_dec_ref(v_outputsFile_1313_);
lean_dec_ref(v_bctx_1311_);
lean_dec_ref(v_logger_1310_);
v_putStr_1472_ = lean_ctor_get(v_out_1312_, 4);
lean_inc_ref(v_putStr_1472_);
lean_dec_ref(v_out_1312_);
v___x_1473_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__16));
v___x_1474_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__0, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__0_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__0);
v___x_1475_ = lean_apply_2(v_putStr_1472_, v___x_1473_, lean_box(0));
if (lean_obj_tag(v___x_1475_) == 0)
{
lean_dec_ref_known(v___x_1475_, 1);
goto v___jp_1319_;
}
else
{
lean_object* v_a_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_2561__overap_1489_; lean_object* v___x_1490_; 
v_a_1476_ = lean_ctor_get(v___x_1475_, 0);
lean_inc(v_a_1476_);
lean_dec_ref_known(v___x_1475_, 1);
v___x_1477_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1478_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1479_ = lean_unsigned_to_nat(82u);
v___x_1480_ = lean_unsigned_to_nat(4u);
v___x_1481_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_1482_ = lean_io_error_to_string(v_a_1476_);
v___x_1483_ = lean_string_append(v___x_1481_, v___x_1482_);
lean_dec_ref(v___x_1482_);
v___x_1484_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1485_ = lean_string_append(v___x_1483_, v___x_1484_);
v___x_1486_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19);
v___x_1487_ = lean_string_append(v___x_1485_, v___x_1486_);
v___x_1488_ = l_mkPanicMessageWithDecl(v___x_1477_, v___x_1478_, v___x_1479_, v___x_1480_, v___x_1487_);
lean_dec_ref(v___x_1487_);
v___x_2561__overap_1489_ = l_panic___redArg(v___x_1474_, v___x_1488_);
v___x_1490_ = lean_apply_1(v___x_2561__overap_1489_, lean_box(0));
lean_dec(v___x_1490_);
goto v___jp_1319_;
}
}
v___jp_1315_:
{
lean_object* v___x_1316_; 
v___x_1316_ = lean_box(0);
return v___x_1316_;
}
v___jp_1317_:
{
lean_object* v___x_1318_; 
v___x_1318_ = lean_box(0);
return v___x_1318_;
}
v___jp_1319_:
{
lean_object* v___x_1320_; 
v___x_1320_ = lean_box(0);
return v___x_1320_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___boxed(lean_object* v_logger_1491_, lean_object* v_bctx_1492_, lean_object* v_out_1493_, lean_object* v_outputsFile_1494_, lean_object* v_a_1495_){
_start:
{
lean_object* v_res_1496_; 
v_res_1496_ = l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs(v_logger_1491_, v_bctx_1492_, v_out_1493_, v_outputsFile_1494_);
return v_res_1496_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0(lean_object* v_out_1498_, lean_object* v_as_1499_, size_t v_i_1500_, size_t v_stop_1501_, lean_object* v_b_1502_){
_start:
{
lean_object* v_val_1505_; uint8_t v___x_1509_; 
v___x_1509_ = lean_usize_dec_eq(v_i_1500_, v_stop_1501_);
if (v___x_1509_ == 0)
{
lean_object* v_putStr_1510_; lean_object* v___x_1511_; lean_object* v___x_1512_; lean_object* v___x_1513_; lean_object* v___x_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; 
v_putStr_1510_ = lean_ctor_get(v_out_1498_, 4);
v___x_1511_ = lean_array_uget_borrowed(v_as_1499_, v_i_1500_);
v___x_1512_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0___closed__0));
v___x_1513_ = lean_string_append(v___x_1512_, v___x_1511_);
v___x_1514_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_reportJob___closed__0));
v___x_1515_ = lean_string_append(v___x_1513_, v___x_1514_);
lean_inc_ref(v_putStr_1510_);
lean_inc_ref(v___x_1515_);
v___x_1516_ = lean_apply_2(v_putStr_1510_, v___x_1515_, lean_box(0));
if (lean_obj_tag(v___x_1516_) == 0)
{
lean_object* v_a_1517_; 
lean_dec_ref(v___x_1515_);
v_a_1517_ = lean_ctor_get(v___x_1516_, 0);
lean_inc(v_a_1517_);
lean_dec_ref_known(v___x_1516_, 1);
v_val_1505_ = v_a_1517_;
goto v___jp_1504_;
}
else
{
lean_object* v_a_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1541_; 
v_a_1518_ = lean_ctor_get(v___x_1516_, 0);
v_isSharedCheck_1541_ = !lean_is_exclusive(v___x_1516_);
if (v_isSharedCheck_1541_ == 0)
{
v___x_1520_ = v___x_1516_;
v_isShared_1521_ = v_isSharedCheck_1541_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_a_1518_);
lean_dec(v___x_1516_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1541_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1534_; 
v___x_1522_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1523_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1524_ = lean_unsigned_to_nat(82u);
v___x_1525_ = lean_unsigned_to_nat(4u);
v___x_1526_ = lean_unsigned_to_nat(0u);
v___x_1527_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_1528_ = lean_io_error_to_string(v_a_1518_);
v___x_1529_ = lean_string_append(v___x_1527_, v___x_1528_);
lean_dec_ref(v___x_1528_);
v___x_1530_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1531_ = lean_string_append(v___x_1529_, v___x_1530_);
v___x_1532_ = l_String_quote(v___x_1515_);
if (v_isShared_1521_ == 0)
{
lean_ctor_set_tag(v___x_1520_, 3);
lean_ctor_set(v___x_1520_, 0, v___x_1532_);
v___x_1534_ = v___x_1520_;
goto v_reusejp_1533_;
}
else
{
lean_object* v_reuseFailAlloc_1540_; 
v_reuseFailAlloc_1540_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1540_, 0, v___x_1532_);
v___x_1534_ = v_reuseFailAlloc_1540_;
goto v_reusejp_1533_;
}
v_reusejp_1533_:
{
lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; 
v___x_1535_ = l_Std_Format_defWidth;
v___x_1536_ = l_Std_Format_pretty(v___x_1534_, v___x_1535_, v___x_1526_, v___x_1526_);
v___x_1537_ = lean_string_append(v___x_1531_, v___x_1536_);
lean_dec_ref(v___x_1536_);
v___x_1538_ = l_mkPanicMessageWithDecl(v___x_1522_, v___x_1523_, v___x_1524_, v___x_1525_, v___x_1537_);
lean_dec_ref(v___x_1537_);
v___x_1539_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_1538_);
v_val_1505_ = v___x_1539_;
goto v___jp_1504_;
}
}
}
}
else
{
lean_dec_ref(v_out_1498_);
return v_b_1502_;
}
v___jp_1504_:
{
size_t v___x_1506_; size_t v___x_1507_; 
v___x_1506_ = ((size_t)1ULL);
v___x_1507_ = lean_usize_add(v_i_1500_, v___x_1506_);
v_i_1500_ = v___x_1507_;
v_b_1502_ = v_val_1505_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0___boxed(lean_object* v_out_1542_, lean_object* v_as_1543_, lean_object* v_i_1544_, lean_object* v_stop_1545_, lean_object* v_b_1546_, lean_object* v___y_1547_){
_start:
{
size_t v_i_boxed_1548_; size_t v_stop_boxed_1549_; lean_object* v_res_1550_; 
v_i_boxed_1548_ = lean_unbox_usize(v_i_1544_);
lean_dec(v_i_1544_);
v_stop_boxed_1549_ = lean_unbox_usize(v_stop_1545_);
lean_dec(v_stop_1545_);
v_res_1550_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0(v_out_1542_, v_as_1543_, v_i_boxed_1548_, v_stop_boxed_1549_, v_b_1546_);
lean_dec_ref(v_as_1543_);
return v_res_1550_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__1(void){
_start:
{
lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1552_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__0));
v___x_1553_ = l_String_quote(v___x_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__2(void){
_start:
{
lean_object* v___x_1554_; lean_object* v___x_1555_; 
v___x_1554_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_reportResult___closed__1, &l___private_Lake_Build_Run_0__Lake_reportResult___closed__1_once, _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__1);
v___x_1555_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1555_, 0, v___x_1554_);
return v___x_1555_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__3(void){
_start:
{
lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1556_ = lean_unsigned_to_nat(0u);
v___x_1557_ = l_Std_Format_defWidth;
v___x_1558_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_reportResult___closed__2, &l___private_Lake_Build_Run_0__Lake_reportResult___closed__2_once, _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__2);
v___x_1559_ = l_Std_Format_pretty(v___x_1558_, v___x_1557_, v___x_1556_, v___x_1556_);
return v___x_1559_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__10(void){
_start:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; 
v___x_1566_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__9));
v___x_1567_ = l_String_quote(v___x_1566_);
return v___x_1567_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__11(void){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_reportResult___closed__10, &l___private_Lake_Build_Run_0__Lake_reportResult___closed__10_once, _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__10);
v___x_1569_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1569_, 0, v___x_1568_);
return v___x_1569_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__12(void){
_start:
{
lean_object* v___x_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; 
v___x_1570_ = lean_unsigned_to_nat(0u);
v___x_1571_ = l_Std_Format_defWidth;
v___x_1572_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_reportResult___closed__11, &l___private_Lake_Build_Run_0__Lake_reportResult___closed__11_once, _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__11);
v___x_1573_ = l_Std_Format_pretty(v___x_1572_, v___x_1571_, v___x_1570_, v___x_1570_);
return v___x_1573_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_reportResult(lean_object* v_cfg_1574_, lean_object* v_out_1575_, lean_object* v_result_1576_){
_start:
{
lean_object* v_failures_1580_; lean_object* v_numJobs_1581_; lean_object* v___x_1582_; lean_object* v___x_1583_; uint8_t v___x_1584_; 
v_failures_1580_ = lean_ctor_get(v_result_1576_, 0);
v_numJobs_1581_ = lean_ctor_get(v_result_1576_, 1);
v___x_1582_ = lean_array_get_size(v_failures_1580_);
v___x_1583_ = lean_unsigned_to_nat(0u);
v___x_1584_ = lean_nat_dec_eq(v___x_1582_, v___x_1583_);
if (v___x_1584_ == 0)
{
lean_object* v_flush_1585_; lean_object* v_putStr_1586_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v_flush_1585_ = lean_ctor_get(v_out_1575_, 0);
lean_inc_ref(v_flush_1585_);
v_putStr_1586_ = lean_ctor_get(v_out_1575_, 4);
v___x_1597_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__0));
lean_inc_ref(v_putStr_1586_);
v___x_1598_ = lean_apply_2(v_putStr_1586_, v___x_1597_, lean_box(0));
if (lean_obj_tag(v___x_1598_) == 0)
{
lean_dec_ref_known(v___x_1598_, 1);
goto v___jp_1591_;
}
else
{
lean_object* v_a_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; 
v_a_1599_ = lean_ctor_get(v___x_1598_, 0);
lean_inc(v_a_1599_);
lean_dec_ref_known(v___x_1598_, 1);
v___x_1600_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1601_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1602_ = lean_unsigned_to_nat(82u);
v___x_1603_ = lean_unsigned_to_nat(4u);
v___x_1604_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_1605_ = lean_io_error_to_string(v_a_1599_);
v___x_1606_ = lean_string_append(v___x_1604_, v___x_1605_);
lean_dec_ref(v___x_1605_);
v___x_1607_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1608_ = lean_string_append(v___x_1606_, v___x_1607_);
v___x_1609_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_reportResult___closed__3, &l___private_Lake_Build_Run_0__Lake_reportResult___closed__3_once, _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__3);
v___x_1610_ = lean_string_append(v___x_1608_, v___x_1609_);
v___x_1611_ = l_mkPanicMessageWithDecl(v___x_1600_, v___x_1601_, v___x_1602_, v___x_1603_, v___x_1610_);
lean_dec_ref(v___x_1610_);
v___x_1612_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_1611_);
goto v___jp_1591_;
}
v___jp_1587_:
{
lean_object* v___x_1588_; 
v___x_1588_ = lean_apply_1(v_flush_1585_, lean_box(0));
if (lean_obj_tag(v___x_1588_) == 0)
{
lean_object* v_a_1589_; 
v_a_1589_ = lean_ctor_get(v___x_1588_, 0);
lean_inc(v_a_1589_);
lean_dec_ref_known(v___x_1588_, 1);
return v_a_1589_;
}
else
{
lean_object* v___x_1590_; 
lean_dec_ref_known(v___x_1588_, 1);
v___x_1590_ = lean_box(0);
return v___x_1590_;
}
}
v___jp_1591_:
{
uint8_t v___x_1592_; 
v___x_1592_ = lean_nat_dec_lt(v___x_1583_, v___x_1582_);
if (v___x_1592_ == 0)
{
lean_dec_ref(v_out_1575_);
goto v___jp_1587_;
}
else
{
lean_object* v___x_1593_; size_t v___x_1594_; size_t v___x_1595_; lean_object* v___x_1596_; 
v___x_1593_ = lean_box(0);
v___x_1594_ = ((size_t)0ULL);
v___x_1595_ = lean_usize_of_nat(v___x_1582_);
v___x_1596_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_reportResult_spec__0(v_out_1575_, v_failures_1580_, v___x_1594_, v___x_1595_, v___x_1593_);
goto v___jp_1587_;
}
}
}
else
{
uint8_t v___x_1613_; 
v___x_1613_ = l_Lake_BuildConfig_showProgress(v_cfg_1574_);
if (v___x_1613_ == 0)
{
lean_dec_ref(v_out_1575_);
goto v___jp_1578_;
}
else
{
uint8_t v_noBuild_1614_; uint8_t v_showSuccess_1615_; lean_object* v___y_1617_; 
v_noBuild_1614_ = lean_ctor_get_uint8(v_cfg_1574_, sizeof(void*)*6 + 2);
v_showSuccess_1615_ = lean_ctor_get_uint8(v_cfg_1574_, sizeof(void*)*6 + 5);
if (v_showSuccess_1615_ == 0)
{
lean_dec_ref(v_out_1575_);
goto v___jp_1578_;
}
else
{
uint8_t v___x_1688_; 
v___x_1688_ = lean_nat_dec_eq(v_numJobs_1581_, v___x_1583_);
if (v___x_1688_ == 0)
{
lean_object* v___x_1689_; uint8_t v___x_1690_; 
v___x_1689_ = lean_unsigned_to_nat(1u);
v___x_1690_ = lean_nat_dec_eq(v_numJobs_1581_, v___x_1689_);
if (v___x_1690_ == 0)
{
lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; 
v___x_1691_ = l_Nat_reprFast(v_numJobs_1581_);
v___x_1692_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__7));
v___x_1693_ = lean_string_append(v___x_1691_, v___x_1692_);
v___y_1617_ = v___x_1693_;
goto v___jp_1616_;
}
else
{
lean_object* v___x_1694_; 
v___x_1694_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__8));
v___y_1617_ = v___x_1694_;
goto v___jp_1616_;
}
}
else
{
lean_object* v_putStr_1695_; lean_object* v___x_1696_; lean_object* v___x_1697_; 
v_putStr_1695_ = lean_ctor_get(v_out_1575_, 4);
lean_inc_ref(v_putStr_1695_);
lean_dec_ref(v_out_1575_);
v___x_1696_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__9));
v___x_1697_ = lean_apply_2(v_putStr_1695_, v___x_1696_, lean_box(0));
if (lean_obj_tag(v___x_1697_) == 0)
{
lean_object* v_a_1698_; 
v_a_1698_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_a_1698_);
lean_dec_ref_known(v___x_1697_, 1);
return v_a_1698_;
}
else
{
lean_object* v_a_1699_; lean_object* v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; 
v_a_1699_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_a_1699_);
lean_dec_ref_known(v___x_1697_, 1);
v___x_1700_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1701_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1702_ = lean_unsigned_to_nat(82u);
v___x_1703_ = lean_unsigned_to_nat(4u);
v___x_1704_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_1705_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_1706_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1705_, v___x_1688_);
v___x_1707_ = lean_string_append(v___x_1704_, v___x_1706_);
lean_dec_ref(v___x_1706_);
v___x_1708_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_1709_ = lean_string_append(v___x_1707_, v___x_1708_);
v___x_1710_ = lean_io_error_to_string(v_a_1699_);
v___x_1711_ = lean_string_append(v___x_1709_, v___x_1710_);
lean_dec_ref(v___x_1710_);
v___x_1712_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1713_ = lean_string_append(v___x_1711_, v___x_1712_);
v___x_1714_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_reportResult___closed__12, &l___private_Lake_Build_Run_0__Lake_reportResult___closed__12_once, _init_l___private_Lake_Build_Run_0__Lake_reportResult___closed__12);
v___x_1715_ = lean_string_append(v___x_1713_, v___x_1714_);
v___x_1716_ = l_mkPanicMessageWithDecl(v___x_1700_, v___x_1701_, v___x_1702_, v___x_1703_, v___x_1715_);
lean_dec_ref(v___x_1715_);
v___x_1717_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_1716_);
return v___x_1717_;
}
}
}
v___jp_1616_:
{
if (v_noBuild_1614_ == 0)
{
lean_object* v_putStr_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; 
v_putStr_1618_ = lean_ctor_get(v_out_1575_, 4);
lean_inc_ref(v_putStr_1618_);
lean_dec_ref(v_out_1575_);
v___x_1619_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__4));
v___x_1620_ = lean_string_append(v___x_1619_, v___y_1617_);
lean_dec_ref(v___y_1617_);
v___x_1621_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__5));
v___x_1622_ = lean_string_append(v___x_1620_, v___x_1621_);
lean_inc_ref(v___x_1622_);
v___x_1623_ = lean_apply_2(v_putStr_1618_, v___x_1622_, lean_box(0));
if (lean_obj_tag(v___x_1623_) == 0)
{
lean_object* v_a_1624_; 
lean_dec_ref(v___x_1622_);
v_a_1624_ = lean_ctor_get(v___x_1623_, 0);
lean_inc(v_a_1624_);
lean_dec_ref_known(v___x_1623_, 1);
return v_a_1624_;
}
else
{
lean_object* v_a_1625_; lean_object* v___x_1627_; uint8_t v_isShared_1628_; uint8_t v_isSharedCheck_1652_; 
v_a_1625_ = lean_ctor_get(v___x_1623_, 0);
v_isSharedCheck_1652_ = !lean_is_exclusive(v___x_1623_);
if (v_isSharedCheck_1652_ == 0)
{
v___x_1627_ = v___x_1623_;
v_isShared_1628_ = v_isSharedCheck_1652_;
goto v_resetjp_1626_;
}
else
{
lean_inc(v_a_1625_);
lean_dec(v___x_1623_);
v___x_1627_ = lean_box(0);
v_isShared_1628_ = v_isSharedCheck_1652_;
goto v_resetjp_1626_;
}
v_resetjp_1626_:
{
lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1645_; 
v___x_1629_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1630_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1631_ = lean_unsigned_to_nat(82u);
v___x_1632_ = lean_unsigned_to_nat(4u);
v___x_1633_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_1634_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_1635_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1634_, v_showSuccess_1615_);
v___x_1636_ = lean_string_append(v___x_1633_, v___x_1635_);
lean_dec_ref(v___x_1635_);
v___x_1637_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_1638_ = lean_string_append(v___x_1636_, v___x_1637_);
v___x_1639_ = lean_io_error_to_string(v_a_1625_);
v___x_1640_ = lean_string_append(v___x_1638_, v___x_1639_);
lean_dec_ref(v___x_1639_);
v___x_1641_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1642_ = lean_string_append(v___x_1640_, v___x_1641_);
v___x_1643_ = l_String_quote(v___x_1622_);
if (v_isShared_1628_ == 0)
{
lean_ctor_set_tag(v___x_1627_, 3);
lean_ctor_set(v___x_1627_, 0, v___x_1643_);
v___x_1645_ = v___x_1627_;
goto v_reusejp_1644_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v___x_1643_);
v___x_1645_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1644_;
}
v_reusejp_1644_:
{
lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v___x_1646_ = l_Std_Format_defWidth;
v___x_1647_ = l_Std_Format_pretty(v___x_1645_, v___x_1646_, v___x_1583_, v___x_1583_);
v___x_1648_ = lean_string_append(v___x_1642_, v___x_1647_);
lean_dec_ref(v___x_1647_);
v___x_1649_ = l_mkPanicMessageWithDecl(v___x_1629_, v___x_1630_, v___x_1631_, v___x_1632_, v___x_1648_);
lean_dec_ref(v___x_1648_);
v___x_1650_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_1649_);
return v___x_1650_;
}
}
}
}
else
{
lean_object* v_putStr_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; 
v_putStr_1653_ = lean_ctor_get(v_out_1575_, 4);
lean_inc_ref(v_putStr_1653_);
lean_dec_ref(v_out_1575_);
v___x_1654_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__6));
v___x_1655_ = lean_string_append(v___x_1654_, v___y_1617_);
lean_dec_ref(v___y_1617_);
v___x_1656_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_reportResult___closed__5));
v___x_1657_ = lean_string_append(v___x_1655_, v___x_1656_);
lean_inc_ref(v___x_1657_);
v___x_1658_ = lean_apply_2(v_putStr_1653_, v___x_1657_, lean_box(0));
if (lean_obj_tag(v___x_1658_) == 0)
{
lean_object* v_a_1659_; 
lean_dec_ref(v___x_1657_);
v_a_1659_ = lean_ctor_get(v___x_1658_, 0);
lean_inc(v_a_1659_);
lean_dec_ref_known(v___x_1658_, 1);
return v_a_1659_;
}
else
{
lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1687_; 
v_a_1660_ = lean_ctor_get(v___x_1658_, 0);
v_isSharedCheck_1687_ = !lean_is_exclusive(v___x_1658_);
if (v_isSharedCheck_1687_ == 0)
{
v___x_1662_ = v___x_1658_;
v_isShared_1663_ = v_isSharedCheck_1687_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_dec(v___x_1658_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1687_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1680_; 
v___x_1664_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_1665_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_1666_ = lean_unsigned_to_nat(82u);
v___x_1667_ = lean_unsigned_to_nat(4u);
v___x_1668_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_1669_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_1670_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1669_, v_noBuild_1614_);
v___x_1671_ = lean_string_append(v___x_1668_, v___x_1670_);
lean_dec_ref(v___x_1670_);
v___x_1672_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_1673_ = lean_string_append(v___x_1671_, v___x_1672_);
v___x_1674_ = lean_io_error_to_string(v_a_1660_);
v___x_1675_ = lean_string_append(v___x_1673_, v___x_1674_);
lean_dec_ref(v___x_1674_);
v___x_1676_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_1677_ = lean_string_append(v___x_1675_, v___x_1676_);
v___x_1678_ = l_String_quote(v___x_1657_);
if (v_isShared_1663_ == 0)
{
lean_ctor_set_tag(v___x_1662_, 3);
lean_ctor_set(v___x_1662_, 0, v___x_1678_);
v___x_1680_ = v___x_1662_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1686_; 
v_reuseFailAlloc_1686_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1686_, 0, v___x_1678_);
v___x_1680_ = v_reuseFailAlloc_1686_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
lean_object* v___x_1681_; lean_object* v___x_1682_; lean_object* v___x_1683_; lean_object* v___x_1684_; lean_object* v___x_1685_; 
v___x_1681_ = l_Std_Format_defWidth;
v___x_1682_ = l_Std_Format_pretty(v___x_1680_, v___x_1681_, v___x_1583_, v___x_1583_);
v___x_1683_ = lean_string_append(v___x_1677_, v___x_1682_);
lean_dec_ref(v___x_1682_);
v___x_1684_ = l_mkPanicMessageWithDecl(v___x_1664_, v___x_1665_, v___x_1666_, v___x_1667_, v___x_1683_);
lean_dec_ref(v___x_1683_);
v___x_1685_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_1684_);
return v___x_1685_;
}
}
}
}
}
}
}
v___jp_1578_:
{
lean_object* v___x_1579_; 
v___x_1579_ = lean_box(0);
return v___x_1579_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_reportResult___boxed(lean_object* v_cfg_1718_, lean_object* v_out_1719_, lean_object* v_result_1720_, lean_object* v_a_1721_){
_start:
{
lean_object* v_res_1722_; 
v_res_1722_ = l___private_Lake_Build_Run_0__Lake_reportResult(v_cfg_1718_, v_out_1719_, v_result_1720_);
lean_dec_ref(v_result_1720_);
lean_dec_ref(v_cfg_1718_);
return v_res_1722_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___lam__0(lean_object* v_self_1723_){
_start:
{
lean_object* v_toMonitorResult_1724_; 
v_toMonitorResult_1724_ = lean_ctor_get(v_self_1723_, 0);
lean_inc_ref(v_toMonitorResult_1724_);
return v_toMonitorResult_1724_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___lam__0___boxed(lean_object* v_self_1725_){
_start:
{
lean_object* v_res_1726_; 
v_res_1726_ = l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___lam__0(v_self_1725_);
lean_dec_ref(v_self_1725_);
return v_res_1726_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg(){
_start:
{
lean_object* v___f_1729_; 
v___f_1729_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___closed__0));
return v___f_1729_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___boxed(lean_object* v___dummy_1730_){
_start:
{
lean_object* v_res_1731_; 
v_res_1731_ = l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg();
return v_res_1731_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult(lean_object* v_00_u03b1_1732_){
_start:
{
lean_object* v___f_1733_; 
v___f_1733_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_instCoeOutBuildResultMonitorResult___redArg___closed__0));
return v___f_1733_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___redArg(lean_object* v_self_1734_){
_start:
{
lean_object* v_out_1735_; 
v_out_1735_ = lean_ctor_get(v_self_1734_, 1);
if (lean_obj_tag(v_out_1735_) == 0)
{
uint8_t v___x_1736_; 
v___x_1736_ = 0;
return v___x_1736_;
}
else
{
uint8_t v___x_1737_; 
v___x_1737_ = 1;
return v___x_1737_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___redArg___boxed(lean_object* v_self_1738_){
_start:
{
uint8_t v_res_1739_; lean_object* v_r_1740_; 
v_res_1739_ = l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___redArg(v_self_1738_);
lean_dec_ref(v_self_1738_);
v_r_1740_ = lean_box(v_res_1739_);
return v_r_1740_;
}
}
LEAN_EXPORT uint8_t l___private_Lake_Build_Run_0__Lake_BuildResult_isOk(lean_object* v_00_u03b1_1741_, lean_object* v_self_1742_){
_start:
{
lean_object* v_out_1743_; 
v_out_1743_ = lean_ctor_get(v_self_1742_, 1);
if (lean_obj_tag(v_out_1743_) == 0)
{
uint8_t v___x_1744_; 
v___x_1744_ = 0;
return v___x_1744_;
}
else
{
uint8_t v___x_1745_; 
v___x_1745_ = 1;
return v___x_1745_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildResult_isOk___boxed(lean_object* v_00_u03b1_1746_, lean_object* v_self_1747_){
_start:
{
uint8_t v_res_1748_; lean_object* v_r_1749_; 
v_res_1748_ = l___private_Lake_Build_Run_0__Lake_BuildResult_isOk(v_00_u03b1_1746_, v_self_1747_);
lean_dec_ref(v_self_1747_);
v_r_1749_ = lean_box(v_res_1748_);
return v_r_1749_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg(lean_object* v_ctx_1758_, lean_object* v_job_1759_){
_start:
{
lean_object* v___x_1761_; lean_object* v___x_1762_; lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v_failures_1769_; lean_object* v___x_1770_; uint8_t v___x_1771_; 
lean_inc_ref(v_job_1759_);
v___x_1761_ = l_Lake_Job_toOpaque___redArg(v_job_1759_);
v___x_1762_ = lean_unsigned_to_nat(1u);
v___x_1763_ = lean_mk_empty_array_with_capacity(v___x_1762_);
v___x_1764_ = lean_array_push(v___x_1763_, v___x_1761_);
v___x_1765_ = lean_unsigned_to_nat(0u);
v___x_1766_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__0));
v___x_1767_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_renderProgress___redArg___closed__1));
v___x_1768_ = l___private_Lake_Build_Run_0__Lake_monitorJobs_x27(v_ctx_1758_, v___x_1764_, v___x_1766_, v___x_1767_);
v_failures_1769_ = lean_ctor_get(v___x_1768_, 0);
v___x_1770_ = lean_array_get_size(v_failures_1769_);
v___x_1771_ = lean_nat_dec_eq(v___x_1770_, v___x_1765_);
if (v___x_1771_ == 0)
{
lean_object* v___x_1772_; lean_object* v___x_1773_; 
lean_dec_ref(v_job_1759_);
v___x_1772_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__2));
v___x_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1768_);
lean_ctor_set(v___x_1773_, 1, v___x_1772_);
return v___x_1773_;
}
else
{
lean_object* v_task_1774_; lean_object* v___x_1775_; 
v_task_1774_ = lean_ctor_get(v_job_1759_, 0);
lean_inc_ref(v_task_1774_);
lean_dec_ref(v_job_1759_);
v___x_1775_ = lean_io_wait(v_task_1774_);
if (lean_obj_tag(v___x_1775_) == 0)
{
lean_object* v_a_1776_; lean_object* v___x_1778_; uint8_t v_isShared_1779_; uint8_t v_isSharedCheck_1784_; 
v_a_1776_ = lean_ctor_get(v___x_1775_, 0);
v_isSharedCheck_1784_ = !lean_is_exclusive(v___x_1775_);
if (v_isSharedCheck_1784_ == 0)
{
lean_object* v_unused_1785_; 
v_unused_1785_ = lean_ctor_get(v___x_1775_, 1);
lean_dec(v_unused_1785_);
v___x_1778_ = v___x_1775_;
v_isShared_1779_ = v_isSharedCheck_1784_;
goto v_resetjp_1777_;
}
else
{
lean_inc(v_a_1776_);
lean_dec(v___x_1775_);
v___x_1778_ = lean_box(0);
v_isShared_1779_ = v_isSharedCheck_1784_;
goto v_resetjp_1777_;
}
v_resetjp_1777_:
{
lean_object* v___x_1780_; lean_object* v___x_1782_; 
v___x_1780_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1780_, 0, v_a_1776_);
if (v_isShared_1779_ == 0)
{
lean_ctor_set(v___x_1778_, 1, v___x_1780_);
lean_ctor_set(v___x_1778_, 0, v___x_1768_);
v___x_1782_ = v___x_1778_;
goto v_reusejp_1781_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v___x_1780_);
v___x_1782_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1781_;
}
v_reusejp_1781_:
{
return v___x_1782_;
}
}
}
else
{
lean_object* v___x_1787_; uint8_t v_isShared_1788_; uint8_t v_isSharedCheck_1793_; 
v_isSharedCheck_1793_ = !lean_is_exclusive(v___x_1775_);
if (v_isSharedCheck_1793_ == 0)
{
lean_object* v_unused_1794_; lean_object* v_unused_1795_; 
v_unused_1794_ = lean_ctor_get(v___x_1775_, 1);
lean_dec(v_unused_1794_);
v_unused_1795_ = lean_ctor_get(v___x_1775_, 0);
lean_dec(v_unused_1795_);
v___x_1787_ = v___x_1775_;
v_isShared_1788_ = v_isSharedCheck_1793_;
goto v_resetjp_1786_;
}
else
{
lean_dec(v___x_1775_);
v___x_1787_ = lean_box(0);
v_isShared_1788_ = v_isSharedCheck_1793_;
goto v_resetjp_1786_;
}
v_resetjp_1786_:
{
lean_object* v___x_1789_; lean_object* v___x_1791_; 
v___x_1789_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___closed__4));
if (v_isShared_1788_ == 0)
{
lean_ctor_set_tag(v___x_1787_, 0);
lean_ctor_set(v___x_1787_, 1, v___x_1789_);
lean_ctor_set(v___x_1787_, 0, v___x_1768_);
v___x_1791_ = v___x_1787_;
goto v_reusejp_1790_;
}
else
{
lean_object* v_reuseFailAlloc_1792_; 
v_reuseFailAlloc_1792_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1792_, 0, v___x_1768_);
lean_ctor_set(v_reuseFailAlloc_1792_, 1, v___x_1789_);
v___x_1791_ = v_reuseFailAlloc_1792_;
goto v_reusejp_1790_;
}
v_reusejp_1790_:
{
return v___x_1791_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___redArg___boxed(lean_object* v_ctx_1796_, lean_object* v_job_1797_, lean_object* v_a_1798_){
_start:
{
lean_object* v_res_1799_; 
v_res_1799_ = l___private_Lake_Build_Run_0__Lake_monitorJob___redArg(v_ctx_1796_, v_job_1797_);
lean_dec_ref(v_ctx_1796_);
return v_res_1799_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob(lean_object* v_00_u03b1_1800_, lean_object* v_ctx_1801_, lean_object* v_job_1802_){
_start:
{
lean_object* v___x_1804_; 
v___x_1804_ = l___private_Lake_Build_Run_0__Lake_monitorJob___redArg(v_ctx_1801_, v_job_1802_);
return v___x_1804_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorJob___boxed(lean_object* v_00_u03b1_1805_, lean_object* v_ctx_1806_, lean_object* v_job_1807_, lean_object* v_a_1808_){
_start:
{
lean_object* v_res_1809_; 
v_res_1809_ = l___private_Lake_Build_Run_0__Lake_monitorJob(v_00_u03b1_1805_, v_ctx_1806_, v_job_1807_);
lean_dec_ref(v_ctx_1806_);
return v_res_1809_;
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__0(lean_object* v_info_1810_){
_start:
{
lean_object* v___x_1812_; 
v___x_1812_ = l_Lake_computeTextFileHash(v_info_1810_);
if (lean_obj_tag(v___x_1812_) == 0)
{
lean_object* v_a_1813_; lean_object* v___x_1814_; 
v_a_1813_ = lean_ctor_get(v___x_1812_, 0);
lean_inc(v_a_1813_);
lean_dec_ref_known(v___x_1812_, 1);
v___x_1814_ = lean_io_metadata(v_info_1810_);
if (lean_obj_tag(v___x_1814_) == 0)
{
lean_object* v_a_1815_; lean_object* v___x_1817_; uint8_t v_isShared_1818_; uint8_t v_isSharedCheck_1826_; 
v_a_1815_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1826_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1826_ == 0)
{
v___x_1817_ = v___x_1814_;
v_isShared_1818_ = v_isSharedCheck_1826_;
goto v_resetjp_1816_;
}
else
{
lean_inc(v_a_1815_);
lean_dec(v___x_1814_);
v___x_1817_ = lean_box(0);
v_isShared_1818_ = v_isSharedCheck_1826_;
goto v_resetjp_1816_;
}
v_resetjp_1816_:
{
lean_object* v_modified_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; uint64_t v___x_1822_; lean_object* v___x_1824_; 
v_modified_1819_ = lean_ctor_get(v_a_1815_, 1);
lean_inc_ref(v_modified_1819_);
lean_dec(v_a_1815_);
v___x_1820_ = lean_box(0);
v___x_1821_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_1821_, 0, v_info_1810_);
lean_ctor_set(v___x_1821_, 1, v___x_1820_);
lean_ctor_set(v___x_1821_, 2, v_modified_1819_);
v___x_1822_ = lean_unbox_uint64(v_a_1813_);
lean_dec(v_a_1813_);
lean_ctor_set_uint64(v___x_1821_, sizeof(void*)*3, v___x_1822_);
if (v_isShared_1818_ == 0)
{
lean_ctor_set(v___x_1817_, 0, v___x_1821_);
v___x_1824_ = v___x_1817_;
goto v_reusejp_1823_;
}
else
{
lean_object* v_reuseFailAlloc_1825_; 
v_reuseFailAlloc_1825_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1825_, 0, v___x_1821_);
v___x_1824_ = v_reuseFailAlloc_1825_;
goto v_reusejp_1823_;
}
v_reusejp_1823_:
{
return v___x_1824_;
}
}
}
else
{
lean_object* v_a_1827_; lean_object* v___x_1829_; uint8_t v_isShared_1830_; uint8_t v_isSharedCheck_1834_; 
lean_dec(v_a_1813_);
lean_dec_ref(v_info_1810_);
v_a_1827_ = lean_ctor_get(v___x_1814_, 0);
v_isSharedCheck_1834_ = !lean_is_exclusive(v___x_1814_);
if (v_isSharedCheck_1834_ == 0)
{
v___x_1829_ = v___x_1814_;
v_isShared_1830_ = v_isSharedCheck_1834_;
goto v_resetjp_1828_;
}
else
{
lean_inc(v_a_1827_);
lean_dec(v___x_1814_);
v___x_1829_ = lean_box(0);
v_isShared_1830_ = v_isSharedCheck_1834_;
goto v_resetjp_1828_;
}
v_resetjp_1828_:
{
lean_object* v___x_1832_; 
if (v_isShared_1830_ == 0)
{
v___x_1832_ = v___x_1829_;
goto v_reusejp_1831_;
}
else
{
lean_object* v_reuseFailAlloc_1833_; 
v_reuseFailAlloc_1833_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1833_, 0, v_a_1827_);
v___x_1832_ = v_reuseFailAlloc_1833_;
goto v_reusejp_1831_;
}
v_reusejp_1831_:
{
return v___x_1832_;
}
}
}
}
else
{
lean_object* v_a_1835_; lean_object* v___x_1837_; uint8_t v_isShared_1838_; uint8_t v_isSharedCheck_1842_; 
lean_dec_ref(v_info_1810_);
v_a_1835_ = lean_ctor_get(v___x_1812_, 0);
v_isSharedCheck_1842_ = !lean_is_exclusive(v___x_1812_);
if (v_isSharedCheck_1842_ == 0)
{
v___x_1837_ = v___x_1812_;
v_isShared_1838_ = v_isSharedCheck_1842_;
goto v_resetjp_1836_;
}
else
{
lean_inc(v_a_1835_);
lean_dec(v___x_1812_);
v___x_1837_ = lean_box(0);
v_isShared_1838_ = v_isSharedCheck_1842_;
goto v_resetjp_1836_;
}
v_resetjp_1836_:
{
lean_object* v___x_1840_; 
if (v_isShared_1838_ == 0)
{
v___x_1840_ = v___x_1837_;
goto v_reusejp_1839_;
}
else
{
lean_object* v_reuseFailAlloc_1841_; 
v_reuseFailAlloc_1841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1841_, 0, v_a_1835_);
v___x_1840_ = v_reuseFailAlloc_1841_;
goto v_reusejp_1839_;
}
v_reusejp_1839_:
{
return v___x_1840_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_BuildTrace_compute___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__0___boxed(lean_object* v_info_1843_, lean_object* v_a_1844_){
_start:
{
lean_object* v_res_1845_; 
v_res_1845_ = l_Lake_BuildTrace_compute___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__0(v_info_1843_);
return v_res_1845_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1(lean_object* v___x_1849_, lean_object* v_as_1850_, size_t v_sz_1851_, size_t v_i_1852_, lean_object* v_b_1853_){
_start:
{
lean_object* v_a_1856_; uint8_t v___x_1860_; 
v___x_1860_ = lean_usize_dec_lt(v_i_1852_, v_sz_1851_);
if (v___x_1860_ == 0)
{
lean_dec_ref(v___x_1849_);
return v_b_1853_;
}
else
{
lean_object* v_snd_1861_; lean_object* v___x_1863_; uint8_t v_isShared_1864_; uint8_t v_isSharedCheck_1884_; 
v_snd_1861_ = lean_ctor_get(v_b_1853_, 1);
v_isSharedCheck_1884_ = !lean_is_exclusive(v_b_1853_);
if (v_isSharedCheck_1884_ == 0)
{
lean_object* v_unused_1885_; 
v_unused_1885_ = lean_ctor_get(v_b_1853_, 0);
lean_dec(v_unused_1885_);
v___x_1863_ = v_b_1853_;
v_isShared_1864_ = v_isSharedCheck_1884_;
goto v_resetjp_1862_;
}
else
{
lean_inc(v_snd_1861_);
lean_dec(v_b_1853_);
v___x_1863_ = lean_box(0);
v_isShared_1864_ = v_isSharedCheck_1884_;
goto v_resetjp_1862_;
}
v_resetjp_1862_:
{
lean_object* v___x_1865_; lean_object* v_a_1866_; lean_object* v___x_1867_; lean_object* v___x_1868_; lean_object* v___x_1869_; lean_object* v___x_1870_; 
v___x_1865_ = lean_box(0);
v_a_1866_ = lean_array_uget_borrowed(v_as_1850_, v_i_1852_);
v___x_1867_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__0));
lean_inc_ref(v___x_1849_);
v___x_1868_ = l_Lake_joinRelative(v___x_1849_, v___x_1867_);
lean_inc(v_a_1866_);
v___x_1869_ = l_Lake_joinRelative(v___x_1868_, v_a_1866_);
v___x_1870_ = l_Lake_BuildTrace_compute___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__0(v___x_1869_);
if (lean_obj_tag(v___x_1870_) == 0)
{
lean_object* v_a_1871_; lean_object* v___x_1872_; lean_object* v___x_1874_; 
v_a_1871_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_a_1871_);
lean_dec_ref_known(v___x_1870_, 1);
v___x_1872_ = l_Lake_BuildTrace_mix(v_snd_1861_, v_a_1871_);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 1, v___x_1872_);
lean_ctor_set(v___x_1863_, 0, v___x_1865_);
v___x_1874_ = v___x_1863_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1875_; 
v_reuseFailAlloc_1875_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1875_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_1875_, 1, v___x_1872_);
v___x_1874_ = v_reuseFailAlloc_1875_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
v_a_1856_ = v___x_1874_;
goto v___jp_1855_;
}
}
else
{
lean_object* v_a_1876_; 
v_a_1876_ = lean_ctor_get(v___x_1870_, 0);
lean_inc(v_a_1876_);
lean_dec_ref_known(v___x_1870_, 1);
if (lean_obj_tag(v_a_1876_) == 11)
{
lean_object* v___x_1878_; 
lean_dec_ref_known(v_a_1876_, 2);
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v___x_1865_);
v___x_1878_ = v___x_1863_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1879_; 
v_reuseFailAlloc_1879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1879_, 0, v___x_1865_);
lean_ctor_set(v_reuseFailAlloc_1879_, 1, v_snd_1861_);
v___x_1878_ = v_reuseFailAlloc_1879_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
v_a_1856_ = v___x_1878_;
goto v___jp_1855_;
}
}
else
{
lean_object* v___x_1880_; lean_object* v___x_1882_; 
lean_dec(v_a_1876_);
lean_dec_ref(v___x_1849_);
v___x_1880_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___closed__1));
if (v_isShared_1864_ == 0)
{
lean_ctor_set(v___x_1863_, 0, v___x_1880_);
v___x_1882_ = v___x_1863_;
goto v_reusejp_1881_;
}
else
{
lean_object* v_reuseFailAlloc_1883_; 
v_reuseFailAlloc_1883_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1883_, 0, v___x_1880_);
lean_ctor_set(v_reuseFailAlloc_1883_, 1, v_snd_1861_);
v___x_1882_ = v_reuseFailAlloc_1883_;
goto v_reusejp_1881_;
}
v_reusejp_1881_:
{
return v___x_1882_;
}
}
}
}
}
v___jp_1855_:
{
size_t v___x_1857_; size_t v___x_1858_; 
v___x_1857_ = ((size_t)1ULL);
v___x_1858_ = lean_usize_add(v_i_1852_, v___x_1857_);
v_i_1852_ = v___x_1858_;
v_b_1853_ = v_a_1856_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1___boxed(lean_object* v___x_1886_, lean_object* v_as_1887_, lean_object* v_sz_1888_, lean_object* v_i_1889_, lean_object* v_b_1890_, lean_object* v___y_1891_){
_start:
{
size_t v_sz_boxed_1892_; size_t v_i_boxed_1893_; lean_object* v_res_1894_; 
v_sz_boxed_1892_ = lean_unbox_usize(v_sz_1888_);
lean_dec(v_sz_1888_);
v_i_boxed_1893_ = lean_unbox_usize(v_i_1889_);
lean_dec(v_i_1889_);
v_res_1894_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1(v___x_1886_, v_as_1887_, v_sz_boxed_1892_, v_i_boxed_1893_, v_b_1890_);
lean_dec_ref(v_as_1887_);
return v_res_1894_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__2(void){
_start:
{
lean_object* v___x_1897_; lean_object* v___x_1898_; 
v___x_1897_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__1));
v___x_1898_ = l_Lake_BuildTrace_nil(v___x_1897_);
return v___x_1898_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__8(void){
_start:
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1913_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__2, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__2);
v___x_1914_ = lean_box(0);
v___x_1915_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1915_, 0, v___x_1914_);
lean_ctor_set(v___x_1915_, 1, v___x_1913_);
return v___x_1915_;
}
}
static size_t _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__9(void){
_start:
{
lean_object* v___x_1916_; size_t v_sz_1917_; 
v___x_1916_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__7));
v_sz_1917_ = lean_array_size(v___x_1916_);
return v_sz_1917_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2(size_t v_sz_1918_, size_t v_i_1919_, lean_object* v_bs_1920_){
_start:
{
uint8_t v___x_1922_; 
v___x_1922_ = lean_usize_dec_lt(v_i_1919_, v_sz_1918_);
if (v___x_1922_ == 0)
{
return v_bs_1920_;
}
else
{
lean_object* v_v_1923_; lean_object* v_config_1924_; lean_object* v_dir_1925_; uint8_t v_bootstrap_1926_; lean_object* v_buildDir_1927_; lean_object* v___x_1928_; lean_object* v_bs_x27_1929_; lean_object* v_val_1931_; 
v_v_1923_ = lean_array_uget_borrowed(v_bs_1920_, v_i_1919_);
v_config_1924_ = lean_ctor_get(v_v_1923_, 6);
v_dir_1925_ = lean_ctor_get(v_v_1923_, 4);
lean_inc_ref(v_dir_1925_);
v_bootstrap_1926_ = lean_ctor_get_uint8(v_config_1924_, sizeof(void*)*29);
v_buildDir_1927_ = lean_ctor_get(v_config_1924_, 5);
lean_inc_ref(v_buildDir_1927_);
v___x_1928_ = lean_unsigned_to_nat(0u);
v_bs_x27_1929_ = lean_array_uset(v_bs_1920_, v_i_1919_, v___x_1928_);
if (v_bootstrap_1926_ == 0)
{
lean_object* v___x_1936_; 
lean_dec_ref(v_buildDir_1927_);
lean_dec_ref(v_dir_1925_);
v___x_1936_ = lean_box(0);
v_val_1931_ = v___x_1936_;
goto v___jp_1930_;
}
else
{
lean_object* v___x_1937_; lean_object* v___x_1938_; lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; size_t v_sz_1943_; size_t v___x_1944_; lean_object* v___x_1945_; lean_object* v_fst_1946_; 
v___x_1937_ = l_System_FilePath_normalize(v_buildDir_1927_);
v___x_1938_ = l_Lake_joinRelative(v_dir_1925_, v___x_1937_);
v___x_1939_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__0));
v___x_1940_ = l_Lake_joinRelative(v___x_1938_, v___x_1939_);
v___x_1941_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__7));
v___x_1942_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__8, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__8_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__8);
v_sz_1943_ = lean_usize_once(&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__9, &l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__9_once, _init_l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___closed__9);
v___x_1944_ = ((size_t)0ULL);
lean_inc_ref(v___x_1940_);
v___x_1945_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__1(v___x_1940_, v___x_1941_, v_sz_1943_, v___x_1944_, v___x_1942_);
v_fst_1946_ = lean_ctor_get(v___x_1945_, 0);
if (lean_obj_tag(v_fst_1946_) == 0)
{
lean_object* v_snd_1947_; lean_object* v___x_1949_; uint8_t v_isShared_1950_; uint8_t v_isSharedCheck_1955_; 
v_snd_1947_ = lean_ctor_get(v___x_1945_, 1);
v_isSharedCheck_1955_ = !lean_is_exclusive(v___x_1945_);
if (v_isSharedCheck_1955_ == 0)
{
lean_object* v_unused_1956_; 
v_unused_1956_ = lean_ctor_get(v___x_1945_, 0);
lean_dec(v_unused_1956_);
v___x_1949_ = v___x_1945_;
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
else
{
lean_inc(v_snd_1947_);
lean_dec(v___x_1945_);
v___x_1949_ = lean_box(0);
v_isShared_1950_ = v_isSharedCheck_1955_;
goto v_resetjp_1948_;
}
v_resetjp_1948_:
{
lean_object* v___x_1952_; 
if (v_isShared_1950_ == 0)
{
lean_ctor_set(v___x_1949_, 0, v___x_1940_);
v___x_1952_ = v___x_1949_;
goto v_reusejp_1951_;
}
else
{
lean_object* v_reuseFailAlloc_1954_; 
v_reuseFailAlloc_1954_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1954_, 0, v___x_1940_);
lean_ctor_set(v_reuseFailAlloc_1954_, 1, v_snd_1947_);
v___x_1952_ = v_reuseFailAlloc_1954_;
goto v_reusejp_1951_;
}
v_reusejp_1951_:
{
lean_object* v___x_1953_; 
v___x_1953_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1953_, 0, v___x_1952_);
v_val_1931_ = v___x_1953_;
goto v___jp_1930_;
}
}
}
else
{
lean_object* v_val_1957_; 
lean_inc_ref(v_fst_1946_);
lean_dec_ref(v___x_1945_);
lean_dec_ref(v___x_1940_);
v_val_1957_ = lean_ctor_get(v_fst_1946_, 0);
lean_inc(v_val_1957_);
lean_dec_ref_known(v_fst_1946_, 1);
v_val_1931_ = v_val_1957_;
goto v___jp_1930_;
}
}
v___jp_1930_:
{
size_t v___x_1932_; size_t v___x_1933_; lean_object* v___x_1934_; 
v___x_1932_ = ((size_t)1ULL);
v___x_1933_ = lean_usize_add(v_i_1919_, v___x_1932_);
v___x_1934_ = lean_array_uset(v_bs_x27_1929_, v_i_1919_, v_val_1931_);
v_i_1919_ = v___x_1933_;
v_bs_1920_ = v___x_1934_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2___boxed(lean_object* v_sz_1958_, lean_object* v_i_1959_, lean_object* v_bs_1960_, lean_object* v___y_1961_){
_start:
{
size_t v_sz_boxed_1962_; size_t v_i_boxed_1963_; lean_object* v_res_1964_; 
v_sz_boxed_1962_ = lean_unbox_usize(v_sz_1958_);
lean_dec(v_sz_1958_);
v_i_boxed_1963_ = lean_unbox_usize(v_i_1959_);
lean_dec(v_i_1959_);
v_res_1964_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2(v_sz_boxed_1962_, v_i_boxed_1963_, v_bs_1960_);
return v_res_1964_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__1(void){
_start:
{
lean_object* v___x_1966_; lean_object* v___x_1967_; lean_object* v___x_1968_; 
v___x_1966_ = l_Lean_versionStringCore;
v___x_1967_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__0));
v___x_1968_ = lean_string_append(v___x_1967_, v___x_1966_);
return v___x_1968_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__3(void){
_start:
{
lean_object* v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1970_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__2));
v___x_1971_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__1, &l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__1_once, _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__1);
v___x_1972_ = lean_string_append(v___x_1971_, v___x_1970_);
return v___x_1972_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__4(void){
_start:
{
lean_object* v___x_1973_; lean_object* v___x_1974_; 
v___x_1973_ = lean_unsigned_to_nat(0u);
v___x_1974_ = lean_nat_to_int(v___x_1973_);
return v___x_1974_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__5(void){
_start:
{
uint32_t v___x_1975_; lean_object* v___x_1976_; lean_object* v___x_1977_; 
v___x_1975_ = 0;
v___x_1976_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__4, &l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__4_once, _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__4);
v___x_1977_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_1977_, 0, v___x_1976_);
lean_ctor_set_uint32(v___x_1977_, sizeof(void*)*1, v___x_1975_);
return v___x_1977_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__6(void){
_start:
{
lean_object* v___x_1978_; lean_object* v___x_1979_; lean_object* v___x_1980_; 
v___x_1978_ = lean_box(0);
v___x_1979_ = lean_unsigned_to_nat(16u);
v___x_1980_ = lean_mk_array(v___x_1979_, v___x_1978_);
return v___x_1980_;
}
}
static lean_object* _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__7(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; lean_object* v___x_1983_; 
v___x_1981_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__6, &l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__6_once, _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__6);
v___x_1982_ = lean_unsigned_to_nat(0u);
v___x_1983_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1983_, 0, v___x_1982_);
lean_ctor_set(v___x_1983_, 1, v___x_1981_);
return v___x_1983_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext(lean_object* v_ws_1986_, lean_object* v_cfg_1987_, lean_object* v_jobs_1988_, lean_object* v_cancelTk_x3f_1989_){
_start:
{
uint8_t v___y_1992_; uint8_t v___y_1993_; lean_object* v___y_1994_; lean_object* v___y_1995_; lean_object* v___y_1996_; lean_object* v___y_1997_; uint8_t v___y_1998_; lean_object* v___y_1999_; uint8_t v___y_2000_; uint8_t v___y_2001_; lean_object* v___y_2002_; uint8_t v___y_2003_; lean_object* v_val_2004_; uint8_t v___y_2022_; lean_object* v___y_2023_; lean_object* v___y_2024_; lean_object* v___y_2025_; uint8_t v___y_2026_; lean_object* v___y_2027_; lean_object* v___y_2028_; uint8_t v___y_2029_; lean_object* v___y_2030_; uint8_t v___y_2031_; uint8_t v___y_2032_; uint8_t v___y_2033_; lean_object* v_val_2036_; uint8_t v___x_2064_; 
v___x_2064_ = l_System_Platform_isOSX;
if (v___x_2064_ == 0)
{
lean_object* v_macosxDeploymentTarget_x3f_2065_; 
v_macosxDeploymentTarget_x3f_2065_ = lean_ctor_get(v_cfg_1987_, 4);
lean_inc(v_macosxDeploymentTarget_x3f_2065_);
v_val_2036_ = v_macosxDeploymentTarget_x3f_2065_;
goto v___jp_2035_;
}
else
{
lean_object* v_macosxDeploymentTarget_x3f_2066_; 
v_macosxDeploymentTarget_x3f_2066_ = lean_ctor_get(v_cfg_1987_, 4);
if (lean_obj_tag(v_macosxDeploymentTarget_x3f_2066_) == 0)
{
lean_object* v___x_2067_; lean_object* v___x_2068_; lean_object* v___y_2070_; 
v___x_2067_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__8));
v___x_2068_ = lean_io_getenv(v___x_2067_);
if (lean_obj_tag(v___x_2068_) == 0)
{
lean_object* v___x_2072_; 
v___x_2072_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__9));
v___y_2070_ = v___x_2072_;
goto v___jp_2069_;
}
else
{
lean_object* v_val_2073_; 
v_val_2073_ = lean_ctor_get(v___x_2068_, 0);
lean_inc(v_val_2073_);
lean_dec_ref_known(v___x_2068_, 1);
v___y_2070_ = v_val_2073_;
goto v___jp_2069_;
}
v___jp_2069_:
{
lean_object* v___x_2071_; 
v___x_2071_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2071_, 0, v___y_2070_);
v_val_2036_ = v___x_2071_;
goto v___jp_2035_;
}
}
else
{
lean_inc_ref(v_macosxDeploymentTarget_x3f_2066_);
v_val_2036_ = v_macosxDeploymentTarget_x3f_2066_;
goto v___jp_2035_;
}
}
v___jp_1991_:
{
lean_object* v_lakeEnv_2005_; lean_object* v_packages_2006_; size_t v_sz_2007_; size_t v___x_2008_; lean_object* v___x_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; uint64_t v___x_2012_; uint64_t v___x_2013_; uint64_t v___x_2014_; lean_object* v___x_2015_; lean_object* v___x_2016_; lean_object* v___x_2017_; lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v___x_2020_; 
v_lakeEnv_2005_ = lean_ctor_get(v_ws_1986_, 0);
v_packages_2006_ = lean_ctor_get(v_ws_1986_, 4);
v_sz_2007_ = lean_array_size(v_packages_2006_);
v___x_2008_ = ((size_t)0ULL);
lean_inc_ref(v_packages_2006_);
v___x_2009_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Run_0__Lake_mkBuildContext_spec__2(v_sz_2007_, v___x_2008_, v_packages_2006_);
v___x_2010_ = lean_alloc_ctor(0, 6, 6);
lean_ctor_set(v___x_2010_, 0, v___y_1996_);
lean_ctor_set(v___x_2010_, 1, v___y_1997_);
lean_ctor_set(v___x_2010_, 2, v___y_1995_);
lean_ctor_set(v___x_2010_, 3, v___y_1994_);
lean_ctor_set(v___x_2010_, 4, v___y_1999_);
lean_ctor_set(v___x_2010_, 5, v___y_2002_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*6, v___y_2003_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*6 + 1, v___y_2001_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*6 + 2, v___y_2000_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*6 + 3, v___y_1992_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*6 + 4, v___y_1993_);
lean_ctor_set_uint8(v___x_2010_, sizeof(void*)*6 + 5, v___y_1998_);
v___x_2011_ = l_Lake_Env_leanGithash(v_lakeEnv_2005_);
v___x_2012_ = l_Lake_Hash_nil;
v___x_2013_ = lean_string_hash(v___x_2011_);
v___x_2014_ = lean_uint64_mix_hash(v___x_2012_, v___x_2013_);
v___x_2015_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__3, &l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__3_once, _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__3);
v___x_2016_ = lean_string_append(v___x_2015_, v___x_2011_);
lean_dec_ref(v___x_2011_);
v___x_2017_ = lean_box(0);
v___x_2018_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__5, &l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__5_once, _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__5);
v___x_2019_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_2019_, 0, v___x_2016_);
lean_ctor_set(v___x_2019_, 1, v___x_2017_);
lean_ctor_set(v___x_2019_, 2, v___x_2018_);
lean_ctor_set_uint64(v___x_2019_, sizeof(void*)*3, v___x_2014_);
v___x_2020_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v___x_2020_, 0, v___x_2010_);
lean_ctor_set(v___x_2020_, 1, v_ws_1986_);
lean_ctor_set(v___x_2020_, 2, v___x_2019_);
lean_ctor_set(v___x_2020_, 3, v___x_2009_);
lean_ctor_set(v___x_2020_, 4, v_jobs_1988_);
lean_ctor_set(v___x_2020_, 5, v_val_2004_);
lean_ctor_set(v___x_2020_, 6, v_cancelTk_x3f_1989_);
return v___x_2020_;
}
v___jp_2021_:
{
lean_object* v___x_2034_; 
v___x_2034_ = lean_box(0);
v___y_1992_ = v___y_2022_;
v___y_1993_ = v___y_2029_;
v___y_1994_ = v___y_2030_;
v___y_1995_ = v___y_2023_;
v___y_1996_ = v___y_2024_;
v___y_1997_ = v___y_2025_;
v___y_1998_ = v___y_2026_;
v___y_1999_ = v___y_2027_;
v___y_2000_ = v___y_2031_;
v___y_2001_ = v___y_2032_;
v___y_2002_ = v___y_2028_;
v___y_2003_ = v___y_2033_;
v_val_2004_ = v___x_2034_;
goto v___jp_1991_;
}
v___jp_2035_:
{
lean_object* v_outputsFile_x3f_2037_; 
v_outputsFile_x3f_2037_ = lean_ctor_get(v_cfg_1987_, 1);
lean_inc(v_outputsFile_x3f_2037_);
if (lean_obj_tag(v_outputsFile_x3f_2037_) == 0)
{
lean_object* v_toLogConfig_2038_; uint8_t v_oldMode_2039_; uint8_t v_trustHash_2040_; uint8_t v_noBuild_2041_; uint8_t v_failFast_2042_; uint8_t v_verbosity_2043_; uint8_t v_showSuccess_2044_; lean_object* v_outputsIdx_2045_; lean_object* v_leanOptOverrides_2046_; lean_object* v_maxRevs_2047_; 
v_toLogConfig_2038_ = lean_ctor_get(v_cfg_1987_, 0);
lean_inc_ref(v_toLogConfig_2038_);
v_oldMode_2039_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6);
v_trustHash_2040_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 1);
v_noBuild_2041_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 2);
v_failFast_2042_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 3);
v_verbosity_2043_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 4);
v_showSuccess_2044_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 5);
v_outputsIdx_2045_ = lean_ctor_get(v_cfg_1987_, 2);
lean_inc(v_outputsIdx_2045_);
v_leanOptOverrides_2046_ = lean_ctor_get(v_cfg_1987_, 3);
lean_inc(v_leanOptOverrides_2046_);
v_maxRevs_2047_ = lean_ctor_get(v_cfg_1987_, 5);
lean_inc(v_maxRevs_2047_);
lean_dec_ref(v_cfg_1987_);
v___y_2022_ = v_failFast_2042_;
v___y_2023_ = v_outputsIdx_2045_;
v___y_2024_ = v_toLogConfig_2038_;
v___y_2025_ = v_outputsFile_x3f_2037_;
v___y_2026_ = v_showSuccess_2044_;
v___y_2027_ = v_val_2036_;
v___y_2028_ = v_maxRevs_2047_;
v___y_2029_ = v_verbosity_2043_;
v___y_2030_ = v_leanOptOverrides_2046_;
v___y_2031_ = v_noBuild_2041_;
v___y_2032_ = v_trustHash_2040_;
v___y_2033_ = v_oldMode_2039_;
goto v___jp_2021_;
}
else
{
lean_object* v_toLogConfig_2048_; uint8_t v_oldMode_2049_; uint8_t v_trustHash_2050_; uint8_t v_noBuild_2051_; uint8_t v_failFast_2052_; uint8_t v_verbosity_2053_; uint8_t v_showSuccess_2054_; lean_object* v_outputsIdx_2055_; lean_object* v_leanOptOverrides_2056_; lean_object* v_maxRevs_2057_; lean_object* v_packages_2058_; lean_object* v___x_2059_; uint8_t v___x_2060_; 
v_toLogConfig_2048_ = lean_ctor_get(v_cfg_1987_, 0);
lean_inc_ref(v_toLogConfig_2048_);
v_oldMode_2049_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6);
v_trustHash_2050_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 1);
v_noBuild_2051_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 2);
v_failFast_2052_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 3);
v_verbosity_2053_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 4);
v_showSuccess_2054_ = lean_ctor_get_uint8(v_cfg_1987_, sizeof(void*)*6 + 5);
v_outputsIdx_2055_ = lean_ctor_get(v_cfg_1987_, 2);
lean_inc(v_outputsIdx_2055_);
v_leanOptOverrides_2056_ = lean_ctor_get(v_cfg_1987_, 3);
lean_inc(v_leanOptOverrides_2056_);
v_maxRevs_2057_ = lean_ctor_get(v_cfg_1987_, 5);
lean_inc(v_maxRevs_2057_);
lean_dec_ref(v_cfg_1987_);
v_packages_2058_ = lean_ctor_get(v_ws_1986_, 4);
v___x_2059_ = lean_array_get_size(v_packages_2058_);
v___x_2060_ = lean_nat_dec_lt(v_outputsIdx_2055_, v___x_2059_);
if (v___x_2060_ == 0)
{
v___y_2022_ = v_failFast_2052_;
v___y_2023_ = v_outputsIdx_2055_;
v___y_2024_ = v_toLogConfig_2048_;
v___y_2025_ = v_outputsFile_x3f_2037_;
v___y_2026_ = v_showSuccess_2054_;
v___y_2027_ = v_val_2036_;
v___y_2028_ = v_maxRevs_2057_;
v___y_2029_ = v_verbosity_2053_;
v___y_2030_ = v_leanOptOverrides_2056_;
v___y_2031_ = v_noBuild_2051_;
v___y_2032_ = v_trustHash_2050_;
v___y_2033_ = v_oldMode_2049_;
goto v___jp_2021_;
}
else
{
lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; 
v___x_2061_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__7, &l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__7_once, _init_l___private_Lake_Build_Run_0__Lake_mkBuildContext___closed__7);
v___x_2062_ = lean_st_mk_ref(v___x_2061_);
v___x_2063_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2063_, 0, v___x_2062_);
v___y_1992_ = v_failFast_2052_;
v___y_1993_ = v_verbosity_2053_;
v___y_1994_ = v_leanOptOverrides_2056_;
v___y_1995_ = v_outputsIdx_2055_;
v___y_1996_ = v_toLogConfig_2048_;
v___y_1997_ = v_outputsFile_x3f_2037_;
v___y_1998_ = v_showSuccess_2054_;
v___y_1999_ = v_val_2036_;
v___y_2000_ = v_noBuild_2051_;
v___y_2001_ = v_trustHash_2050_;
v___y_2002_ = v_maxRevs_2057_;
v___y_2003_ = v_oldMode_2049_;
v_val_2004_ = v___x_2063_;
goto v___jp_1991_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_mkBuildContext___boxed(lean_object* v_ws_2074_, lean_object* v_cfg_2075_, lean_object* v_jobs_2076_, lean_object* v_cancelTk_x3f_2077_, lean_object* v_a_2078_){
_start:
{
lean_object* v_res_2079_; 
v_res_2079_ = l___private_Lake_Build_Run_0__Lake_mkBuildContext(v_ws_2074_, v_cfg_2075_, v_jobs_2076_, v_cancelTk_x3f_2077_);
return v_res_2079_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg(lean_object* v_mutex_2080_, lean_object* v_k_2081_){
_start:
{
lean_object* v_ref_2083_; lean_object* v_mutex_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
v_ref_2083_ = lean_ctor_get(v_mutex_2080_, 0);
lean_inc(v_ref_2083_);
v_mutex_2084_ = lean_ctor_get(v_mutex_2080_, 1);
lean_inc(v_mutex_2084_);
lean_dec_ref(v_mutex_2080_);
v___x_2085_ = lean_io_basemutex_lock(v_mutex_2084_);
v___x_2086_ = lean_apply_2(v_k_2081_, v_ref_2083_, lean_box(0));
v___x_2087_ = lean_io_basemutex_unlock(v_mutex_2084_);
lean_dec(v_mutex_2084_);
return v___x_2086_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg___boxed(lean_object* v_mutex_2088_, lean_object* v_k_2089_, lean_object* v___y_2090_){
_start:
{
lean_object* v_res_2091_; 
v_res_2091_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg(v_mutex_2088_, v_k_2089_);
return v_res_2091_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0(lean_object* v_00_u03b1_2092_, lean_object* v_00_u03b2_2093_, lean_object* v_mutex_2094_, lean_object* v_k_2095_){
_start:
{
lean_object* v___x_2097_; 
v___x_2097_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg(v_mutex_2094_, v_k_2095_);
return v___x_2097_;
}
}
LEAN_EXPORT lean_object* l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___boxed(lean_object* v_00_u03b1_2098_, lean_object* v_00_u03b2_2099_, lean_object* v_mutex_2100_, lean_object* v_k_2101_, lean_object* v___y_2102_){
_start:
{
lean_object* v_res_2103_; 
v_res_2103_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0(v_00_u03b1_2098_, v_00_u03b2_2099_, v_mutex_2100_, v_k_2101_);
return v_res_2103_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__0(lean_object* v_x_2104_){
_start:
{
lean_object* v___x_2106_; 
v___x_2106_ = lean_st_ref_get(v_x_2104_);
return v___x_2106_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__0___boxed(lean_object* v_x_2107_, lean_object* v___y_2108_){
_start:
{
lean_object* v_res_2109_; 
v_res_2109_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__0(v_x_2107_);
lean_dec(v_x_2107_);
return v_res_2109_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__1(lean_object* v_build_2110_, lean_object* v___y_2111_, lean_object* v___y_2112_, lean_object* v___y_2113_, lean_object* v___y_2114_, lean_object* v___y_2115_, lean_object* v___y_2116_){
_start:
{
lean_object* v_log_2118_; uint8_t v_action_2119_; uint8_t v_wantsRebuild_2120_; uint8_t v_canceled_2121_; lean_object* v_trace_2122_; lean_object* v_buildTime_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2152_; 
v_log_2118_ = lean_ctor_get(v___y_2116_, 0);
v_action_2119_ = lean_ctor_get_uint8(v___y_2116_, sizeof(void*)*3);
v_wantsRebuild_2120_ = lean_ctor_get_uint8(v___y_2116_, sizeof(void*)*3 + 1);
v_canceled_2121_ = lean_ctor_get_uint8(v___y_2116_, sizeof(void*)*3 + 2);
v_trace_2122_ = lean_ctor_get(v___y_2116_, 1);
v_buildTime_2123_ = lean_ctor_get(v___y_2116_, 2);
v_isSharedCheck_2152_ = !lean_is_exclusive(v___y_2116_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2125_ = v___y_2116_;
v_isShared_2126_ = v_isSharedCheck_2152_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_buildTime_2123_);
lean_inc(v_trace_2122_);
lean_inc(v_log_2118_);
lean_dec(v___y_2116_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2152_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2127_; 
v___x_2127_ = lean_apply_7(v_build_2110_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v_log_2118_, lean_box(0));
if (lean_obj_tag(v___x_2127_) == 0)
{
lean_object* v_a_2128_; lean_object* v_a_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2139_; 
v_a_2128_ = lean_ctor_get(v___x_2127_, 0);
v_a_2129_ = lean_ctor_get(v___x_2127_, 1);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2131_ = v___x_2127_;
v_isShared_2132_ = v_isSharedCheck_2139_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_a_2129_);
lean_inc(v_a_2128_);
lean_dec(v___x_2127_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2139_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2134_; 
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v_a_2129_);
v___x_2134_ = v___x_2125_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_a_2129_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v_trace_2122_);
lean_ctor_set(v_reuseFailAlloc_2138_, 2, v_buildTime_2123_);
lean_ctor_set_uint8(v_reuseFailAlloc_2138_, sizeof(void*)*3, v_action_2119_);
lean_ctor_set_uint8(v_reuseFailAlloc_2138_, sizeof(void*)*3 + 1, v_wantsRebuild_2120_);
lean_ctor_set_uint8(v_reuseFailAlloc_2138_, sizeof(void*)*3 + 2, v_canceled_2121_);
v___x_2134_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
lean_object* v___x_2136_; 
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 1, v___x_2134_);
v___x_2136_ = v___x_2131_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_a_2128_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
else
{
lean_object* v_a_2140_; lean_object* v_a_2141_; lean_object* v___x_2143_; uint8_t v_isShared_2144_; uint8_t v_isSharedCheck_2151_; 
v_a_2140_ = lean_ctor_get(v___x_2127_, 0);
v_a_2141_ = lean_ctor_get(v___x_2127_, 1);
v_isSharedCheck_2151_ = !lean_is_exclusive(v___x_2127_);
if (v_isSharedCheck_2151_ == 0)
{
v___x_2143_ = v___x_2127_;
v_isShared_2144_ = v_isSharedCheck_2151_;
goto v_resetjp_2142_;
}
else
{
lean_inc(v_a_2141_);
lean_inc(v_a_2140_);
lean_dec(v___x_2127_);
v___x_2143_ = lean_box(0);
v_isShared_2144_ = v_isSharedCheck_2151_;
goto v_resetjp_2142_;
}
v_resetjp_2142_:
{
lean_object* v___x_2146_; 
if (v_isShared_2126_ == 0)
{
lean_ctor_set(v___x_2125_, 0, v_a_2141_);
v___x_2146_ = v___x_2125_;
goto v_reusejp_2145_;
}
else
{
lean_object* v_reuseFailAlloc_2150_; 
v_reuseFailAlloc_2150_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2150_, 0, v_a_2141_);
lean_ctor_set(v_reuseFailAlloc_2150_, 1, v_trace_2122_);
lean_ctor_set(v_reuseFailAlloc_2150_, 2, v_buildTime_2123_);
lean_ctor_set_uint8(v_reuseFailAlloc_2150_, sizeof(void*)*3, v_action_2119_);
lean_ctor_set_uint8(v_reuseFailAlloc_2150_, sizeof(void*)*3 + 1, v_wantsRebuild_2120_);
lean_ctor_set_uint8(v_reuseFailAlloc_2150_, sizeof(void*)*3 + 2, v_canceled_2121_);
v___x_2146_ = v_reuseFailAlloc_2150_;
goto v_reusejp_2145_;
}
v_reusejp_2145_:
{
lean_object* v___x_2148_; 
if (v_isShared_2144_ == 0)
{
lean_ctor_set(v___x_2143_, 1, v___x_2146_);
v___x_2148_ = v___x_2143_;
goto v_reusejp_2147_;
}
else
{
lean_object* v_reuseFailAlloc_2149_; 
v_reuseFailAlloc_2149_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2149_, 0, v_a_2140_);
lean_ctor_set(v_reuseFailAlloc_2149_, 1, v___x_2146_);
v___x_2148_ = v_reuseFailAlloc_2149_;
goto v_reusejp_2147_;
}
v_reusejp_2147_:
{
return v___x_2148_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__1___boxed(lean_object* v_build_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_){
_start:
{
lean_object* v_res_2161_; 
v_res_2161_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__1(v_build_2153_, v___y_2154_, v___y_2155_, v___y_2156_, v___y_2157_, v___y_2158_, v___y_2159_);
return v_res_2161_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(lean_object* v_bctx_2164_, lean_object* v_build_2165_, lean_object* v_caption_2166_){
_start:
{
lean_object* v___f_2168_; lean_object* v___f_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; lean_object* v___x_2172_; lean_object* v___x_2173_; lean_object* v___x_2174_; lean_object* v___x_2175_; lean_object* v___x_2176_; lean_object* v___x_2177_; lean_object* v___x_2178_; 
v___f_2168_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__0));
v___f_2169_ = lean_alloc_closure((void*)(l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___lam__1___boxed), 8, 1);
lean_closure_set(v___f_2169_, 0, v_build_2165_);
v___x_2170_ = lean_box(0);
v___x_2171_ = lean_unsigned_to_nat(0u);
v___x_2172_ = lean_box(0);
v___x_2173_ = lean_box(1);
v___x_2174_ = lean_box(0);
v___x_2175_ = l_Std_Mutex_new___redArg(v___x_2173_);
v___x_2176_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___closed__1));
v___x_2177_ = l_Lake_Job_async___redArg(v___x_2170_, v___f_2169_, v___x_2171_, v_caption_2166_, v___x_2176_, v___x_2174_, v___x_2172_, v___x_2175_, v_bctx_2164_);
v___x_2178_ = l_Std_Mutex_atomically___at___00__private_Lake_Build_Run_0__Lake_Workspace_startBuild_spec__0___redArg(v___x_2175_, v___f_2168_);
lean_dec(v___x_2178_);
return v___x_2177_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg___boxed(lean_object* v_bctx_2179_, lean_object* v_build_2180_, lean_object* v_caption_2181_, lean_object* v_a_2182_){
_start:
{
lean_object* v_res_2183_; 
v_res_2183_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(v_bctx_2179_, v_build_2180_, v_caption_2181_);
lean_dec_ref(v_bctx_2179_);
return v_res_2183_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild(lean_object* v_00_u03b1_2184_, lean_object* v_bctx_2185_, lean_object* v_build_2186_, lean_object* v_caption_2187_){
_start:
{
lean_object* v___x_2189_; 
v___x_2189_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(v_bctx_2185_, v_build_2186_, v_caption_2187_);
return v___x_2189_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___boxed(lean_object* v_00_u03b1_2190_, lean_object* v_bctx_2191_, lean_object* v_build_2192_, lean_object* v_caption_2193_, lean_object* v_a_2194_){
_start:
{
lean_object* v_res_2195_; 
v_res_2195_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild(v_00_u03b1_2190_, v_bctx_2191_, v_build_2192_, v_caption_2193_);
lean_dec_ref(v_bctx_2191_);
return v_res_2195_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1(lean_object* v___x_2196_, uint8_t v___x_2197_, uint8_t v___x_2198_, lean_object* v_as_2199_, size_t v_i_2200_, size_t v_stop_2201_, lean_object* v_b_2202_){
_start:
{
uint8_t v___x_2204_; 
v___x_2204_ = lean_usize_dec_eq(v_i_2200_, v_stop_2201_);
if (v___x_2204_ == 0)
{
lean_object* v___x_2205_; lean_object* v___x_2206_; size_t v___x_2207_; size_t v___x_2208_; 
v___x_2205_ = lean_array_uget_borrowed(v_as_2199_, v_i_2200_);
lean_inc_ref(v___x_2196_);
v___x_2206_ = l_Lake_logToStream(v___x_2205_, v___x_2196_, v___x_2197_, v___x_2198_);
v___x_2207_ = ((size_t)1ULL);
v___x_2208_ = lean_usize_add(v_i_2200_, v___x_2207_);
v_i_2200_ = v___x_2208_;
v_b_2202_ = v___x_2206_;
goto _start;
}
else
{
lean_dec_ref(v___x_2196_);
return v_b_2202_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1___boxed(lean_object* v___x_2210_, lean_object* v___x_2211_, lean_object* v___x_2212_, lean_object* v_as_2213_, lean_object* v_i_2214_, lean_object* v_stop_2215_, lean_object* v_b_2216_, lean_object* v___y_2217_){
_start:
{
uint8_t v___x_1098__boxed_2218_; uint8_t v___x_1099__boxed_2219_; size_t v_i_boxed_2220_; size_t v_stop_boxed_2221_; lean_object* v_res_2222_; 
v___x_1098__boxed_2218_ = lean_unbox(v___x_2211_);
v___x_1099__boxed_2219_ = lean_unbox(v___x_2212_);
v_i_boxed_2220_ = lean_unbox_usize(v_i_2214_);
lean_dec(v_i_2214_);
v_stop_boxed_2221_ = lean_unbox_usize(v_stop_2215_);
lean_dec(v_stop_2215_);
v_res_2222_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1(v___x_2210_, v___x_1098__boxed_2218_, v___x_1099__boxed_2219_, v_as_2213_, v_i_boxed_2220_, v_stop_boxed_2221_, v_b_2216_);
lean_dec_ref(v_as_2213_);
return v_res_2222_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__0(lean_object* v___x_2223_, lean_object* v___x_2224_, lean_object* v_x_2225_, lean_object* v_x_2226_){
_start:
{
if (lean_obj_tag(v_x_2225_) == 0)
{
if (lean_obj_tag(v_x_2226_) == 0)
{
uint8_t v___x_2227_; 
v___x_2227_ = 1;
return v___x_2227_;
}
else
{
uint8_t v___x_2228_; 
v___x_2228_ = 0;
return v___x_2228_;
}
}
else
{
if (lean_obj_tag(v_x_2226_) == 0)
{
uint8_t v___x_2229_; 
v___x_2229_ = 0;
return v___x_2229_;
}
else
{
lean_object* v_val_2230_; uint8_t v___x_2231_; 
v_val_2230_ = lean_ctor_get(v_x_2226_, 0);
v___x_2231_ = lean_unbox(v_val_2230_);
if (v___x_2231_ == 0)
{
lean_object* v_val_2232_; uint8_t v___x_2233_; 
v_val_2232_ = lean_ctor_get(v_x_2225_, 0);
v___x_2233_ = lean_unbox(v_val_2232_);
if (v___x_2233_ == 0)
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_nat_dec_lt(v___x_2223_, v___x_2224_);
return v___x_2234_;
}
else
{
uint8_t v___x_2235_; 
v___x_2235_ = lean_unbox(v_val_2230_);
return v___x_2235_;
}
}
else
{
lean_object* v_val_2236_; uint8_t v___x_2237_; 
v_val_2236_ = lean_ctor_get(v_x_2225_, 0);
v___x_2237_ = lean_unbox(v_val_2236_);
return v___x_2237_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__0___boxed(lean_object* v___x_2238_, lean_object* v___x_2239_, lean_object* v_x_2240_, lean_object* v_x_2241_){
_start:
{
uint8_t v_res_2242_; lean_object* v_r_2243_; 
v_res_2242_ = l_instBEqOption_beq___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__0(v___x_2238_, v___x_2239_, v_x_2240_, v_x_2241_);
lean_dec(v_x_2241_);
lean_dec(v_x_2240_);
lean_dec(v___x_2239_);
lean_dec(v___x_2238_);
v_r_2243_ = lean_box(v_res_2242_);
return v_r_2243_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0(lean_object* v___x_2244_, uint8_t v___x_2245_, uint8_t v___x_2246_, lean_object* v_bctx_2247_, lean_object* v_out_2248_, lean_object* v_outputsFile_2249_){
_start:
{
lean_object* v___y_2254_; lean_object* v___y_2255_; lean_object* v___y_2263_; uint8_t v___y_2264_; lean_object* v___y_2265_; lean_object* v_outputsRef_x3f_2277_; 
v_outputsRef_x3f_2277_ = lean_ctor_get(v_bctx_2247_, 5);
lean_inc(v_outputsRef_x3f_2277_);
if (lean_obj_tag(v_outputsRef_x3f_2277_) == 1)
{
lean_object* v_toContext_2278_; lean_object* v_toBuildConfig_2279_; lean_object* v_val_2280_; lean_object* v___x_2282_; uint8_t v_isShared_2283_; uint8_t v_isSharedCheck_2396_; 
v_toContext_2278_ = lean_ctor_get(v_bctx_2247_, 1);
lean_inc(v_toContext_2278_);
v_toBuildConfig_2279_ = lean_ctor_get(v_bctx_2247_, 0);
lean_inc_ref(v_toBuildConfig_2279_);
lean_dec_ref(v_bctx_2247_);
v_val_2280_ = lean_ctor_get(v_outputsRef_x3f_2277_, 0);
v_isSharedCheck_2396_ = !lean_is_exclusive(v_outputsRef_x3f_2277_);
if (v_isSharedCheck_2396_ == 0)
{
v___x_2282_ = v_outputsRef_x3f_2277_;
v_isShared_2283_ = v_isSharedCheck_2396_;
goto v_resetjp_2281_;
}
else
{
lean_inc(v_val_2280_);
lean_dec(v_outputsRef_x3f_2277_);
v___x_2282_ = lean_box(0);
v_isShared_2283_ = v_isSharedCheck_2396_;
goto v_resetjp_2281_;
}
v_resetjp_2281_:
{
lean_object* v_lakeEnv_2284_; lean_object* v_packages_2285_; uint8_t v_verbosity_2286_; lean_object* v_outputsIdx_2287_; lean_object* v___x_2288_; uint8_t v___x_2289_; 
v_lakeEnv_2284_ = lean_ctor_get(v_toContext_2278_, 0);
lean_inc_ref(v_lakeEnv_2284_);
v_packages_2285_ = lean_ctor_get(v_toContext_2278_, 4);
lean_inc_ref(v_packages_2285_);
lean_dec(v_toContext_2278_);
v_verbosity_2286_ = lean_ctor_get_uint8(v_toBuildConfig_2279_, sizeof(void*)*6 + 4);
v_outputsIdx_2287_ = lean_ctor_get(v_toBuildConfig_2279_, 2);
lean_inc(v_outputsIdx_2287_);
lean_dec_ref(v_toBuildConfig_2279_);
v___x_2288_ = lean_array_get_size(v_packages_2285_);
v___x_2289_ = lean_nat_dec_lt(v_outputsIdx_2287_, v___x_2288_);
if (v___x_2289_ == 0)
{
lean_object* v_putStr_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; 
lean_dec(v_outputsIdx_2287_);
lean_dec_ref(v_packages_2285_);
lean_dec_ref(v_lakeEnv_2284_);
lean_del_object(v___x_2282_);
lean_dec(v_val_2280_);
lean_dec_ref(v_outputsFile_2249_);
lean_dec_ref(v___x_2244_);
v_putStr_2290_ = lean_ctor_get(v_out_2248_, 4);
lean_inc_ref(v_putStr_2290_);
lean_dec_ref(v_out_2248_);
v___x_2291_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__0));
v___x_2292_ = lean_apply_2(v_putStr_2290_, v___x_2291_, lean_box(0));
if (lean_obj_tag(v___x_2292_) == 0)
{
lean_dec_ref_known(v___x_2292_, 1);
goto v___jp_2273_;
}
else
{
lean_object* v_a_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; lean_object* v___x_2298_; lean_object* v___x_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; lean_object* v___x_2305_; lean_object* v___x_2306_; 
v_a_2293_ = lean_ctor_get(v___x_2292_, 0);
lean_inc(v_a_2293_);
lean_dec_ref_known(v___x_2292_, 1);
v___x_2294_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_2295_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_2296_ = lean_unsigned_to_nat(82u);
v___x_2297_ = lean_unsigned_to_nat(4u);
v___x_2298_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_2299_ = lean_io_error_to_string(v_a_2293_);
v___x_2300_ = lean_string_append(v___x_2298_, v___x_2299_);
lean_dec_ref(v___x_2299_);
v___x_2301_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_2302_ = lean_string_append(v___x_2300_, v___x_2301_);
v___x_2303_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__3);
v___x_2304_ = lean_string_append(v___x_2302_, v___x_2303_);
v___x_2305_ = l_mkPanicMessageWithDecl(v___x_2294_, v___x_2295_, v___x_2296_, v___x_2297_, v___x_2304_);
lean_dec_ref(v___x_2304_);
v___x_2306_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_2305_);
goto v___jp_2273_;
}
}
else
{
lean_object* v___x_2307_; lean_object* v_config_2308_; lean_object* v_baseName_2309_; lean_object* v_toLeanConfig_2310_; lean_object* v_enableArtifactCache_x3f_2311_; uint8_t v___y_2313_; uint8_t v___y_2375_; uint8_t v___y_2383_; 
v___x_2307_ = lean_array_fget_borrowed(v_packages_2285_, v_outputsIdx_2287_);
v_config_2308_ = lean_ctor_get(v___x_2307_, 6);
v_baseName_2309_ = lean_ctor_get(v___x_2307_, 1);
lean_inc(v_baseName_2309_);
v_toLeanConfig_2310_ = lean_ctor_get(v_config_2308_, 1);
lean_inc_ref(v_toLeanConfig_2310_);
v_enableArtifactCache_x3f_2311_ = lean_ctor_get(v_config_2308_, 25);
if (lean_obj_tag(v_enableArtifactCache_x3f_2311_) == 0)
{
lean_object* v_enableArtifactCache_x3f_2384_; 
v_enableArtifactCache_x3f_2384_ = lean_ctor_get(v_lakeEnv_2284_, 6);
lean_inc(v_enableArtifactCache_x3f_2384_);
lean_dec_ref(v_lakeEnv_2284_);
if (lean_obj_tag(v_enableArtifactCache_x3f_2384_) == 0)
{
lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v_config_2387_; lean_object* v_enableArtifactCache_x3f_2388_; 
v___x_2385_ = lean_unsigned_to_nat(0u);
v___x_2386_ = lean_array_fget(v_packages_2285_, v___x_2385_);
lean_dec_ref(v_packages_2285_);
v_config_2387_ = lean_ctor_get(v___x_2386_, 6);
lean_inc_ref(v_config_2387_);
lean_dec(v___x_2386_);
v_enableArtifactCache_x3f_2388_ = lean_ctor_get(v_config_2387_, 25);
lean_inc(v_enableArtifactCache_x3f_2388_);
lean_dec_ref(v_config_2387_);
if (lean_obj_tag(v_enableArtifactCache_x3f_2388_) == 0)
{
uint8_t v___x_2389_; 
v___x_2389_ = 0;
v___y_2375_ = v___x_2389_;
goto v___jp_2374_;
}
else
{
lean_object* v_val_2390_; uint8_t v___x_2391_; 
v_val_2390_ = lean_ctor_get(v_enableArtifactCache_x3f_2388_, 0);
lean_inc(v_val_2390_);
lean_dec_ref_known(v_enableArtifactCache_x3f_2388_, 1);
v___x_2391_ = lean_unbox(v_val_2390_);
lean_dec(v_val_2390_);
v___y_2383_ = v___x_2391_;
goto v___jp_2382_;
}
}
else
{
lean_object* v_val_2392_; uint8_t v___x_2393_; 
lean_dec_ref(v_packages_2285_);
v_val_2392_ = lean_ctor_get(v_enableArtifactCache_x3f_2384_, 0);
lean_inc(v_val_2392_);
lean_dec_ref_known(v_enableArtifactCache_x3f_2384_, 1);
v___x_2393_ = lean_unbox(v_val_2392_);
lean_dec(v_val_2392_);
v___y_2383_ = v___x_2393_;
goto v___jp_2382_;
}
}
else
{
lean_object* v_val_2394_; uint8_t v___x_2395_; 
lean_inc_ref(v_enableArtifactCache_x3f_2311_);
lean_dec_ref(v_packages_2285_);
lean_dec_ref(v_lakeEnv_2284_);
v_val_2394_ = lean_ctor_get(v_enableArtifactCache_x3f_2311_, 0);
lean_inc(v_val_2394_);
lean_dec_ref_known(v_enableArtifactCache_x3f_2311_, 1);
v___x_2395_ = lean_unbox(v_val_2394_);
lean_dec(v_val_2394_);
v___y_2383_ = v___x_2395_;
goto v___jp_2382_;
}
v___jp_2312_:
{
lean_object* v___x_2314_; lean_object* v_platformIndependent_2315_; lean_object* v___x_2316_; lean_object* v___x_2318_; 
v___x_2314_ = lean_st_ref_get(v_val_2280_);
lean_dec(v_val_2280_);
v_platformIndependent_2315_ = lean_ctor_get(v_toLeanConfig_2310_, 10);
lean_inc(v_platformIndependent_2315_);
lean_dec_ref(v_toLeanConfig_2310_);
v___x_2316_ = lean_box(v___x_2289_);
if (v_isShared_2283_ == 0)
{
lean_ctor_set(v___x_2282_, 0, v___x_2316_);
v___x_2318_ = v___x_2282_;
goto v_reusejp_2317_;
}
else
{
lean_object* v_reuseFailAlloc_2371_; 
v_reuseFailAlloc_2371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2371_, 0, v___x_2316_);
v___x_2318_ = v_reuseFailAlloc_2371_;
goto v_reusejp_2317_;
}
v_reusejp_2317_:
{
uint8_t v___x_2319_; lean_object* v___x_2320_; lean_object* v___x_2321_; lean_object* v___x_2322_; 
v___x_2319_ = l_instBEqOption_beq___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__0(v_outputsIdx_2287_, v___x_2288_, v_platformIndependent_2315_, v___x_2318_);
lean_dec_ref(v___x_2318_);
lean_dec(v_platformIndependent_2315_);
lean_dec(v_outputsIdx_2287_);
v___x_2320_ = lean_unsigned_to_nat(0u);
v___x_2321_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__6));
v___x_2322_ = l_Lake_CacheMap_writeFile(v_outputsFile_2249_, v___x_2314_, v___x_2319_, v___x_2321_);
if (lean_obj_tag(v___x_2322_) == 0)
{
lean_object* v_a_2323_; lean_object* v___x_2324_; uint8_t v___x_2325_; 
v_a_2323_ = lean_ctor_get(v___x_2322_, 1);
lean_inc(v_a_2323_);
lean_dec_ref_known(v___x_2322_, 2);
v___x_2324_ = lean_array_get_size(v_a_2323_);
v___x_2325_ = lean_nat_dec_eq(v___x_2324_, v___x_2320_);
if (v___x_2325_ == 0)
{
if (v___y_2313_ == 0)
{
lean_dec(v_a_2323_);
lean_dec_ref(v_out_2248_);
lean_dec_ref(v___x_2244_);
goto v___jp_2251_;
}
else
{
lean_object* v_putStr_2326_; lean_object* v___x_2327_; lean_object* v___x_2328_; 
v_putStr_2326_ = lean_ctor_get(v_out_2248_, 4);
lean_inc_ref(v_putStr_2326_);
lean_dec_ref(v_out_2248_);
v___x_2327_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__7));
v___x_2328_ = lean_apply_2(v_putStr_2326_, v___x_2327_, lean_box(0));
if (lean_obj_tag(v___x_2328_) == 0)
{
lean_dec_ref_known(v___x_2328_, 1);
v___y_2254_ = v_a_2323_;
v___y_2255_ = v___x_2320_;
goto v___jp_2253_;
}
else
{
lean_object* v_a_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; lean_object* v___x_2337_; lean_object* v___x_2338_; lean_object* v___x_2339_; lean_object* v___x_2340_; lean_object* v___x_2341_; lean_object* v___x_2342_; lean_object* v___x_2343_; lean_object* v___x_2344_; lean_object* v___x_2345_; lean_object* v___x_2346_; lean_object* v___x_2347_; 
v_a_2329_ = lean_ctor_get(v___x_2328_, 0);
lean_inc(v_a_2329_);
lean_dec_ref_known(v___x_2328_, 1);
v___x_2330_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_2331_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_2332_ = lean_unsigned_to_nat(82u);
v___x_2333_ = lean_unsigned_to_nat(4u);
v___x_2334_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_2335_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_2336_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2335_, v___y_2313_);
v___x_2337_ = lean_string_append(v___x_2334_, v___x_2336_);
lean_dec_ref(v___x_2336_);
v___x_2338_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_2339_ = lean_string_append(v___x_2337_, v___x_2338_);
v___x_2340_ = lean_io_error_to_string(v_a_2329_);
v___x_2341_ = lean_string_append(v___x_2339_, v___x_2340_);
lean_dec_ref(v___x_2340_);
v___x_2342_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_2343_ = lean_string_append(v___x_2341_, v___x_2342_);
v___x_2344_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__10);
v___x_2345_ = lean_string_append(v___x_2343_, v___x_2344_);
v___x_2346_ = l_mkPanicMessageWithDecl(v___x_2330_, v___x_2331_, v___x_2332_, v___x_2333_, v___x_2345_);
lean_dec_ref(v___x_2345_);
v___x_2347_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_2346_);
v___y_2254_ = v_a_2323_;
v___y_2255_ = v___x_2320_;
goto v___jp_2253_;
}
}
}
else
{
lean_dec(v_a_2323_);
lean_dec_ref(v_out_2248_);
lean_dec_ref(v___x_2244_);
goto v___jp_2251_;
}
}
else
{
lean_object* v_a_2348_; lean_object* v_putStr_2349_; lean_object* v___x_2350_; lean_object* v___x_2351_; 
v_a_2348_ = lean_ctor_get(v___x_2322_, 1);
lean_inc(v_a_2348_);
lean_dec_ref_known(v___x_2322_, 2);
v_putStr_2349_ = lean_ctor_get(v_out_2248_, 4);
lean_inc_ref(v_putStr_2349_);
lean_dec_ref(v_out_2248_);
v___x_2350_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__11));
v___x_2351_ = lean_apply_2(v_putStr_2349_, v___x_2350_, lean_box(0));
if (lean_obj_tag(v___x_2351_) == 0)
{
lean_dec_ref_known(v___x_2351_, 1);
v___y_2263_ = v___x_2320_;
v___y_2264_ = v___y_2313_;
v___y_2265_ = v_a_2348_;
goto v___jp_2262_;
}
else
{
lean_object* v_a_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___x_2356_; lean_object* v___x_2357_; lean_object* v___x_2358_; lean_object* v___x_2359_; lean_object* v___x_2360_; lean_object* v___x_2361_; lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___x_2370_; 
v_a_2352_ = lean_ctor_get(v___x_2351_, 0);
lean_inc(v_a_2352_);
lean_dec_ref_known(v___x_2351_, 1);
v___x_2353_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_2354_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_2355_ = lean_unsigned_to_nat(82u);
v___x_2356_ = lean_unsigned_to_nat(4u);
v___x_2357_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__3));
v___x_2358_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__15));
v___x_2359_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2358_, v___x_2289_);
v___x_2360_ = lean_string_append(v___x_2357_, v___x_2359_);
lean_dec_ref(v___x_2359_);
v___x_2361_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__18));
v___x_2362_ = lean_string_append(v___x_2360_, v___x_2361_);
v___x_2363_ = lean_io_error_to_string(v_a_2352_);
v___x_2364_ = lean_string_append(v___x_2362_, v___x_2363_);
lean_dec_ref(v___x_2363_);
v___x_2365_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_2366_ = lean_string_append(v___x_2364_, v___x_2365_);
v___x_2367_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__14);
v___x_2368_ = lean_string_append(v___x_2366_, v___x_2367_);
v___x_2369_ = l_mkPanicMessageWithDecl(v___x_2353_, v___x_2354_, v___x_2355_, v___x_2356_, v___x_2368_);
lean_dec_ref(v___x_2368_);
v___x_2370_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_2369_);
v___y_2263_ = v___x_2320_;
v___y_2264_ = v___y_2313_;
v___y_2265_ = v_a_2348_;
goto v___jp_2262_;
}
}
}
}
v___jp_2372_:
{
if (v_verbosity_2286_ == 2)
{
v___y_2313_ = v___x_2289_;
goto v___jp_2312_;
}
else
{
uint8_t v___x_2373_; 
v___x_2373_ = 0;
v___y_2313_ = v___x_2373_;
goto v___jp_2312_;
}
}
v___jp_2374_:
{
lean_object* v___x_2376_; lean_object* v___x_2377_; lean_object* v___x_2378_; uint8_t v___x_2379_; lean_object* v___x_2380_; lean_object* v___x_2381_; 
v___x_2376_ = l_Lean_Name_toString(v_baseName_2309_, v___y_2375_);
v___x_2377_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__15));
v___x_2378_ = lean_string_append(v___x_2376_, v___x_2377_);
v___x_2379_ = 2;
v___x_2380_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2380_, 0, v___x_2378_);
lean_ctor_set_uint8(v___x_2380_, sizeof(void*)*1, v___x_2379_);
lean_inc_ref(v___x_2244_);
v___x_2381_ = l_Lake_logToStream(v___x_2380_, v___x_2244_, v___x_2245_, v___x_2246_);
lean_dec_ref_known(v___x_2380_, 1);
goto v___jp_2372_;
}
v___jp_2382_:
{
if (v___y_2383_ == 0)
{
v___y_2375_ = v___y_2383_;
goto v___jp_2374_;
}
else
{
lean_dec(v_baseName_2309_);
goto v___jp_2372_;
}
}
}
}
}
else
{
lean_object* v_putStr_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; 
lean_dec(v_outputsRef_x3f_2277_);
lean_dec_ref(v_outputsFile_2249_);
lean_dec_ref(v_bctx_2247_);
lean_dec_ref(v___x_2244_);
v_putStr_2397_ = lean_ctor_get(v_out_2248_, 4);
lean_inc_ref(v_putStr_2397_);
lean_dec_ref(v_out_2248_);
v___x_2398_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__16));
v___x_2399_ = lean_apply_2(v_putStr_2397_, v___x_2398_, lean_box(0));
if (lean_obj_tag(v___x_2399_) == 0)
{
lean_dec_ref_known(v___x_2399_, 1);
goto v___jp_2275_;
}
else
{
lean_object* v_a_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; lean_object* v___x_2405_; lean_object* v___x_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; 
v_a_2400_ = lean_ctor_get(v___x_2399_, 0);
lean_inc(v_a_2400_);
lean_dec_ref_known(v___x_2399_, 1);
v___x_2401_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__1));
v___x_2402_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__2));
v___x_2403_ = lean_unsigned_to_nat(82u);
v___x_2404_ = lean_unsigned_to_nat(4u);
v___x_2405_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_print_x21___closed__19, &l___private_Lake_Build_Run_0__Lake_print_x21___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_print_x21___closed__19);
v___x_2406_ = lean_io_error_to_string(v_a_2400_);
v___x_2407_ = lean_string_append(v___x_2405_, v___x_2406_);
lean_dec_ref(v___x_2406_);
v___x_2408_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_print_x21___closed__20));
v___x_2409_ = lean_string_append(v___x_2407_, v___x_2408_);
v___x_2410_ = lean_obj_once(&l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19, &l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19_once, _init_l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___closed__19);
v___x_2411_ = lean_string_append(v___x_2409_, v___x_2410_);
v___x_2412_ = l_mkPanicMessageWithDecl(v___x_2401_, v___x_2402_, v___x_2403_, v___x_2404_, v___x_2411_);
lean_dec_ref(v___x_2411_);
v___x_2413_ = l_panic___at___00__private_Lake_Build_Run_0__Lake_Monitor_renderProgress_spec__0(v___x_2412_);
goto v___jp_2275_;
}
}
v___jp_2251_:
{
lean_object* v___x_2252_; 
v___x_2252_ = lean_box(0);
return v___x_2252_;
}
v___jp_2253_:
{
lean_object* v___x_2256_; lean_object* v___x_2257_; uint8_t v___x_2258_; 
v___x_2256_ = lean_array_get_size(v___y_2254_);
v___x_2257_ = lean_box(0);
v___x_2258_ = lean_nat_dec_lt(v___y_2255_, v___x_2256_);
if (v___x_2258_ == 0)
{
lean_dec_ref(v___y_2254_);
lean_dec_ref(v___x_2244_);
return v___x_2257_;
}
else
{
size_t v___x_2259_; size_t v___x_2260_; lean_object* v___x_2261_; 
v___x_2259_ = ((size_t)0ULL);
v___x_2260_ = lean_usize_of_nat(v___x_2256_);
v___x_2261_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1(v___x_2244_, v___x_2245_, v___x_2246_, v___y_2254_, v___x_2259_, v___x_2260_, v___x_2257_);
lean_dec_ref(v___y_2254_);
return v___x_2261_;
}
}
v___jp_2262_:
{
if (v___y_2264_ == 0)
{
lean_object* v___x_2266_; 
lean_dec_ref(v___y_2265_);
lean_dec_ref(v___x_2244_);
v___x_2266_ = lean_box(0);
return v___x_2266_;
}
else
{
lean_object* v___x_2267_; lean_object* v___x_2268_; uint8_t v___x_2269_; 
v___x_2267_ = lean_array_get_size(v___y_2265_);
v___x_2268_ = lean_box(0);
v___x_2269_ = lean_nat_dec_lt(v___y_2263_, v___x_2267_);
if (v___x_2269_ == 0)
{
lean_dec_ref(v___y_2265_);
lean_dec_ref(v___x_2244_);
return v___x_2268_;
}
else
{
size_t v___x_2270_; size_t v___x_2271_; lean_object* v___x_2272_; 
v___x_2270_ = ((size_t)0ULL);
v___x_2271_ = lean_usize_of_nat(v___x_2267_);
v___x_2272_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0_spec__1(v___x_2244_, v___x_2245_, v___x_2246_, v___y_2265_, v___x_2270_, v___x_2271_, v___x_2268_);
lean_dec_ref(v___y_2265_);
return v___x_2272_;
}
}
}
v___jp_2273_:
{
lean_object* v___x_2274_; 
v___x_2274_ = lean_box(0);
return v___x_2274_;
}
v___jp_2275_:
{
lean_object* v___x_2276_; 
v___x_2276_ = lean_box(0);
return v___x_2276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0___boxed(lean_object* v___x_2414_, lean_object* v___x_2415_, lean_object* v___x_2416_, lean_object* v_bctx_2417_, lean_object* v_out_2418_, lean_object* v_outputsFile_2419_, lean_object* v_a_2420_){
_start:
{
uint8_t v___x_1342__boxed_2421_; uint8_t v___x_1343__boxed_2422_; lean_object* v_res_2423_; 
v___x_1342__boxed_2421_ = lean_unbox(v___x_2415_);
v___x_1343__boxed_2422_ = lean_unbox(v___x_2416_);
v_res_2423_ = l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0(v___x_2414_, v___x_1342__boxed_2421_, v___x_1343__boxed_2422_, v_bctx_2417_, v_out_2418_, v_outputsFile_2419_);
return v_res_2423_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg(lean_object* v_cfg_2424_, lean_object* v_bctx_2425_, lean_object* v_mctx_2426_, lean_object* v_result_2427_){
_start:
{
lean_object* v___y_2430_; lean_object* v_out_2433_; uint8_t v_outLv_2434_; uint8_t v_useAnsi_2435_; lean_object* v_toMonitorResult_2436_; lean_object* v_out_2437_; lean_object* v___x_2454_; lean_object* v_outputsFile_x3f_2455_; 
v_out_2433_ = lean_ctor_get(v_mctx_2426_, 1);
lean_inc_ref_n(v_out_2433_, 2);
v_outLv_2434_ = lean_ctor_get_uint8(v_mctx_2426_, sizeof(void*)*4);
v_useAnsi_2435_ = lean_ctor_get_uint8(v_mctx_2426_, sizeof(void*)*4 + 4);
lean_dec_ref(v_mctx_2426_);
v_toMonitorResult_2436_ = lean_ctor_get(v_result_2427_, 0);
lean_inc_ref(v_toMonitorResult_2436_);
v_out_2437_ = lean_ctor_get(v_result_2427_, 1);
lean_inc_ref(v_out_2437_);
lean_dec_ref(v_result_2427_);
v___x_2454_ = l___private_Lake_Build_Run_0__Lake_reportResult(v_cfg_2424_, v_out_2433_, v_toMonitorResult_2436_);
v_outputsFile_x3f_2455_ = lean_ctor_get(v_cfg_2424_, 1);
if (lean_obj_tag(v_outputsFile_x3f_2455_) == 1)
{
lean_object* v_val_2456_; lean_object* v___x_2457_; 
v_val_2456_ = lean_ctor_get(v_outputsFile_x3f_2455_, 0);
lean_inc(v_val_2456_);
lean_inc_ref(v_out_2433_);
v___x_2457_ = l___private_Lake_Build_Run_0__Lake_BuildContext_saveOutputs___at___00__private_Lake_Build_Run_0__Lake_finalizeBuild_spec__0(v_out_2433_, v_outLv_2434_, v_useAnsi_2435_, v_bctx_2425_, v_out_2433_, v_val_2456_);
goto v___jp_2438_;
}
else
{
lean_dec_ref(v_out_2433_);
lean_dec_ref(v_bctx_2425_);
goto v___jp_2438_;
}
v___jp_2429_:
{
lean_object* v___x_2431_; lean_object* v___x_2432_; 
v___x_2431_ = lean_mk_io_user_error(v___y_2430_);
v___x_2432_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2432_, 0, v___x_2431_);
return v___x_2432_;
}
v___jp_2438_:
{
if (lean_obj_tag(v_out_2437_) == 0)
{
uint8_t v_noBuild_2439_; 
v_noBuild_2439_ = lean_ctor_get_uint8(v_cfg_2424_, sizeof(void*)*6 + 2);
lean_dec_ref(v_cfg_2424_);
if (v_noBuild_2439_ == 0)
{
lean_object* v_a_2440_; 
lean_dec_ref(v_toMonitorResult_2436_);
v_a_2440_ = lean_ctor_get(v_out_2437_, 0);
lean_inc(v_a_2440_);
lean_dec_ref_known(v_out_2437_, 1);
v___y_2430_ = v_a_2440_;
goto v___jp_2429_;
}
else
{
uint8_t v_wantsRebuild_2441_; 
v_wantsRebuild_2441_ = lean_ctor_get_uint8(v_toMonitorResult_2436_, sizeof(void*)*2);
lean_dec_ref(v_toMonitorResult_2436_);
if (v_wantsRebuild_2441_ == 0)
{
lean_object* v_a_2442_; 
v_a_2442_ = lean_ctor_get(v_out_2437_, 0);
lean_inc(v_a_2442_);
lean_dec_ref_known(v_out_2437_, 1);
v___y_2430_ = v_a_2442_;
goto v___jp_2429_;
}
else
{
uint8_t v___x_2443_; uint32_t v___x_2444_; lean_object* v___x_2445_; 
lean_dec_ref_known(v_out_2437_, 1);
v___x_2443_ = 3;
v___x_2444_ = 2000;
v___x_2445_ = lean_io_exit(v___x_2443_, v___x_2444_);
return v___x_2445_;
}
}
}
else
{
lean_object* v_a_2446_; lean_object* v___x_2448_; uint8_t v_isShared_2449_; uint8_t v_isSharedCheck_2453_; 
lean_dec_ref(v_toMonitorResult_2436_);
lean_dec_ref(v_cfg_2424_);
v_a_2446_ = lean_ctor_get(v_out_2437_, 0);
v_isSharedCheck_2453_ = !lean_is_exclusive(v_out_2437_);
if (v_isSharedCheck_2453_ == 0)
{
v___x_2448_ = v_out_2437_;
v_isShared_2449_ = v_isSharedCheck_2453_;
goto v_resetjp_2447_;
}
else
{
lean_inc(v_a_2446_);
lean_dec(v_out_2437_);
v___x_2448_ = lean_box(0);
v_isShared_2449_ = v_isSharedCheck_2453_;
goto v_resetjp_2447_;
}
v_resetjp_2447_:
{
lean_object* v___x_2451_; 
if (v_isShared_2449_ == 0)
{
lean_ctor_set_tag(v___x_2448_, 0);
v___x_2451_ = v___x_2448_;
goto v_reusejp_2450_;
}
else
{
lean_object* v_reuseFailAlloc_2452_; 
v_reuseFailAlloc_2452_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2452_, 0, v_a_2446_);
v___x_2451_ = v_reuseFailAlloc_2452_;
goto v_reusejp_2450_;
}
v_reusejp_2450_:
{
return v___x_2451_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg___boxed(lean_object* v_cfg_2458_, lean_object* v_bctx_2459_, lean_object* v_mctx_2460_, lean_object* v_result_2461_, lean_object* v_a_2462_){
_start:
{
lean_object* v_res_2463_; 
v_res_2463_ = l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg(v_cfg_2458_, v_bctx_2459_, v_mctx_2460_, v_result_2461_);
return v_res_2463_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild(lean_object* v_00_u03b1_2464_, lean_object* v_cfg_2465_, lean_object* v_bctx_2466_, lean_object* v_mctx_2467_, lean_object* v_result_2468_){
_start:
{
lean_object* v___x_2470_; 
v___x_2470_ = l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg(v_cfg_2465_, v_bctx_2466_, v_mctx_2467_, v_result_2468_);
return v___x_2470_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_finalizeBuild___boxed(lean_object* v_00_u03b1_2471_, lean_object* v_cfg_2472_, lean_object* v_bctx_2473_, lean_object* v_mctx_2474_, lean_object* v_result_2475_, lean_object* v_a_2476_){
_start:
{
lean_object* v_res_2477_; 
v_res_2477_ = l___private_Lake_Build_Run_0__Lake_finalizeBuild(v_00_u03b1_2471_, v_cfg_2472_, v_bctx_2473_, v_mctx_2474_, v_result_2475_);
return v_res_2477_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM___redArg(lean_object* v_ws_2478_, lean_object* v_build_2479_, lean_object* v_cfg_2480_, lean_object* v_caption_2481_){
_start:
{
lean_object* v___x_2483_; lean_object* v___x_2484_; lean_object* v_cancelTk_x3f_2486_; uint8_t v_failFast_2492_; 
v___x_2483_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0));
v___x_2484_ = lean_st_mk_ref(v___x_2483_);
v_failFast_2492_ = lean_ctor_get_uint8(v_cfg_2480_, sizeof(void*)*6 + 3);
if (v_failFast_2492_ == 0)
{
lean_object* v___x_2493_; 
v___x_2493_ = lean_box(0);
v_cancelTk_x3f_2486_ = v___x_2493_;
goto v___jp_2485_;
}
else
{
lean_object* v___x_2494_; lean_object* v___x_2495_; 
v___x_2494_ = l_IO_CancelToken_new();
v___x_2495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2495_, 0, v___x_2494_);
v_cancelTk_x3f_2486_ = v___x_2495_;
goto v___jp_2485_;
}
v___jp_2485_:
{
lean_object* v___x_2487_; lean_object* v___x_2488_; lean_object* v___x_2489_; lean_object* v___x_2490_; lean_object* v___x_2491_; 
lean_inc(v_cancelTk_x3f_2486_);
lean_inc(v___x_2484_);
v___x_2487_ = l___private_Lake_Build_Run_0__Lake_mkMonitorContext(v_cfg_2480_, v___x_2484_, v_cancelTk_x3f_2486_);
lean_inc_ref(v_cfg_2480_);
v___x_2488_ = l___private_Lake_Build_Run_0__Lake_mkBuildContext(v_ws_2478_, v_cfg_2480_, v___x_2484_, v_cancelTk_x3f_2486_);
v___x_2489_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(v___x_2488_, v_build_2479_, v_caption_2481_);
v___x_2490_ = l___private_Lake_Build_Run_0__Lake_monitorJob___redArg(v___x_2487_, v___x_2489_);
v___x_2491_ = l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg(v_cfg_2480_, v___x_2488_, v___x_2487_, v___x_2490_);
return v___x_2491_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM___redArg___boxed(lean_object* v_ws_2496_, lean_object* v_build_2497_, lean_object* v_cfg_2498_, lean_object* v_caption_2499_, lean_object* v_a_2500_){
_start:
{
lean_object* v_res_2501_; 
v_res_2501_ = l_Lake_Workspace_runFetchM___redArg(v_ws_2496_, v_build_2497_, v_cfg_2498_, v_caption_2499_);
return v_res_2501_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM(lean_object* v_00_u03b1_2502_, lean_object* v_ws_2503_, lean_object* v_build_2504_, lean_object* v_cfg_2505_, lean_object* v_caption_2506_){
_start:
{
lean_object* v___x_2508_; 
v___x_2508_ = l_Lake_Workspace_runFetchM___redArg(v_ws_2503_, v_build_2504_, v_cfg_2505_, v_caption_2506_);
return v___x_2508_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runFetchM___boxed(lean_object* v_00_u03b1_2509_, lean_object* v_ws_2510_, lean_object* v_build_2511_, lean_object* v_cfg_2512_, lean_object* v_caption_2513_, lean_object* v_a_2514_){
_start:
{
lean_object* v_res_2515_; 
v_res_2515_ = l_Lake_Workspace_runFetchM(v_00_u03b1_2509_, v_ws_2510_, v_build_2511_, v_cfg_2512_, v_caption_2513_);
return v_res_2515_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg(lean_object* v_mctx_2519_, lean_object* v_job_2520_){
_start:
{
lean_object* v___x_2522_; lean_object* v_out_2523_; 
v___x_2522_ = l___private_Lake_Build_Run_0__Lake_monitorJob___redArg(v_mctx_2519_, v_job_2520_);
v_out_2523_ = lean_ctor_get(v___x_2522_, 1);
lean_inc_ref(v_out_2523_);
if (lean_obj_tag(v_out_2523_) == 0)
{
lean_object* v_toMonitorResult_2524_; lean_object* v___x_2526_; uint8_t v_isShared_2527_; uint8_t v_isSharedCheck_2539_; 
v_toMonitorResult_2524_ = lean_ctor_get(v___x_2522_, 0);
v_isSharedCheck_2539_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2539_ == 0)
{
lean_object* v_unused_2540_; 
v_unused_2540_ = lean_ctor_get(v___x_2522_, 1);
lean_dec(v_unused_2540_);
v___x_2526_ = v___x_2522_;
v_isShared_2527_ = v_isSharedCheck_2539_;
goto v_resetjp_2525_;
}
else
{
lean_inc(v_toMonitorResult_2524_);
lean_dec(v___x_2522_);
v___x_2526_ = lean_box(0);
v_isShared_2527_ = v_isSharedCheck_2539_;
goto v_resetjp_2525_;
}
v_resetjp_2525_:
{
lean_object* v_a_2528_; lean_object* v___x_2530_; uint8_t v_isShared_2531_; uint8_t v_isSharedCheck_2538_; 
v_a_2528_ = lean_ctor_get(v_out_2523_, 0);
v_isSharedCheck_2538_ = !lean_is_exclusive(v_out_2523_);
if (v_isSharedCheck_2538_ == 0)
{
v___x_2530_ = v_out_2523_;
v_isShared_2531_ = v_isSharedCheck_2538_;
goto v_resetjp_2529_;
}
else
{
lean_inc(v_a_2528_);
lean_dec(v_out_2523_);
v___x_2530_ = lean_box(0);
v_isShared_2531_ = v_isSharedCheck_2538_;
goto v_resetjp_2529_;
}
v_resetjp_2529_:
{
lean_object* v___x_2533_; 
if (v_isShared_2531_ == 0)
{
v___x_2533_ = v___x_2530_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v_a_2528_);
v___x_2533_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
lean_object* v___x_2535_; 
if (v_isShared_2527_ == 0)
{
lean_ctor_set(v___x_2526_, 1, v___x_2533_);
v___x_2535_ = v___x_2526_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v_toMonitorResult_2524_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2533_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
return v___x_2535_;
}
}
}
}
}
else
{
lean_object* v_a_2541_; lean_object* v___x_2543_; uint8_t v_isShared_2544_; uint8_t v_isSharedCheck_2564_; 
v_a_2541_ = lean_ctor_get(v_out_2523_, 0);
v_isSharedCheck_2564_ = !lean_is_exclusive(v_out_2523_);
if (v_isSharedCheck_2564_ == 0)
{
v___x_2543_ = v_out_2523_;
v_isShared_2544_ = v_isSharedCheck_2564_;
goto v_resetjp_2542_;
}
else
{
lean_inc(v_a_2541_);
lean_dec(v_out_2523_);
v___x_2543_ = lean_box(0);
v_isShared_2544_ = v_isSharedCheck_2564_;
goto v_resetjp_2542_;
}
v_resetjp_2542_:
{
lean_object* v_toMonitorResult_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2562_; 
v_toMonitorResult_2545_ = lean_ctor_get(v___x_2522_, 0);
v_isSharedCheck_2562_ = !lean_is_exclusive(v___x_2522_);
if (v_isSharedCheck_2562_ == 0)
{
lean_object* v_unused_2563_; 
v_unused_2563_ = lean_ctor_get(v___x_2522_, 1);
lean_dec(v_unused_2563_);
v___x_2547_ = v___x_2522_;
v_isShared_2548_ = v_isSharedCheck_2562_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_toMonitorResult_2545_);
lean_dec(v___x_2522_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2562_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v_task_2549_; lean_object* v___x_2550_; 
v_task_2549_ = lean_ctor_get(v_a_2541_, 0);
lean_inc_ref(v_task_2549_);
lean_dec(v_a_2541_);
v___x_2550_ = lean_io_wait(v_task_2549_);
if (lean_obj_tag(v___x_2550_) == 0)
{
lean_object* v_a_2551_; lean_object* v___x_2553_; 
v_a_2551_ = lean_ctor_get(v___x_2550_, 0);
lean_inc(v_a_2551_);
lean_dec_ref_known(v___x_2550_, 2);
if (v_isShared_2544_ == 0)
{
lean_ctor_set(v___x_2543_, 0, v_a_2551_);
v___x_2553_ = v___x_2543_;
goto v_reusejp_2552_;
}
else
{
lean_object* v_reuseFailAlloc_2557_; 
v_reuseFailAlloc_2557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2557_, 0, v_a_2551_);
v___x_2553_ = v_reuseFailAlloc_2557_;
goto v_reusejp_2552_;
}
v_reusejp_2552_:
{
lean_object* v___x_2555_; 
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 1, v___x_2553_);
v___x_2555_ = v___x_2547_;
goto v_reusejp_2554_;
}
else
{
lean_object* v_reuseFailAlloc_2556_; 
v_reuseFailAlloc_2556_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2556_, 0, v_toMonitorResult_2545_);
lean_ctor_set(v_reuseFailAlloc_2556_, 1, v___x_2553_);
v___x_2555_ = v_reuseFailAlloc_2556_;
goto v_reusejp_2554_;
}
v_reusejp_2554_:
{
return v___x_2555_;
}
}
}
else
{
lean_object* v___x_2558_; lean_object* v___x_2560_; 
lean_dec_ref_known(v___x_2550_, 2);
lean_del_object(v___x_2543_);
v___x_2558_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___closed__1));
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 1, v___x_2558_);
v___x_2560_ = v___x_2547_;
goto v_reusejp_2559_;
}
else
{
lean_object* v_reuseFailAlloc_2561_; 
v_reuseFailAlloc_2561_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2561_, 0, v_toMonitorResult_2545_);
lean_ctor_set(v_reuseFailAlloc_2561_, 1, v___x_2558_);
v___x_2560_ = v_reuseFailAlloc_2561_;
goto v_reusejp_2559_;
}
v_reusejp_2559_:
{
return v___x_2560_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg___boxed(lean_object* v_mctx_2565_, lean_object* v_job_2566_, lean_object* v_a_2567_){
_start:
{
lean_object* v_res_2568_; 
v_res_2568_ = l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg(v_mctx_2565_, v_job_2566_);
lean_dec_ref(v_mctx_2565_);
return v_res_2568_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild(lean_object* v_00_u03b1_2569_, lean_object* v_mctx_2570_, lean_object* v_job_2571_){
_start:
{
lean_object* v___x_2573_; 
v___x_2573_ = l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg(v_mctx_2570_, v_job_2571_);
return v___x_2573_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Run_0__Lake_monitorBuild___boxed(lean_object* v_00_u03b1_2574_, lean_object* v_mctx_2575_, lean_object* v_job_2576_, lean_object* v_a_2577_){
_start:
{
lean_object* v_res_2578_; 
v_res_2578_ = l___private_Lake_Build_Run_0__Lake_monitorBuild(v_00_u03b1_2574_, v_mctx_2575_, v_job_2576_);
lean_dec_ref(v_mctx_2575_);
return v_res_2578_;
}
}
static lean_object* _init_l_Lake_Workspace_checkNoBuild___redArg___closed__1(void){
_start:
{
lean_object* v___x_2584_; lean_object* v___x_2585_; lean_object* v___x_2586_; lean_object* v___x_2587_; uint8_t v___x_2588_; uint8_t v___x_2589_; uint8_t v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; 
v___x_2584_ = l_Lake_defaultMaxRevs;
v___x_2585_ = lean_box(1);
v___x_2586_ = lean_unsigned_to_nat(0u);
v___x_2587_ = lean_box(0);
v___x_2588_ = 1;
v___x_2589_ = 1;
v___x_2590_ = 0;
v___x_2591_ = ((lean_object*)(l_Lake_Workspace_checkNoBuild___redArg___closed__0));
v___x_2592_ = lean_alloc_ctor(0, 6, 6);
lean_ctor_set(v___x_2592_, 0, v___x_2591_);
lean_ctor_set(v___x_2592_, 1, v___x_2587_);
lean_ctor_set(v___x_2592_, 2, v___x_2586_);
lean_ctor_set(v___x_2592_, 3, v___x_2585_);
lean_ctor_set(v___x_2592_, 4, v___x_2587_);
lean_ctor_set(v___x_2592_, 5, v___x_2584_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*6, v___x_2590_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*6 + 1, v___x_2589_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*6 + 2, v___x_2589_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*6 + 3, v___x_2590_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*6 + 4, v___x_2588_);
lean_ctor_set_uint8(v___x_2592_, sizeof(void*)*6 + 5, v___x_2590_);
return v___x_2592_;
}
}
LEAN_EXPORT uint8_t l_Lake_Workspace_checkNoBuild___redArg(lean_object* v_ws_2594_, lean_object* v_build_2595_){
_start:
{
lean_object* v___x_2597_; lean_object* v___x_2598_; uint8_t v___x_2599_; uint8_t v___x_2600_; lean_object* v___x_2601_; lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; lean_object* v_out_2608_; 
v___x_2597_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0));
v___x_2598_ = lean_st_mk_ref(v___x_2597_);
v___x_2599_ = 0;
v___x_2600_ = 1;
v___x_2601_ = lean_box(0);
v___x_2602_ = lean_obj_once(&l_Lake_Workspace_checkNoBuild___redArg___closed__1, &l_Lake_Workspace_checkNoBuild___redArg___closed__1_once, _init_l_Lake_Workspace_checkNoBuild___redArg___closed__1);
lean_inc(v___x_2598_);
v___x_2603_ = l___private_Lake_Build_Run_0__Lake_mkMonitorContext(v___x_2602_, v___x_2598_, v___x_2601_);
v___x_2604_ = l___private_Lake_Build_Run_0__Lake_mkBuildContext(v_ws_2594_, v___x_2602_, v___x_2598_, v___x_2601_);
v___x_2605_ = ((lean_object*)(l_Lake_Workspace_checkNoBuild___redArg___closed__2));
v___x_2606_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(v___x_2604_, v_build_2595_, v___x_2605_);
lean_dec_ref(v___x_2604_);
v___x_2607_ = l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg(v___x_2603_, v___x_2606_);
lean_dec_ref(v___x_2603_);
v_out_2608_ = lean_ctor_get(v___x_2607_, 1);
lean_inc_ref(v_out_2608_);
lean_dec_ref(v___x_2607_);
if (lean_obj_tag(v_out_2608_) == 0)
{
lean_dec_ref_known(v_out_2608_, 1);
return v___x_2599_;
}
else
{
lean_dec_ref_known(v_out_2608_, 1);
return v___x_2600_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_checkNoBuild___redArg___boxed(lean_object* v_ws_2609_, lean_object* v_build_2610_, lean_object* v_a_2611_){
_start:
{
uint8_t v_res_2612_; lean_object* v_r_2613_; 
v_res_2612_ = l_Lake_Workspace_checkNoBuild___redArg(v_ws_2609_, v_build_2610_);
v_r_2613_ = lean_box(v_res_2612_);
return v_r_2613_;
}
}
LEAN_EXPORT uint8_t l_Lake_Workspace_checkNoBuild(lean_object* v_00_u03b1_2614_, lean_object* v_ws_2615_, lean_object* v_build_2616_){
_start:
{
uint8_t v___x_2618_; 
v___x_2618_ = l_Lake_Workspace_checkNoBuild___redArg(v_ws_2615_, v_build_2616_);
return v___x_2618_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_checkNoBuild___boxed(lean_object* v_00_u03b1_2619_, lean_object* v_ws_2620_, lean_object* v_build_2621_, lean_object* v_a_2622_){
_start:
{
uint8_t v_res_2623_; lean_object* v_r_2624_; 
v_res_2623_ = l_Lake_Workspace_checkNoBuild(v_00_u03b1_2619_, v_ws_2620_, v_build_2621_);
v_r_2624_ = lean_box(v_res_2623_);
return v_r_2624_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild___redArg(lean_object* v_ws_2625_, lean_object* v_build_2626_, lean_object* v_cfg_2627_){
_start:
{
lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v_cancelTk_x3f_2632_; uint8_t v_failFast_2639_; 
v___x_2629_ = ((lean_object*)(l___private_Lake_Build_Run_0__Lake_Monitor_drainQueue___closed__0));
v___x_2630_ = lean_st_mk_ref(v___x_2629_);
v_failFast_2639_ = lean_ctor_get_uint8(v_cfg_2627_, sizeof(void*)*6 + 3);
if (v_failFast_2639_ == 0)
{
lean_object* v___x_2640_; 
v___x_2640_ = lean_box(0);
v_cancelTk_x3f_2632_ = v___x_2640_;
goto v___jp_2631_;
}
else
{
lean_object* v___x_2641_; lean_object* v___x_2642_; 
v___x_2641_ = l_IO_CancelToken_new();
v___x_2642_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2642_, 0, v___x_2641_);
v_cancelTk_x3f_2632_ = v___x_2642_;
goto v___jp_2631_;
}
v___jp_2631_:
{
lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; lean_object* v___x_2636_; lean_object* v___x_2637_; lean_object* v___x_2638_; 
lean_inc(v_cancelTk_x3f_2632_);
lean_inc(v___x_2630_);
v___x_2633_ = l___private_Lake_Build_Run_0__Lake_mkMonitorContext(v_cfg_2627_, v___x_2630_, v_cancelTk_x3f_2632_);
lean_inc_ref(v_cfg_2627_);
v___x_2634_ = l___private_Lake_Build_Run_0__Lake_mkBuildContext(v_ws_2625_, v_cfg_2627_, v___x_2630_, v_cancelTk_x3f_2632_);
v___x_2635_ = ((lean_object*)(l_Lake_Workspace_checkNoBuild___redArg___closed__2));
v___x_2636_ = l___private_Lake_Build_Run_0__Lake_Workspace_startBuild___redArg(v___x_2634_, v_build_2626_, v___x_2635_);
v___x_2637_ = l___private_Lake_Build_Run_0__Lake_monitorBuild___redArg(v___x_2633_, v___x_2636_);
v___x_2638_ = l___private_Lake_Build_Run_0__Lake_finalizeBuild___redArg(v_cfg_2627_, v___x_2634_, v___x_2633_, v___x_2637_);
return v___x_2638_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild___redArg___boxed(lean_object* v_ws_2643_, lean_object* v_build_2644_, lean_object* v_cfg_2645_, lean_object* v_a_2646_){
_start:
{
lean_object* v_res_2647_; 
v_res_2647_ = l_Lake_Workspace_runBuild___redArg(v_ws_2643_, v_build_2644_, v_cfg_2645_);
return v_res_2647_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild(lean_object* v_00_u03b1_2648_, lean_object* v_ws_2649_, lean_object* v_build_2650_, lean_object* v_cfg_2651_){
_start:
{
lean_object* v___x_2653_; 
v___x_2653_ = l_Lake_Workspace_runBuild___redArg(v_ws_2649_, v_build_2650_, v_cfg_2651_);
return v___x_2653_;
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_runBuild___boxed(lean_object* v_00_u03b1_2654_, lean_object* v_ws_2655_, lean_object* v_build_2656_, lean_object* v_cfg_2657_, lean_object* v_a_2658_){
_start:
{
lean_object* v_res_2659_; 
v_res_2659_ = l_Lake_Workspace_runBuild(v_00_u03b1_2654_, v_ws_2655_, v_build_2656_, v_cfg_2657_);
return v_res_2659_;
}
}
LEAN_EXPORT lean_object* l_Lake_runBuild___redArg(lean_object* v_build_2660_, lean_object* v_cfg_2661_, lean_object* v_a_2662_){
_start:
{
lean_object* v___x_2664_; 
lean_inc(v_a_2662_);
v___x_2664_ = l_Lake_Workspace_runBuild___redArg(v_a_2662_, v_build_2660_, v_cfg_2661_);
return v___x_2664_;
}
}
LEAN_EXPORT lean_object* l_Lake_runBuild___redArg___boxed(lean_object* v_build_2665_, lean_object* v_cfg_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_){
_start:
{
lean_object* v_res_2669_; 
v_res_2669_ = l_Lake_runBuild___redArg(v_build_2665_, v_cfg_2666_, v_a_2667_);
lean_dec(v_a_2667_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l_Lake_runBuild(lean_object* v_00_u03b1_2670_, lean_object* v_build_2671_, lean_object* v_cfg_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v___x_2675_; 
lean_inc(v_a_2673_);
v___x_2675_ = l_Lake_Workspace_runBuild___redArg(v_a_2673_, v_build_2671_, v_cfg_2672_);
return v___x_2675_;
}
}
LEAN_EXPORT lean_object* l_Lake_runBuild___boxed(lean_object* v_00_u03b1_2676_, lean_object* v_build_2677_, lean_object* v_cfg_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_){
_start:
{
lean_object* v_res_2681_; 
v_res_2681_ = l_Lake_runBuild(v_00_u03b1_2676_, v_build_2677_, v_cfg_2678_, v_a_2679_);
lean_dec(v_a_2679_);
return v_res_2681_;
}
}
lean_object* runtime_initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Index(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Run(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Index(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8 = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8);
l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames = _init_l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames();
lean_mark_persistent(l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames);
l_Lake_noBuildCode = _init_l_Lake_noBuildCode();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Run(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Config_Monad(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* initialize_Lake_Build_Index(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Run(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Config_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Index(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Run(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Run(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Run(builtin);
}
#ifdef __cplusplus
}
#endif
