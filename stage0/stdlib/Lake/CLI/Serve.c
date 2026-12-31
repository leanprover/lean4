// Lean compiler output
// Module: Lake.CLI.Serve
// Imports: public import Lake.Load.Config public import Lake.Build.Context public import Lake.Util.Exit import Lake.Build.Run import Lake.Build.Module import Lake.Load.Package import Lake.Load.Lean.Elab import Lake.Load.Workspace import Lake.Util.IO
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
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_get_stdout();
lean_object* lean_get_stderr();
lean_object* l_Lake_logToStream(lean_object*, lean_object*, uint8_t, uint8_t);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* l_instInhabitedOfMonad___redArg(lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lake_OutStream_logEntry(lean_object*, lean_object*, uint8_t, uint8_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lake_resolvePath(lean_object*);
lean_object* l_Lake_realConfigFile(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_io_getenv(lean_object*);
lean_object* l_Lake_OutStream_get(lean_object*);
uint8_t l_Lake_AnsiMode_isEnabled(lean_object*, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_loadWorkspace(lean_object*, lean_object*);
lean_object* l_Lake_setupServerModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lake_Workspace_runBuild___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_instToJsonModuleSetup_toJson(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
extern lean_object* l_Lake_configModuleName;
lean_object* l_Lean_Plugin_ofFilePath(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
lean_object* l_Lake_loadWorkspace___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_LoggerIO_captureLog___redArg(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* l_Lake_Workspace_augmentedEnvVars(lean_object*);
lean_object* l_Lake_Env_baseVars(lean_object*);
lean_object* l_Lake_Log_toString(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
LEAN_EXPORT uint32_t l_Lake_noConfigFileCode;
static const lean_string_object l_Lake_invalidConfigEnvVar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "LAKE_INVALID_CONFIG"};
static const lean_object* l_Lake_invalidConfigEnvVar___closed__0 = (const lean_object*)&l_Lake_invalidConfigEnvVar___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_invalidConfigEnvVar = (const lean_object*)&l_Lake_invalidConfigEnvVar___closed__0_value;
static lean_once_cell_t l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lake.CLI.Serve"};
static const lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__0 = (const lean_object*)&l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lake.CLI.Serve.0.Lake.setupFile.print!"};
static const lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__1 = (const lean_object*)&l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Failed to print `setup-file` result: "};
static const lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__2 = (const lean_object*)&l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__2_value;
LEAN_EXPORT uint32_t l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 49, .m_capacity = 49, .m_length = 48, .m_data = "_private.Lake.CLI.Serve.0.Lake.setupFile.eprint!"};
static const lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__0 = (const lean_object*)&l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__0_value;
static const lean_string_object l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Failed to print `setup-file` error: "};
static const lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__1 = (const lean_object*)&l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__1_value;
static const lean_string_object l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "\nOriginal error:\n"};
static const lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__2 = (const lean_object*)&l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_setupFile___lam__0(lean_object*, uint8_t, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_setupFile___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_setupFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 97, .m_capacity = 97, .m_length = 96, .m_data = "Failed to configure the Lake workspace. Please restart the server after fixing the error above.\n"};
static const lean_object* l_Lake_setupFile___closed__0 = (const lean_object*)&l_Lake_setupFile___closed__0_value;
static const lean_string_object l_Lake_setupFile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "Failed to build module dependencies.\n"};
static const lean_object* l_Lake_setupFile___closed__1 = (const lean_object*)&l_Lake_setupFile___closed__1_value;
static const lean_string_object l_Lake_setupFile___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "Failed to load the Lake workspace.\n"};
static const lean_object* l_Lake_setupFile___closed__2 = (const lean_object*)&l_Lake_setupFile___closed__2_value;
static const lean_array_object l_Lake_setupFile___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_setupFile___closed__3 = (const lean_object*)&l_Lake_setupFile___closed__3_value;
LEAN_EXPORT uint32_t l_Lake_setupFile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_setupFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_serve_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_serve_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00Lake_serve_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_IO_eprintln___at___00Lake_serve_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lake_serve___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_serve___closed__0 = (const lean_object*)&l_Lake_serve___closed__0_value;
static const lean_string_object l_Lake_serve___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "--server"};
static const lean_object* l_Lake_serve___closed__1 = (const lean_object*)&l_Lake_serve___closed__1_value;
static const lean_array_object l_Lake_serve___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lake_serve___closed__1_value)}};
static const lean_object* l_Lake_serve___closed__2 = (const lean_object*)&l_Lake_serve___closed__2_value;
static const lean_string_object l_Lake_serve___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 81, .m_capacity = 81, .m_length = 80, .m_data = "warning: package configuration has errors, falling back to plain `lean --server`"};
static const lean_object* l_Lake_serve___closed__3 = (const lean_object*)&l_Lake_serve___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lake_serve(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_serve___boxed(lean_object*, lean_object*, lean_object*);
static uint32_t _init_l_Lake_noConfigFileCode(void){
_start:
{
uint32_t v___x_1_; 
v___x_1_ = 2;
return v___x_1_;
}
}
static lean_object* _init_l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___closed__0(void){
_start:
{
lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_4_ = lean_box(0);
v___x_5_ = l_instMonadBaseIO;
v___x_6_ = l_instInhabitedOfMonad___redArg(v___x_5_, v___x_4_);
return v___x_6_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1(lean_object* v_msg_7_){
_start:
{
lean_object* v___x_9_; lean_object* v___x_252__overap_10_; lean_object* v___x_11_; 
v___x_9_ = lean_obj_once(&l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___closed__0, &l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___closed__0_once, _init_l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___closed__0);
v___x_252__overap_10_ = lean_panic_fn_borrowed(v___x_9_, v_msg_7_);
v___x_11_ = lean_apply_1(v___x_252__overap_10_, lean_box(0));
return v___x_11_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1___boxed(lean_object* v_msg_12_, lean_object* v___y_13_){
_start:
{
lean_object* v_res_14_; 
v_res_14_ = l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1(v_msg_12_);
return v_res_14_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_print___at___00IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0_spec__0(lean_object* v_s_15_){
_start:
{
lean_object* v___x_17_; lean_object* v_putStr_18_; lean_object* v___x_19_; 
v___x_17_ = lean_get_stdout();
v_putStr_18_ = lean_ctor_get(v___x_17_, 4);
lean_inc_ref(v_putStr_18_);
lean_dec_ref(v___x_17_);
v___x_19_ = lean_apply_2(v_putStr_18_, v_s_15_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_19_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_19_);
lean_dec_ref(v___x_19_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_print___at___00IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0_spec__0___boxed(lean_object* v_s_20_, lean_object* v_a_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l_IO_print___at___00IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0_spec__0(v_s_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
return v_res_22_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0(lean_object* v_s_23_){
_start:
{
uint32_t v___x_25_; lean_object* v___x_26_; 
v___x_25_ = 10;
v___x_26_ = lean_string_push(v_s_23_, v___x_25_);
return l_IO_print___at___00IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0_spec__0(v___x_26_);
}
}
LEAN_EXPORT lean_object* l_IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0___boxed(lean_object* v_s_29_, lean_object* v_a_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0(v_s_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
return v_res_31_;
}
}
LEAN_EXPORT uint32_t l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21(lean_object* v_msg_35_){
_start:
{
lean_object* v___y_37_; uint8_t v___y_38_; 
{
struct lean_results_1 _res = l_IO_println___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__0(v_msg_35_);
v___y_37_ = _res.v0;
v___y_38_ = _res.v1;
}
if (v___y_38_ == 0)
{
uint32_t v___x_39_; 
lean_dec(v___y_37_);
v___x_39_ = 0;
return v___x_39_;
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; uint32_t v___x_49_; 
v___x_40_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__0));
v___x_41_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__1));
v___x_42_ = lean_unsigned_to_nat(80u);
v___x_43_ = lean_unsigned_to_nat(6u);
v___x_44_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__2));
v___x_45_ = lean_io_error_to_string(v___y_37_);
v___x_46_ = lean_string_append(v___x_44_, v___x_45_);
lean_dec_ref(v___x_45_);
v___x_47_ = l_mkPanicMessageWithDecl(v___x_40_, v___x_41_, v___x_42_, v___x_43_, v___x_46_);
lean_dec_ref(v___x_46_);
v___x_48_ = l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1(v___x_47_);
v___x_49_ = 1;
return v___x_49_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___boxed(lean_object* v_msg_50_, lean_object* v_a_51_){
_start:
{
uint32_t v_res_52_; lean_object* v_r_53_; 
v_res_52_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21(v_msg_50_);
v_r_53_ = lean_box_uint32(v_res_52_);
return v_r_53_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0(lean_object* v_s_54_){
_start:
{
lean_object* v___x_56_; lean_object* v_putStr_57_; lean_object* v___x_58_; 
v___x_56_ = lean_get_stderr();
v_putStr_57_ = lean_ctor_get(v___x_56_, 4);
lean_inc_ref(v_putStr_57_);
lean_dec_ref(v___x_56_);
v___x_58_ = lean_apply_2(v_putStr_57_, v_s_54_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_58_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_58_);
lean_dec_ref(v___x_58_);
return _res;
}
}
LEAN_EXPORT lean_object* l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0___boxed(lean_object* v_s_59_, lean_object* v_a_60_){
_start:
{
lean_object* v_res_61_; 
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0(v_s_59_);
v_res_61_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_61_, 0, _res.v0);
}
return v_res_61_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(lean_object* v_msg_65_){
_start:
{
lean_object* v___y_67_; uint8_t v___y_68_; 
lean_inc_ref(v_msg_65_);
{
struct lean_results_1 _res = l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0(v_msg_65_);
v___y_67_ = _res.v0;
v___y_68_ = _res.v1;
}
if (v___y_68_ == 0)
{
lean_dec_ref(v_msg_65_);
return v___y_67_;
}
else
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_69_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21___closed__0));
v___x_70_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__0));
v___x_71_ = lean_unsigned_to_nat(84u);
v___x_72_ = lean_unsigned_to_nat(6u);
v___x_73_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__1));
v___x_74_ = lean_io_error_to_string(v___y_67_);
v___x_75_ = lean_string_append(v___x_73_, v___x_74_);
lean_dec_ref(v___x_74_);
v___x_76_ = ((lean_object*)(l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___closed__2));
v___x_77_ = lean_string_append(v___x_75_, v___x_76_);
v___x_78_ = lean_string_append(v___x_77_, v_msg_65_);
lean_dec_ref(v_msg_65_);
v___x_79_ = l_mkPanicMessageWithDecl(v___x_69_, v___x_70_, v___x_71_, v___x_72_, v___x_78_);
lean_dec_ref(v___x_78_);
v___x_80_ = l_panic___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_print_x21_spec__1(v___x_79_);
return v___x_80_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21___boxed(lean_object* v_msg_81_, lean_object* v_a_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(v_msg_81_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_Lake_setupFile___lam__0(lean_object* v_val_84_, uint8_t v_outLv_85_, uint8_t v_val_86_, lean_object* v_e_87_){
_start:
{
lean_object* v___x_89_; 
v___x_89_ = l_Lake_logToStream(v_e_87_, v_val_84_, v_outLv_85_, v_val_86_);
return v___x_89_;
}
}
LEAN_EXPORT lean_object* l_Lake_setupFile___lam__0___boxed(lean_object* v_val_90_, lean_object* v_outLv_91_, lean_object* v_val_92_, lean_object* v_e_93_, lean_object* v___y_94_){
_start:
{
uint8_t v_outLv_boxed_95_; uint8_t v_val_978__boxed_96_; lean_object* v_res_97_; 
v_outLv_boxed_95_ = lean_unbox(v_outLv_91_);
v_val_978__boxed_96_ = lean_unbox(v_val_92_);
v_res_97_ = l_Lake_setupFile___lam__0(v_val_90_, v_outLv_boxed_95_, v_val_978__boxed_96_, v_e_93_);
lean_dec_ref(v_e_93_);
return v_res_97_;
}
}
LEAN_EXPORT uint32_t l_Lake_setupFile(lean_object* v_loadConfig_103_, lean_object* v_leanFile_104_, lean_object* v_header_x3f_105_, lean_object* v_buildConfig_106_){
_start:
{
lean_object* v___x_108_; lean_object* v_lakeEnv_109_; lean_object* v_configFile_110_; lean_object* v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; uint8_t v___x_114_; 
lean_inc_ref(v_leanFile_104_);
v___x_108_ = l_Lake_resolvePath(v_leanFile_104_);
v_lakeEnv_109_ = lean_ctor_get(v_loadConfig_103_, 0);
v_configFile_110_ = lean_ctor_get(v_loadConfig_103_, 8);
lean_inc_ref(v_configFile_110_);
v___x_111_ = l_Lake_realConfigFile(v_configFile_110_);
v___x_112_ = lean_string_utf8_byte_size(v___x_111_);
v___x_113_ = lean_unsigned_to_nat(0u);
v___x_114_ = lean_nat_dec_eq(v___x_112_, v___x_113_);
if (v___x_114_ == 0)
{
uint8_t v___x_115_; 
v___x_115_ = lean_string_dec_eq(v___x_111_, v___x_108_);
lean_dec_ref(v___x_111_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_116_ = ((lean_object*)(l_Lake_invalidConfigEnvVar___closed__0));
v___x_117_ = lean_io_getenv(v___x_116_);
if (lean_obj_tag(v___x_117_) == 1)
{
lean_object* v_val_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; uint32_t v___x_122_; 
lean_dec_ref(v___x_108_);
lean_dec_ref(v_buildConfig_106_);
lean_dec(v_header_x3f_105_);
lean_dec_ref(v_leanFile_104_);
lean_dec_ref(v_loadConfig_103_);
v_val_118_ = lean_ctor_get(v___x_117_, 0);
lean_inc(v_val_118_);
lean_dec_ref_known(v___x_117_, 1);
v___x_119_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(v_val_118_);
v___x_120_ = ((lean_object*)(l_Lake_setupFile___closed__0));
v___x_121_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(v___x_120_);
v___x_122_ = 1;
return v___x_122_;
}
else
{
lean_object* v_toLogConfig_123_; uint8_t v_outLv_124_; uint8_t v_ansiMode_125_; lean_object* v_out_126_; lean_object* v___x_127_; uint8_t v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___f_131_; lean_object* v___y_132_; uint8_t v___y_133_; 
lean_dec(v___x_117_);
v_toLogConfig_123_ = lean_ctor_get(v_buildConfig_106_, 0);
v_outLv_124_ = lean_ctor_get_uint8(v_toLogConfig_123_, sizeof(void*)*1 + 1);
v_ansiMode_125_ = lean_ctor_get_uint8(v_toLogConfig_123_, sizeof(void*)*1 + 2);
v_out_126_ = lean_ctor_get(v_toLogConfig_123_, 0);
v___x_127_ = l_Lake_OutStream_get(v_out_126_);
lean_inc_ref(v___x_127_);
v___x_128_ = l_Lake_AnsiMode_isEnabled(v___x_127_, v_ansiMode_125_);
v___x_129_ = lean_box(v_outLv_124_);
v___x_130_ = lean_box(v___x_128_);
v___f_131_ = lean_alloc_closure((void*)(l_Lake_setupFile___lam__0___boxed), 5, 3);
lean_closure_set(v___f_131_, 0, v___x_127_);
lean_closure_set(v___f_131_, 1, v___x_129_);
lean_closure_set(v___f_131_, 2, v___x_130_);
{
struct lean_results_1 _res = l_Lake_loadWorkspace(v_loadConfig_103_, v___f_131_);
v___y_132_ = _res.v0;
v___y_133_ = _res.v1;
}
lean_dec_ref(v___f_131_);
if (v___y_133_ == 0)
{
lean_object* v___x_134_; lean_object* v___y_135_; uint8_t v___y_136_; 
v___x_134_ = lean_alloc_closure((void*)(l_Lake_setupServerModule___boxed), 10, 3);
lean_closure_set(v___x_134_, 0, v_leanFile_104_);
lean_closure_set(v___x_134_, 1, v___x_108_);
lean_closure_set(v___x_134_, 2, v_header_x3f_105_);
{
struct lean_results_1 _res = l_Lake_Workspace_runBuild___redArg(v___y_132_, v___x_134_, v_buildConfig_106_);
v___y_135_ = _res.v0;
v___y_136_ = _res.v1;
}
if (v___y_136_ == 0)
{
lean_object* v___x_137_; lean_object* v___x_138_; uint32_t v___x_139_; 
v___x_137_ = l_Lean_instToJsonModuleSetup_toJson(v___y_135_);
v___x_138_ = l_Lean_Json_compress(v___x_137_);
v___x_139_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21(v___x_138_);
return v___x_139_;
}
else
{
lean_object* v___x_140_; lean_object* v___x_141_; uint32_t v___x_142_; 
lean_dec(v___y_135_);
v___x_140_ = ((lean_object*)(l_Lake_setupFile___closed__1));
v___x_141_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(v___x_140_);
v___x_142_ = 1;
return v___x_142_;
}
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; uint32_t v___x_145_; 
lean_dec(v___y_132_);
lean_dec_ref(v___x_108_);
lean_dec_ref(v_buildConfig_106_);
lean_dec(v_header_x3f_105_);
lean_dec_ref(v_leanFile_104_);
v___x_143_ = ((lean_object*)(l_Lake_setupFile___closed__2));
v___x_144_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21(v___x_143_);
v___x_145_ = 1;
return v___x_145_;
}
}
}
else
{
lean_object* v_lake_146_; lean_object* v_sharedDynlib_147_; lean_object* v_path_148_; lean_object* v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; uint32_t v___x_160_; 
lean_inc_ref(v_lakeEnv_109_);
lean_dec_ref(v___x_108_);
lean_dec_ref(v_buildConfig_106_);
lean_dec(v_header_x3f_105_);
lean_dec_ref(v_leanFile_104_);
lean_dec_ref(v_loadConfig_103_);
v_lake_146_ = lean_ctor_get(v_lakeEnv_109_, 0);
lean_inc_ref(v_lake_146_);
lean_dec_ref(v_lakeEnv_109_);
v_sharedDynlib_147_ = lean_ctor_get(v_lake_146_, 4);
lean_inc_ref(v_sharedDynlib_147_);
lean_dec_ref(v_lake_146_);
v_path_148_ = lean_ctor_get(v_sharedDynlib_147_, 0);
lean_inc_ref(v_path_148_);
lean_dec_ref(v_sharedDynlib_147_);
v___x_149_ = l_Lake_configModuleName;
v___x_150_ = lean_box(0);
v___x_151_ = lean_box(1);
v___x_152_ = ((lean_object*)(l_Lake_setupFile___closed__3));
v___x_153_ = l_Lean_Plugin_ofFilePath(v_path_148_);
v___x_154_ = lean_unsigned_to_nat(1u);
v___x_155_ = lean_mk_empty_array_with_capacity(v___x_154_);
v___x_156_ = lean_array_push(v___x_155_, v___x_153_);
v___x_157_ = lean_alloc_ctor(0, 7, 1);
lean_ctor_set(v___x_157_, 0, v___x_149_);
lean_ctor_set(v___x_157_, 1, v___x_150_);
lean_ctor_set(v___x_157_, 2, v___x_150_);
lean_ctor_set(v___x_157_, 3, v___x_151_);
lean_ctor_set(v___x_157_, 4, v___x_152_);
lean_ctor_set(v___x_157_, 5, v___x_156_);
lean_ctor_set(v___x_157_, 6, v___x_151_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*7, v___x_114_);
v___x_158_ = l_Lean_instToJsonModuleSetup_toJson(v___x_157_);
v___x_159_ = l_Lean_Json_compress(v___x_158_);
v___x_160_ = l___private_Lake_CLI_Serve_0__Lake_setupFile_print_x21(v___x_159_);
return v___x_160_;
}
}
else
{
uint32_t v___x_161_; 
lean_dec_ref(v___x_111_);
lean_dec_ref(v___x_108_);
lean_dec_ref(v_buildConfig_106_);
lean_dec(v_header_x3f_105_);
lean_dec_ref(v_leanFile_104_);
lean_dec_ref(v_loadConfig_103_);
v___x_161_ = 2;
return v___x_161_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_setupFile___boxed(lean_object* v_loadConfig_162_, lean_object* v_leanFile_163_, lean_object* v_header_x3f_164_, lean_object* v_buildConfig_165_, lean_object* v_a_166_){
_start:
{
uint32_t v_res_167_; lean_object* v_r_168_; 
v_res_167_ = l_Lake_setupFile(v_loadConfig_162_, v_leanFile_163_, v_header_x3f_164_, v_buildConfig_165_);
v_r_168_ = lean_box_uint32(v_res_167_);
return v_r_168_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_serve_spec__1(lean_object* v_as_169_, size_t v_i_170_, size_t v_stop_171_, lean_object* v_b_172_){
_start:
{
uint8_t v___x_174_; 
v___x_174_ = lean_usize_dec_eq(v_i_170_, v_stop_171_);
if (v___x_174_ == 0)
{
lean_object* v___x_175_; uint8_t v___x_176_; uint8_t v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; size_t v___x_180_; size_t v___x_181_; 
v___x_175_ = lean_box(1);
v___x_176_ = 1;
v___x_177_ = 0;
v___x_178_ = lean_array_uget_borrowed(v_as_169_, v_i_170_);
v___x_179_ = l_Lake_OutStream_logEntry(v___x_175_, v___x_178_, v___x_176_, v___x_177_);
v___x_180_ = ((size_t)1ULL);
v___x_181_ = lean_usize_add(v_i_170_, v___x_180_);
v_i_170_ = v___x_181_;
v_b_172_ = v___x_179_;
goto _start;
}
else
{
uint8_t v_tag_184_; 
v_tag_184_ = 0;
struct lean_results_1 _res = {v_b_172_, v_tag_184_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_serve_spec__1___boxed(lean_object* v_as_185_, lean_object* v_i_186_, lean_object* v_stop_187_, lean_object* v_b_188_, lean_object* v___y_189_){
_start:
{
size_t v_i_boxed_190_; size_t v_stop_boxed_191_; lean_object* v_res_192_; 
v_i_boxed_190_ = lean_unbox_usize(v_i_186_);
lean_dec(v_i_186_);
v_stop_boxed_191_ = lean_unbox_usize(v_stop_187_);
lean_dec(v_stop_187_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_serve_spec__1(v_as_185_, v_i_boxed_190_, v_stop_boxed_191_, v_b_188_);
v_res_192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_192_, 0, _res.v0);
}
lean_dec_ref(v_as_185_);
return v_res_192_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_eprintln___at___00Lake_serve_spec__0(lean_object* v_s_193_){
_start:
{
uint32_t v___x_195_; lean_object* v___x_196_; 
v___x_195_ = 10;
v___x_196_ = lean_string_push(v_s_193_, v___x_195_);
return l_IO_eprint___at___00__private_Lake_CLI_Serve_0__Lake_setupFile_eprint_x21_spec__0(v___x_196_);
}
}
LEAN_EXPORT lean_object* l_IO_eprintln___at___00Lake_serve_spec__0___boxed(lean_object* v_s_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_serve_spec__0(v_s_199_);
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
return v_res_201_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_serve(lean_object* v_config_210_, lean_object* v_args_211_){
_start:
{
lean_object* v_fst_214_; lean_object* v_snd_215_; lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v_fst_235_; lean_object* v_snd_236_; lean_object* v___x_238_; uint8_t v_isShared_239_; uint8_t v_isSharedCheck_271_; 
lean_inc_ref(v_config_210_);
v___x_233_ = lean_alloc_closure((void*)(l_Lake_loadWorkspace___boxed), 3, 1);
lean_closure_set(v___x_233_, 0, v_config_210_);
v___x_234_ = l_Lake_LoggerIO_captureLog___redArg(v___x_233_);
v_fst_235_ = lean_ctor_get(v___x_234_, 0);
v_snd_236_ = lean_ctor_get(v___x_234_, 1);
v_isSharedCheck_271_ = !lean_is_exclusive(v___x_234_);
if (v_isSharedCheck_271_ == 0)
{
v___x_238_ = v___x_234_;
v_isShared_239_ = v_isSharedCheck_271_;
goto v_resetjp_237_;
}
else
{
lean_inc(v_snd_236_);
lean_inc(v_fst_235_);
lean_dec(v___x_234_);
v___x_238_ = lean_box(0);
v_isShared_239_ = v_isSharedCheck_271_;
goto v_resetjp_237_;
}
v___jp_213_:
{
lean_object* v___x_216_; lean_object* v_lakeEnv_217_; lean_object* v_lean_218_; lean_object* v_lean_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; uint8_t v___x_224_; uint8_t v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; 
v___x_216_ = ((lean_object*)(l_Lake_serve___closed__0));
v_lakeEnv_217_ = lean_ctor_get(v_config_210_, 0);
lean_inc_ref(v_lakeEnv_217_);
lean_dec_ref(v_config_210_);
v_lean_218_ = lean_ctor_get(v_lakeEnv_217_, 1);
lean_inc_ref(v_lean_218_);
lean_dec_ref(v_lakeEnv_217_);
v_lean_219_ = lean_ctor_get(v_lean_218_, 7);
lean_inc_ref(v_lean_219_);
lean_dec_ref(v_lean_218_);
v___x_220_ = ((lean_object*)(l_Lake_serve___closed__2));
v___x_221_ = l_Array_append___redArg(v___x_220_, v_snd_215_);
lean_dec_ref(v_snd_215_);
v___x_222_ = l_Array_append___redArg(v___x_221_, v_args_211_);
v___x_223_ = lean_box(0);
v___x_224_ = 1;
v___x_225_ = 0;
v___x_226_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_226_, 0, v___x_216_);
lean_ctor_set(v___x_226_, 1, v_lean_219_);
lean_ctor_set(v___x_226_, 2, v___x_222_);
lean_ctor_set(v___x_226_, 3, v___x_223_);
lean_ctor_set(v___x_226_, 4, v_fst_214_);
lean_ctor_set_uint8(v___x_226_, sizeof(void*)*5, v___x_224_);
lean_ctor_set_uint8(v___x_226_, sizeof(void*)*5 + 1, v___x_225_);
v___x_227_ = lean_io_process_spawn(v___x_226_);
if (lean_ptr_tag(v___x_227_) == 0)
{
lean_object* v_a_228_; lean_object* v___y_229_; uint8_t v___y_230_; 
v_a_228_ = lean_ctor_get(v___x_227_, 0);
lean_inc(v_a_228_);
lean_dec_ref_known(v___x_227_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_216_, v_a_228_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
lean_dec(v_a_228_);
struct lean_results_1 _res = {v___y_229_, v___y_230_};
return _res;
}
else
{
lean_object* v_a_231_; uint8_t v_tag_232_; 
v_a_231_ = lean_ctor_get(v___x_227_, 0);
lean_inc(v_a_231_);
lean_dec_ref_known(v___x_227_, 1);
v_tag_232_ = 1;
struct lean_results_1 _res = {v_a_231_, v_tag_232_};
return _res;
}
}
v_resetjp_237_:
{
lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_262_ = lean_unsigned_to_nat(0u);
v___x_263_ = lean_array_get_size(v_snd_236_);
v___x_264_ = lean_nat_dec_lt(v___x_262_, v___x_263_);
if (v___x_264_ == 0)
{
goto v___jp_240_;
}
else
{
lean_object* v___x_265_; size_t v___x_266_; size_t v___x_267_; lean_object* v___y_268_; uint8_t v___y_269_; 
v___x_265_ = lean_box(0);
v___x_266_ = ((size_t)0ULL);
v___x_267_ = lean_usize_of_nat(v___x_263_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_serve_spec__1(v_snd_236_, v___x_266_, v___x_267_, v___x_265_);
v___y_268_ = _res.v0;
v___y_269_ = _res.v1;
}
if (v___y_269_ == 0)
{
lean_dec(v___y_268_);
goto v___jp_240_;
}
else
{
uint8_t v_tag_270_; 
lean_del_object(v___x_238_);
lean_dec(v_snd_236_);
lean_dec(v_fst_235_);
lean_dec_ref(v_config_210_);
v_tag_270_ = 1;
struct lean_results_1 _res = {v___y_268_, v_tag_270_};
return _res;
}
}
v___jp_240_:
{
if (lean_obj_tag(v_fst_235_) == 1)
{
lean_object* v_val_241_; lean_object* v_packages_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v_config_245_; lean_object* v_moreGlobalServerArgs_246_; lean_object* v___x_247_; 
lean_del_object(v___x_238_);
lean_dec(v_snd_236_);
v_val_241_ = lean_ctor_get(v_fst_235_, 0);
lean_inc(v_val_241_);
lean_dec_ref_known(v_fst_235_, 1);
v_packages_242_ = lean_ctor_get(v_val_241_, 4);
v___x_243_ = lean_unsigned_to_nat(0u);
v___x_244_ = lean_array_fget_borrowed(v_packages_242_, v___x_243_);
v_config_245_ = lean_ctor_get(v___x_244_, 6);
v_moreGlobalServerArgs_246_ = lean_ctor_get(v_config_245_, 3);
lean_inc_ref(v_moreGlobalServerArgs_246_);
v___x_247_ = l_Lake_Workspace_augmentedEnvVars(v_val_241_);
v_fst_214_ = v___x_247_;
v_snd_215_ = v_moreGlobalServerArgs_246_;
goto v___jp_213_;
}
else
{
lean_object* v___x_248_; lean_object* v___y_249_; uint8_t v___y_250_; 
lean_dec(v_fst_235_);
v___x_248_ = ((lean_object*)(l_Lake_serve___closed__3));
{
struct lean_results_1 _res = l_IO_eprintln___at___00Lake_serve_spec__0(v___x_248_);
v___y_249_ = _res.v0;
v___y_250_ = _res.v1;
}
if (v___y_250_ == 0)
{
lean_object* v_lakeEnv_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_257_; 
lean_dec(v___y_249_);
v_lakeEnv_251_ = lean_ctor_get(v_config_210_, 0);
lean_inc_ref(v_lakeEnv_251_);
v___x_252_ = l_Lake_Env_baseVars(v_lakeEnv_251_);
v___x_253_ = ((lean_object*)(l_Lake_invalidConfigEnvVar___closed__0));
v___x_254_ = l_Lake_Log_toString(v_snd_236_);
lean_dec(v_snd_236_);
v___x_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_255_, 0, v___x_254_);
if (v_isShared_239_ == 0)
{
lean_ctor_set(v___x_238_, 1, v___x_255_);
lean_ctor_set(v___x_238_, 0, v___x_253_);
v___x_257_ = v___x_238_;
goto v_reusejp_256_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v___x_253_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v___x_255_);
v___x_257_ = v_reuseFailAlloc_260_;
goto v_reusejp_256_;
}
v_reusejp_256_:
{
lean_object* v___x_258_; lean_object* v___x_259_; 
v___x_258_ = lean_array_push(v___x_252_, v___x_257_);
v___x_259_ = ((lean_object*)(l_Lake_setupFile___closed__3));
v_fst_214_ = v___x_258_;
v_snd_215_ = v___x_259_;
goto v___jp_213_;
}
}
else
{
uint8_t v_tag_261_; 
lean_del_object(v___x_238_);
lean_dec(v_snd_236_);
lean_dec_ref(v_config_210_);
v_tag_261_ = 1;
struct lean_results_1 _res = {v___y_249_, v_tag_261_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_serve___boxed(lean_object* v_config_272_, lean_object* v_args_273_, lean_object* v_a_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l_Lake_serve(v_config_272_, v_args_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec_ref(v_args_273_);
return v_res_275_;
}
}
lean_object* runtime_initialize_Lake_Load_Config(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Context(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Exit(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Run(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Module(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Package(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Lean_Elab(uint8_t builtin);
lean_object* runtime_initialize_Lake_Load_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Serve(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Load_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Exit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Run(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Lean_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Load_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_noConfigFileCode = _init_l_Lake_noConfigFileCode();
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Serve(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Load_Config(uint8_t builtin);
lean_object* initialize_Lake_Build_Context(uint8_t builtin);
lean_object* initialize_Lake_Util_Exit(uint8_t builtin);
lean_object* initialize_Lake_Build_Run(uint8_t builtin);
lean_object* initialize_Lake_Build_Module(uint8_t builtin);
lean_object* initialize_Lake_Load_Package(uint8_t builtin);
lean_object* initialize_Lake_Load_Lean_Elab(uint8_t builtin);
lean_object* initialize_Lake_Load_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Serve(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Load_Config(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Context(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Exit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Run(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Lean_Elab(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Load_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Serve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Serve(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Serve(builtin);
}
#ifdef __cplusplus
}
#endif
