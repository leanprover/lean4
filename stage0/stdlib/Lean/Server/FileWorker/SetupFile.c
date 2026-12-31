// Lean compiler output
// Module: Lean.Server.FileWorker.SetupFile
// Imports: public import Lean.Server.Utils public import Lean.Util.LakePath public import Lean.Server.ServerTask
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
lean_object* lean_io_prim_handle_get_line(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_System_Uri_fileUriToPath_x3f(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_determineLakePath();
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
lean_object* lean_io_process_child_take_stdin(lean_object*, lean_object*);
lean_object* l_Lean_instToJsonModuleHeader_toJson(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
struct lean_results_1 l_IO_FS_Handle_putStrLn(lean_object*, lean_object*);
lean_object* l_Lean_Server_ServerTask_IO_asTask___redArg(lean_object*);
struct lean_results_1 l_IO_FS_Handle_readToEnd(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_task_get_own(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_instFromJsonModuleSetup_fromJson(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_load_dynlib(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_obj_tag_nat(lean_object*);
static const lean_string_object l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___closed__0 = (const lean_object*)&l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(0, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__0_value;
static const lean_array_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__1 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__1_value;
static const lean_ctor_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(2, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__2 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__2_value;
static const lean_string_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "setup-file"};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__3 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__3_value;
static const lean_string_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "-"};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__4 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__4_value;
static lean_once_cell_t l_Lean_Server_FileWorker_runLakeSetupFile___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__5;
static const lean_string_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "--no-build"};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__6 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__6_value;
static const lean_string_object l_Lean_Server_FileWorker_runLakeSetupFile___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "--no-cache"};
static const lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___closed__7 = (const lean_object*)&l_Lean_Server_FileWorker_runLakeSetupFile___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_runLakeSetupFile(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_success_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_success_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_noLakefile_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_noLakefile_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_importsOutOfDate_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_importsOutOfDate_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_error_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_error_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_setupFile_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_setupFile_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Server_FileWorker_setupFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_Lean_Server_FileWorker_setupFile___closed__0 = (const lean_object*)&l_Lean_Server_FileWorker_setupFile___closed__0_value;
static const lean_string_object l_Lean_Server_FileWorker_setupFile___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "Invalid output from `"};
static const lean_object* l_Lean_Server_FileWorker_setupFile___closed__1 = (const lean_object*)&l_Lean_Server_FileWorker_setupFile___closed__1_value;
static const lean_string_object l_Lean_Server_FileWorker_setupFile___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "`:\n"};
static const lean_object* l_Lean_Server_FileWorker_setupFile___closed__2 = (const lean_object*)&l_Lean_Server_FileWorker_setupFile___closed__2_value;
static const lean_string_object l_Lean_Server_FileWorker_setupFile___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "\nstderr:\n"};
static const lean_object* l_Lean_Server_FileWorker_setupFile___closed__3 = (const lean_object*)&l_Lean_Server_FileWorker_setupFile___closed__3_value;
static const lean_string_object l_Lean_Server_FileWorker_setupFile___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_Server_FileWorker_setupFile___closed__4 = (const lean_object*)&l_Lean_Server_FileWorker_setupFile___closed__4_value;
static const lean_string_object l_Lean_Server_FileWorker_setupFile___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "` failed:\n"};
static const lean_object* l_Lean_Server_FileWorker_setupFile___closed__5 = (const lean_object*)&l_Lean_Server_FileWorker_setupFile___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_setupFile(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_setupFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg(lean_object* v_handleStderr_2_, lean_object* v_lakeProc_3_, lean_object* v_acc_4_){
_start:
{
lean_object* v_stderr_6_; lean_object* v___x_7_; 
v_stderr_6_ = lean_ctor_get(v_lakeProc_3_, 2);
v___x_7_ = lean_io_prim_handle_get_line(v_stderr_6_);
if (lean_ptr_tag(v___x_7_) == 0)
{
lean_object* v_a_8_; lean_object* v___x_9_; uint8_t v___x_10_; 
v_a_8_ = lean_ctor_get(v___x_7_, 0);
lean_inc(v_a_8_);
lean_dec_ref_known(v___x_7_, 1);
v___x_9_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___closed__0));
v___x_10_ = lean_string_dec_eq(v_a_8_, v___x_9_);
if (v___x_10_ == 0)
{
lean_object* v___x_11_; 
lean_inc_ref(v_handleStderr_2_);
lean_inc(v_a_8_);
v___x_11_ = lean_apply_2(v_handleStderr_2_, v_a_8_, lean_box(0));
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; 
lean_dec_ref_known(v___x_11_, 1);
v___x_12_ = lean_string_append(v_acc_4_, v_a_8_);
lean_dec(v_a_8_);
v_acc_4_ = v___x_12_;
goto _start;
}
else
{
lean_object* v_a_15_; uint8_t v_tag_16_; 
lean_dec(v_a_8_);
lean_dec_ref(v_acc_4_);
lean_dec_ref(v_handleStderr_2_);
v_a_15_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_15_);
lean_dec_ref_known(v___x_11_, 1);
v_tag_16_ = 1;
struct lean_results_1 _res = {v_a_15_, v_tag_16_};
return _res;
}
}
else
{
uint8_t v_tag_17_; 
lean_dec(v_a_8_);
lean_dec_ref(v_handleStderr_2_);
v_tag_17_ = 0;
struct lean_results_1 _res = {v_acc_4_, v_tag_17_};
return _res;
}
}
else
{
lean_dec_ref(v_acc_4_);
lean_dec_ref(v_handleStderr_2_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_7_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_7_);
lean_dec_ref(v___x_7_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___boxed(lean_object* v_handleStderr_18_, lean_object* v_lakeProc_19_, lean_object* v_acc_20_, lean_object* v_a_21_){
_start:
{
lean_object* v_res_22_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg(v_handleStderr_18_, v_lakeProc_19_, v_acc_20_);
v_res_22_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_22_, 0, _res.v0);
}
lean_dec_ref(v_lakeProc_19_);
return v_res_22_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr(lean_object* v_lakePath_23_, lean_object* v_handleStderr_24_, lean_object* v_args_25_, lean_object* v_lakeProc_26_, lean_object* v_acc_27_){
_start:
{
return l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg(v_handleStderr_24_, v_lakeProc_26_, v_acc_27_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___boxed(lean_object* v_lakePath_31_, lean_object* v_handleStderr_32_, lean_object* v_args_33_, lean_object* v_lakeProc_34_, lean_object* v_acc_35_, lean_object* v_a_36_){
_start:
{
lean_object* v_res_37_; 
{
struct lean_results_1 _res = l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr(v_lakePath_31_, v_handleStderr_32_, v_args_33_, v_lakeProc_34_, v_acc_35_);
v_res_37_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_37_, 0, _res.v0);
}
lean_dec_ref(v_lakeProc_34_);
lean_dec_ref(v_args_33_);
lean_dec_ref(v_lakePath_31_);
return v_res_37_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg(lean_object* v_e_38_){
_start:
{
if (lean_ptr_tag(v_e_38_) == 0)
{
lean_object* v_a_40_; lean_object* v___x_41_; lean_object* v___x_42_; uint8_t v_tag_43_; 
v_a_40_ = lean_ctor_get(v_e_38_, 0);
lean_inc(v_a_40_);
lean_dec_ref_known(v_e_38_, 1);
v___x_41_ = lean_io_error_to_string(v_a_40_);
v___x_42_ = lean_mk_io_user_error(v___x_41_);
v_tag_43_ = 1;
struct lean_results_1 _res = {v___x_42_, v_tag_43_};
return _res;
}
else
{
lean_object* v_a_44_; uint8_t v_tag_45_; 
v_a_44_ = lean_ctor_get(v_e_38_, 0);
lean_inc(v_a_44_);
lean_dec_ref_known(v_e_38_, 1);
v_tag_45_ = 0;
struct lean_results_1 _res = {v_a_44_, v_tag_45_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg___boxed(lean_object* v_e_46_, lean_object* v_a_47_){
_start:
{
lean_object* v_res_48_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg(v_e_46_);
v_res_48_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_48_, 0, _res.v0);
}
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0(lean_object* v_00_u03b1_49_, lean_object* v_e_50_){
_start:
{
return l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg(v_e_50_);
}
}
LEAN_EXPORT lean_object* l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___boxed(lean_object* v_00_u03b1_54_, lean_object* v_e_55_, lean_object* v_a_56_){
_start:
{
lean_object* v_res_57_; 
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0(v_00_u03b1_54_, v_e_55_);
v_res_57_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_57_, 0, _res.v0);
}
return v_res_57_;
}
}
static lean_object* _init_l_Lean_Server_FileWorker_runLakeSetupFile___closed__5(void){
_start:
{
lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_67_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__3));
v___x_68_ = lean_unsigned_to_nat(3u);
v___x_69_ = lean_mk_empty_array_with_capacity(v___x_68_);
v___x_70_ = lean_array_push(v___x_69_, v___x_67_);
return v___x_70_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_runLakeSetupFile(lean_object* v_m_73_, lean_object* v_lakePath_74_, lean_object* v_filePath_75_, lean_object* v_header_76_, lean_object* v_handleStderr_77_){
_start:
{
lean_object* v_args_80_; uint8_t v_dependencyBuildMode_128_; lean_object* v___x_129_; lean_object* v___x_130_; lean_object* v___x_131_; lean_object* v_args_132_; 
v_dependencyBuildMode_128_ = lean_ctor_get_uint8(v_m_73_, sizeof(void*)*4);
v___x_129_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__4));
v___x_130_ = lean_obj_once(&l_Lean_Server_FileWorker_runLakeSetupFile___closed__5, &l_Lean_Server_FileWorker_runLakeSetupFile___closed__5_once, _init_l_Lean_Server_FileWorker_runLakeSetupFile___closed__5);
v___x_131_ = lean_array_push(v___x_130_, v_filePath_75_);
v_args_132_ = lean_array_push(v___x_131_, v___x_129_);
if (v_dependencyBuildMode_128_ == 2)
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v_args_136_; 
v___x_133_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__6));
v___x_134_ = lean_array_push(v_args_132_, v___x_133_);
v___x_135_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__7));
v_args_136_ = lean_array_push(v___x_134_, v___x_135_);
v_args_80_ = v_args_136_;
goto v___jp_79_;
}
else
{
v_args_80_ = v_args_132_;
goto v___jp_79_;
}
v___jp_79_:
{
lean_object* v___x_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; uint8_t v___x_85_; uint8_t v___x_86_; lean_object* v_spawnArgs_87_; lean_object* v___x_88_; 
v___x_81_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__0));
v___x_82_ = lean_box(0);
v___x_83_ = lean_unsigned_to_nat(0u);
v___x_84_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__1));
v___x_85_ = 1;
v___x_86_ = 0;
lean_inc_ref(v_args_80_);
lean_inc_ref(v_lakePath_74_);
v_spawnArgs_87_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v_spawnArgs_87_, 0, v___x_81_);
lean_ctor_set(v_spawnArgs_87_, 1, v_lakePath_74_);
lean_ctor_set(v_spawnArgs_87_, 2, v_args_80_);
lean_ctor_set(v_spawnArgs_87_, 3, v___x_82_);
lean_ctor_set(v_spawnArgs_87_, 4, v___x_84_);
lean_ctor_set_uint8(v_spawnArgs_87_, sizeof(void*)*5, v___x_85_);
lean_ctor_set_uint8(v_spawnArgs_87_, sizeof(void*)*5 + 1, v___x_86_);
lean_inc_ref(v_spawnArgs_87_);
v___x_88_ = lean_io_process_spawn(v_spawnArgs_87_);
if (lean_ptr_tag(v___x_88_) == 0)
{
lean_object* v_a_89_; lean_object* v___x_90_; 
v_a_89_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_89_);
lean_dec_ref_known(v___x_88_, 1);
v___x_90_ = lean_io_process_child_take_stdin(v___x_81_, v_a_89_);
if (lean_ptr_tag(v___x_90_) == 0)
{
lean_object* v_a_91_; lean_object* v_fst_92_; lean_object* v_snd_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___y_96_; uint8_t v___y_97_; 
v_a_91_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_91_);
lean_dec_ref_known(v___x_90_, 1);
v_fst_92_ = lean_ctor_get(v_a_91_, 0);
lean_inc(v_fst_92_);
v_snd_93_ = lean_ctor_get(v_a_91_, 1);
lean_inc(v_snd_93_);
lean_dec(v_a_91_);
v___x_94_ = l_Lean_instToJsonModuleHeader_toJson(v_header_76_);
v___x_95_ = l_Lean_Json_compress(v___x_94_);
{
struct lean_results_1 _res = l_IO_FS_Handle_putStrLn(v_fst_92_, v___x_95_);
v___y_96_ = _res.v0;
v___y_97_ = _res.v1;
}
lean_dec(v_fst_92_);
if (v___y_97_ == 0)
{
lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v_stdout_101_; lean_object* v___y_102_; uint8_t v___y_103_; 
lean_dec(v___y_96_);
v___x_98_ = ((lean_object*)(l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___redArg___closed__0));
lean_inc(v_snd_93_);
v___x_99_ = lean_alloc_closure((void*)(l___private_Lean_Server_FileWorker_SetupFile_0__Lean_Server_FileWorker_runLakeSetupFile_processStderr___boxed), 6, 5);
lean_closure_set(v___x_99_, 0, v_lakePath_74_);
lean_closure_set(v___x_99_, 1, v_handleStderr_77_);
lean_closure_set(v___x_99_, 2, v_args_80_);
lean_closure_set(v___x_99_, 3, v_snd_93_);
lean_closure_set(v___x_99_, 4, v___x_98_);
v___x_100_ = l_Lean_Server_ServerTask_IO_asTask___redArg(v___x_99_);
v_stdout_101_ = lean_ctor_get(v_snd_93_, 1);
{
struct lean_results_1 _res = l_IO_FS_Handle_readToEnd(v_stdout_101_);
v___y_102_ = _res.v0;
v___y_103_ = _res.v1;
}
if (v___y_103_ == 0)
{
lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v___x_106_; lean_object* v_str_107_; lean_object* v_startInclusive_108_; lean_object* v_endExclusive_109_; lean_object* v___x_110_; lean_object* v___x_111_; lean_object* v___y_112_; uint8_t v___y_113_; 
v___x_104_ = lean_string_utf8_byte_size(v___y_102_);
v___x_105_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_105_, 0, v___y_102_);
lean_ctor_set(v___x_105_, 1, v___x_83_);
lean_ctor_set(v___x_105_, 2, v___x_104_);
v___x_106_ = l_String_Slice_trimAscii(v___x_105_);
v_str_107_ = lean_ctor_get(v___x_106_, 0);
lean_inc_ref(v_str_107_);
v_startInclusive_108_ = lean_ctor_get(v___x_106_, 1);
lean_inc(v_startInclusive_108_);
v_endExclusive_109_ = lean_ctor_get(v___x_106_, 2);
lean_inc(v_endExclusive_109_);
lean_dec_ref(v___x_106_);
v___x_110_ = lean_string_utf8_extract_fast(v_str_107_, v_startInclusive_108_, v_endExclusive_109_);
lean_dec(v_endExclusive_109_);
lean_dec(v_startInclusive_108_);
lean_dec_ref(v_str_107_);
v___x_111_ = lean_task_get_own(v___x_100_);
{
struct lean_results_1 _res = l_IO_ofExcept___at___00Lean_Server_FileWorker_runLakeSetupFile_spec__0___redArg(v___x_111_);
v___y_112_ = _res.v0;
v___y_113_ = _res.v1;
}
if (v___y_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___y_115_; uint8_t v___y_116_; 
v___x_114_ = ((lean_object*)(l_Lean_Server_FileWorker_runLakeSetupFile___closed__2));
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_114_, v_snd_93_);
v___y_115_ = _res.v0;
v___y_116_ = _res.v1;
}
lean_dec(v_snd_93_);
if (v___y_116_ == 0)
{
lean_object* v___x_117_; uint32_t v___x_118_; uint8_t v_tag_119_; 
v___x_117_ = lean_alloc_ctor(0, 3, 4);
lean_ctor_set(v___x_117_, 0, v_spawnArgs_87_);
lean_ctor_set(v___x_117_, 1, v___x_110_);
lean_ctor_set(v___x_117_, 2, v___y_112_);
v___x_118_ = lean_unbox_uint32(v___y_115_);
lean_dec(v___y_115_);
lean_ctor_set_uint32(v___x_117_, sizeof(void*)*3, v___x_118_);
v_tag_119_ = 0;
struct lean_results_1 _res = {v___x_117_, v_tag_119_};
return _res;
}
else
{
uint8_t v_tag_120_; 
lean_dec(v___y_112_);
lean_dec_ref(v___x_110_);
lean_dec_ref_known(v_spawnArgs_87_, 5);
v_tag_120_ = 1;
struct lean_results_1 _res = {v___y_115_, v_tag_120_};
return _res;
}
}
else
{
uint8_t v_tag_121_; 
lean_dec_ref(v___x_110_);
lean_dec(v_snd_93_);
lean_dec_ref_known(v_spawnArgs_87_, 5);
v_tag_121_ = 1;
struct lean_results_1 _res = {v___y_112_, v_tag_121_};
return _res;
}
}
else
{
uint8_t v_tag_122_; 
lean_dec_ref(v___x_100_);
lean_dec(v_snd_93_);
lean_dec_ref_known(v_spawnArgs_87_, 5);
v_tag_122_ = 1;
struct lean_results_1 _res = {v___y_102_, v_tag_122_};
return _res;
}
}
else
{
uint8_t v_tag_123_; 
lean_dec(v_snd_93_);
lean_dec_ref_known(v_spawnArgs_87_, 5);
lean_dec_ref(v_args_80_);
lean_dec_ref(v_handleStderr_77_);
lean_dec_ref(v_lakePath_74_);
v_tag_123_ = 1;
struct lean_results_1 _res = {v___y_96_, v_tag_123_};
return _res;
}
}
else
{
lean_object* v_a_124_; uint8_t v_tag_125_; 
lean_dec_ref_known(v_spawnArgs_87_, 5);
lean_dec_ref(v_args_80_);
lean_dec_ref(v_handleStderr_77_);
lean_dec_ref(v_header_76_);
lean_dec_ref(v_lakePath_74_);
v_a_124_ = lean_ctor_get(v___x_90_, 0);
lean_inc(v_a_124_);
lean_dec_ref_known(v___x_90_, 1);
v_tag_125_ = 1;
struct lean_results_1 _res = {v_a_124_, v_tag_125_};
return _res;
}
}
else
{
lean_object* v_a_126_; uint8_t v_tag_127_; 
lean_dec_ref_known(v_spawnArgs_87_, 5);
lean_dec_ref(v_args_80_);
lean_dec_ref(v_handleStderr_77_);
lean_dec_ref(v_header_76_);
lean_dec_ref(v_lakePath_74_);
v_a_126_ = lean_ctor_get(v___x_88_, 0);
lean_inc(v_a_126_);
lean_dec_ref_known(v___x_88_, 1);
v_tag_127_ = 1;
struct lean_results_1 _res = {v_a_126_, v_tag_127_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_runLakeSetupFile___boxed(lean_object* v_m_137_, lean_object* v_lakePath_138_, lean_object* v_filePath_139_, lean_object* v_header_140_, lean_object* v_handleStderr_141_, lean_object* v_a_142_){
_start:
{
lean_object* v_res_143_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_runLakeSetupFile(v_m_137_, v_lakePath_138_, v_filePath_139_, v_header_140_, v_handleStderr_141_);
v_res_143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_143_, 0, _res.v0);
}
lean_dec_ref(v_m_137_);
return v_res_143_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorIdx___impl(lean_object* v_x_144_){
_start:
{
lean_object* v___x_145_; 
v___x_145_ = lean_obj_tag_nat(v_x_144_);
return v___x_145_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorIdx___impl___boxed(lean_object* v_x_146_){
_start:
{
lean_object* v_res_147_; 
v_res_147_ = l_Lean_Server_FileWorker_FileSetupResult_ctorIdx___impl(v_x_146_);
lean_dec(v_x_146_);
return v_res_147_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(lean_object* v_t_148_, lean_object* v_k_149_){
_start:
{
switch(lean_obj_tag(v_t_148_))
{
case 0:
{
lean_object* v_setup_150_; lean_object* v___x_151_; 
v_setup_150_ = lean_ctor_get(v_t_148_, 0);
lean_inc_ref(v_setup_150_);
lean_dec_ref_known(v_t_148_, 1);
v___x_151_ = lean_apply_1(v_k_149_, v_setup_150_);
return v___x_151_;
}
case 3:
{
lean_object* v_msg_152_; lean_object* v___x_153_; 
v_msg_152_ = lean_ctor_get(v_t_148_, 0);
lean_inc_ref(v_msg_152_);
lean_dec_ref_known(v_t_148_, 1);
v___x_153_ = lean_apply_1(v_k_149_, v_msg_152_);
return v___x_153_;
}
default: 
{
lean_dec(v_t_148_);
return v_k_149_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorElim(lean_object* v_motive_154_, lean_object* v_ctorIdx_155_, lean_object* v_t_156_, lean_object* v_h_157_, lean_object* v_k_158_){
_start:
{
lean_object* v___x_159_; 
v___x_159_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_156_, v_k_158_);
return v___x_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_ctorElim___boxed(lean_object* v_motive_160_, lean_object* v_ctorIdx_161_, lean_object* v_t_162_, lean_object* v_h_163_, lean_object* v_k_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim(v_motive_160_, v_ctorIdx_161_, v_t_162_, v_h_163_, v_k_164_);
lean_dec(v_ctorIdx_161_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_success_elim___redArg(lean_object* v_t_166_, lean_object* v_success_167_){
_start:
{
lean_object* v___x_168_; 
v___x_168_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_166_, v_success_167_);
return v___x_168_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_success_elim(lean_object* v_motive_169_, lean_object* v_t_170_, lean_object* v_h_171_, lean_object* v_success_172_){
_start:
{
lean_object* v___x_173_; 
v___x_173_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_170_, v_success_172_);
return v___x_173_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_noLakefile_elim___redArg(lean_object* v_t_174_, lean_object* v_noLakefile_175_){
_start:
{
lean_object* v___x_176_; 
v___x_176_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_174_, v_noLakefile_175_);
return v___x_176_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_noLakefile_elim(lean_object* v_motive_177_, lean_object* v_t_178_, lean_object* v_h_179_, lean_object* v_noLakefile_180_){
_start:
{
lean_object* v___x_181_; 
v___x_181_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_178_, v_noLakefile_180_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_importsOutOfDate_elim___redArg(lean_object* v_t_182_, lean_object* v_importsOutOfDate_183_){
_start:
{
lean_object* v___x_184_; 
v___x_184_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_182_, v_importsOutOfDate_183_);
return v___x_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_importsOutOfDate_elim(lean_object* v_motive_185_, lean_object* v_t_186_, lean_object* v_h_187_, lean_object* v_importsOutOfDate_188_){
_start:
{
lean_object* v___x_189_; 
v___x_189_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_186_, v_importsOutOfDate_188_);
return v___x_189_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_error_elim___redArg(lean_object* v_t_190_, lean_object* v_error_191_){
_start:
{
lean_object* v___x_192_; 
v___x_192_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_190_, v_error_191_);
return v___x_192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_FileSetupResult_error_elim(lean_object* v_motive_193_, lean_object* v_t_194_, lean_object* v_h_195_, lean_object* v_error_196_){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_Lean_Server_FileWorker_FileSetupResult_ctorElim___redArg(v_t_194_, v_error_196_);
return v___x_197_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_setupFile_spec__0(lean_object* v_as_198_, size_t v_i_199_, size_t v_stop_200_, lean_object* v_b_201_){
_start:
{
uint8_t v___x_203_; 
v___x_203_ = lean_usize_dec_eq(v_i_199_, v_stop_200_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; lean_object* v___x_205_; 
v___x_204_ = lean_array_uget_borrowed(v_as_198_, v_i_199_);
lean_inc(v___x_204_);
v___x_205_ = lean_load_dynlib(v___x_204_);
if (lean_ptr_tag(v___x_205_) == 0)
{
lean_object* v_a_206_; size_t v___x_207_; size_t v___x_208_; 
v_a_206_ = lean_ctor_get(v___x_205_, 0);
lean_inc(v_a_206_);
lean_dec_ref_known(v___x_205_, 1);
v___x_207_ = ((size_t)1ULL);
v___x_208_ = lean_usize_add(v_i_199_, v___x_207_);
v_i_199_ = v___x_208_;
v_b_201_ = v_a_206_;
goto _start;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_205_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_205_);
lean_dec_ref(v___x_205_);
return _res;
}
}
else
{
uint8_t v_tag_211_; 
v_tag_211_ = 0;
struct lean_results_1 _res = {v_b_201_, v_tag_211_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_setupFile_spec__0___boxed(lean_object* v_as_212_, lean_object* v_i_213_, lean_object* v_stop_214_, lean_object* v_b_215_, lean_object* v___y_216_){
_start:
{
size_t v_i_boxed_217_; size_t v_stop_boxed_218_; lean_object* v_res_219_; 
v_i_boxed_217_ = lean_unbox_usize(v_i_213_);
lean_dec(v_i_213_);
v_stop_boxed_218_ = lean_unbox_usize(v_stop_214_);
lean_dec(v_stop_214_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_setupFile_spec__0(v_as_212_, v_i_boxed_217_, v_stop_boxed_218_, v_b_215_);
v_res_219_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_219_, 0, _res.v0);
}
lean_dec_ref(v_as_212_);
return v_res_219_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Server_FileWorker_setupFile(lean_object* v_m_226_, lean_object* v_header_227_, lean_object* v_handleStderr_228_){
_start:
{
lean_object* v_uri_230_; lean_object* v___x_231_; 
v_uri_230_ = lean_ctor_get(v_m_226_, 0);
lean_inc_ref(v_uri_230_);
v___x_231_ = l_System_Uri_fileUriToPath_x3f(v_uri_230_);
if (lean_obj_tag(v___x_231_) == 1)
{
lean_object* v_val_232_; lean_object* v___x_234_; uint8_t v_isShared_235_; uint8_t v_isSharedCheck_305_; 
v_val_232_ = lean_ctor_get(v___x_231_, 0);
v_isSharedCheck_305_ = !lean_is_exclusive(v___x_231_);
if (v_isSharedCheck_305_ == 0)
{
v___x_234_ = v___x_231_;
v_isShared_235_ = v_isSharedCheck_305_;
goto v_resetjp_233_;
}
else
{
lean_inc(v_val_232_);
lean_dec(v___x_231_);
v___x_234_ = lean_box(0);
v_isShared_235_ = v_isSharedCheck_305_;
goto v_resetjp_233_;
}
v_resetjp_233_:
{
lean_object* v___y_236_; uint8_t v___y_237_; 
{
struct lean_results_1 _res = l_Lean_determineLakePath();
v___y_236_ = _res.v0;
v___y_237_ = _res.v1;
}
if (v___y_237_ == 0)
{
uint8_t v___x_238_; 
v___x_238_ = l_System_FilePath_pathExists(v___y_236_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; uint8_t v_tag_240_; 
lean_dec(v___y_236_);
lean_del_object(v___x_234_);
lean_dec(v_val_232_);
lean_dec_ref(v_handleStderr_228_);
lean_dec_ref(v_header_227_);
lean_dec_ref(v_m_226_);
v___x_239_ = lean_box(1);
v_tag_240_ = 0;
struct lean_results_1 _res = {v___x_239_, v_tag_240_};
return _res;
}
else
{
lean_object* v___y_241_; uint8_t v___y_242_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_runLakeSetupFile(v_m_226_, v___y_236_, v_val_232_, v_header_227_, v_handleStderr_228_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
lean_dec_ref(v_m_226_);
if (v___y_242_ == 0)
{
lean_object* v_spawnArgs_243_; uint32_t v_exitCode_244_; lean_object* v_stdout_245_; lean_object* v_stderr_246_; lean_object* v_cmd_247_; lean_object* v_args_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; uint32_t v___x_266_; uint8_t v___x_267_; 
v_spawnArgs_243_ = lean_ctor_get(v___y_241_, 0);
lean_inc_ref(v_spawnArgs_243_);
v_exitCode_244_ = lean_ctor_get_uint32(v___y_241_, sizeof(void*)*3);
v_stdout_245_ = lean_ctor_get(v___y_241_, 1);
lean_inc_ref(v_stdout_245_);
v_stderr_246_ = lean_ctor_get(v___y_241_, 2);
lean_inc_ref(v_stderr_246_);
lean_dec(v___y_241_);
v_cmd_247_ = lean_ctor_get(v_spawnArgs_243_, 1);
lean_inc_ref(v_cmd_247_);
v_args_248_ = lean_ctor_get(v_spawnArgs_243_, 2);
lean_inc_ref(v_args_248_);
lean_dec_ref(v_spawnArgs_243_);
v___x_249_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__0));
v___x_250_ = lean_array_to_list(v_args_248_);
v___x_251_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_251_, 0, v_cmd_247_);
lean_ctor_set(v___x_251_, 1, v___x_250_);
v___x_252_ = l_String_intercalate(v___x_249_, v___x_251_);
v___x_266_ = 0;
v___x_267_ = lean_uint32_dec_eq(v_exitCode_244_, v___x_266_);
if (v___x_267_ == 0)
{
uint32_t v___x_268_; uint8_t v___x_269_; 
lean_del_object(v___x_234_);
v___x_268_ = 2;
v___x_269_ = lean_uint32_dec_eq(v_exitCode_244_, v___x_268_);
if (v___x_269_ == 0)
{
uint32_t v___x_270_; uint8_t v___x_271_; 
v___x_270_ = 3;
v___x_271_ = lean_uint32_dec_eq(v_exitCode_244_, v___x_270_);
if (v___x_271_ == 0)
{
lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; uint8_t v_tag_281_; 
v___x_272_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__4));
v___x_273_ = lean_string_append(v___x_272_, v___x_252_);
lean_dec_ref(v___x_252_);
v___x_274_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__5));
v___x_275_ = lean_string_append(v___x_273_, v___x_274_);
v___x_276_ = lean_string_append(v___x_275_, v_stdout_245_);
lean_dec_ref(v_stdout_245_);
v___x_277_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__3));
v___x_278_ = lean_string_append(v___x_276_, v___x_277_);
v___x_279_ = lean_string_append(v___x_278_, v_stderr_246_);
lean_dec_ref(v_stderr_246_);
v___x_280_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_280_, 0, v___x_279_);
v_tag_281_ = 0;
struct lean_results_1 _res = {v___x_280_, v_tag_281_};
return _res;
}
else
{
lean_object* v___x_282_; uint8_t v_tag_283_; 
lean_dec_ref(v___x_252_);
lean_dec_ref(v_stderr_246_);
lean_dec_ref(v_stdout_245_);
v___x_282_ = lean_box(2);
v_tag_283_ = 0;
struct lean_results_1 _res = {v___x_282_, v_tag_283_};
return _res;
}
}
else
{
lean_object* v___x_284_; uint8_t v_tag_285_; 
lean_dec_ref(v___x_252_);
lean_dec_ref(v_stderr_246_);
lean_dec_ref(v_stdout_245_);
v___x_284_ = lean_box(1);
v_tag_285_ = 0;
struct lean_results_1 _res = {v___x_284_, v_tag_285_};
return _res;
}
}
else
{
lean_object* v___y_286_; uint8_t v___y_287_; 
lean_inc_ref(v_stdout_245_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v_stdout_245_);
v___y_286_ = _res.v0;
v___y_287_ = _res.v1;
}
if (v___y_287_ == 0)
{
lean_dec(v___y_286_);
goto v___jp_253_;
}
else
{
lean_object* v___y_288_; uint8_t v___y_289_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonModuleSetup_fromJson(v___y_286_);
v___y_288_ = _res.v0;
v___y_289_ = _res.v1;
}
lean_dec(v___y_286_);
if (v___y_289_ == 1)
{
lean_object* v_dynlibs_293_; lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v___x_296_; 
lean_dec_ref(v___x_252_);
lean_dec_ref(v_stderr_246_);
lean_dec_ref(v_stdout_245_);
lean_del_object(v___x_234_);
v_dynlibs_293_ = lean_ctor_get(v___y_288_, 4);
v___x_294_ = lean_unsigned_to_nat(0u);
v___x_295_ = lean_array_get_size(v_dynlibs_293_);
v___x_296_ = lean_nat_dec_lt(v___x_294_, v___x_295_);
if (v___x_296_ == 0)
{
goto v___jp_290_;
}
else
{
lean_object* v___x_297_; size_t v___x_298_; size_t v___x_299_; lean_object* v___y_300_; uint8_t v___y_301_; 
v___x_297_ = lean_box(0);
v___x_298_ = ((size_t)0ULL);
v___x_299_ = lean_usize_of_nat(v___x_295_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Server_FileWorker_setupFile_spec__0(v_dynlibs_293_, v___x_298_, v___x_299_, v___x_297_);
v___y_300_ = _res.v0;
v___y_301_ = _res.v1;
}
if (v___y_301_ == 0)
{
lean_dec(v___y_300_);
goto v___jp_290_;
}
else
{
uint8_t v_tag_302_; 
lean_dec(v___y_288_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___y_300_, v_tag_302_};
return _res;
}
}
v___jp_290_:
{
lean_object* v___x_291_; uint8_t v_tag_292_; 
v___x_291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_291_, 0, v___y_288_);
v_tag_292_ = 0;
struct lean_results_1 _res = {v___x_291_, v_tag_292_};
return _res;
}
}
else
{
lean_dec(v___y_288_);
goto v___jp_253_;
}
}
}
v___jp_253_:
{
lean_object* v___x_254_; lean_object* v___x_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_263_; 
v___x_254_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__1));
v___x_255_ = lean_string_append(v___x_254_, v___x_252_);
lean_dec_ref(v___x_252_);
v___x_256_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__2));
v___x_257_ = lean_string_append(v___x_255_, v___x_256_);
v___x_258_ = lean_string_append(v___x_257_, v_stdout_245_);
lean_dec_ref(v_stdout_245_);
v___x_259_ = ((lean_object*)(l_Lean_Server_FileWorker_setupFile___closed__3));
v___x_260_ = lean_string_append(v___x_258_, v___x_259_);
v___x_261_ = lean_string_append(v___x_260_, v_stderr_246_);
lean_dec_ref(v_stderr_246_);
if (v_isShared_235_ == 0)
{
lean_ctor_set_tag(v___x_234_, 3);
lean_ctor_set(v___x_234_, 0, v___x_261_);
v___x_263_ = v___x_234_;
goto v_reusejp_262_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_261_);
v___x_263_ = v_reuseFailAlloc_265_;
goto v_reusejp_262_;
}
v_reusejp_262_:
{
uint8_t v_tag_264_; 
v_tag_264_ = 0;
struct lean_results_1 _res = {v___x_263_, v_tag_264_};
return _res;
}
}
}
else
{
uint8_t v_tag_303_; 
lean_del_object(v___x_234_);
v_tag_303_ = 1;
struct lean_results_1 _res = {v___y_241_, v_tag_303_};
return _res;
}
}
}
else
{
uint8_t v_tag_304_; 
lean_del_object(v___x_234_);
lean_dec(v_val_232_);
lean_dec_ref(v_handleStderr_228_);
lean_dec_ref(v_header_227_);
lean_dec_ref(v_m_226_);
v_tag_304_ = 1;
struct lean_results_1 _res = {v___y_236_, v_tag_304_};
return _res;
}
}
}
else
{
lean_object* v___x_306_; uint8_t v_tag_307_; 
lean_dec(v___x_231_);
lean_dec_ref(v_handleStderr_228_);
lean_dec_ref(v_header_227_);
lean_dec_ref(v_m_226_);
v___x_306_ = lean_box(1);
v_tag_307_ = 0;
struct lean_results_1 _res = {v___x_306_, v_tag_307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Server_FileWorker_setupFile___boxed(lean_object* v_m_308_, lean_object* v_header_309_, lean_object* v_handleStderr_310_, lean_object* v_a_311_){
_start:
{
lean_object* v_res_312_; 
{
struct lean_results_1 _res = l_Lean_Server_FileWorker_setupFile(v_m_308_, v_header_309_, v_handleStderr_310_);
v_res_312_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_312_, 0, _res.v0);
}
return v_res_312_;
}
}
lean_object* runtime_initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* runtime_initialize_Lean_Util_LakePath(uint8_t builtin);
lean_object* runtime_initialize_Lean_Server_ServerTask(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Server_FileWorker_SetupFile(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_ServerTask(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Server_FileWorker_SetupFile(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Server_Utils(uint8_t builtin);
lean_object* initialize_Lean_Util_LakePath(uint8_t builtin);
lean_object* initialize_Lean_Server_ServerTask(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Server_FileWorker_SetupFile(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Server_Utils(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Util_LakePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Server_ServerTask(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Server_FileWorker_SetupFile(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Server_FileWorker_SetupFile(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Server_FileWorker_SetupFile(builtin);
}
#ifdef __cplusplus
}
#endif
