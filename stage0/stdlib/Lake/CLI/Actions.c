// Lean compiler output
// Module: Lake.CLI.Actions
// Imports: public import Lake.Config.Workspace import Lake.Build.Run import Lake.Build.Actions import Lake.Build.Targets import Lake.Build.Module import Lake.Util.Proc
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
extern lean_object* l_Lake_LeanExe_exeFacet;
extern lean_object* l_Lake_LeanExe_keyword;
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lake_Workspace_augmentedEnvVars(lean_object*);
lean_object* lean_io_process_spawn(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_Process_Child_wait(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_String_toName(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Lake_Package_findTargetDecl_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
extern lean_object* l_Lake_LeanLib_defaultFacet;
struct lean_results_1 l_Lake_Workspace_runBuild___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lake_Script_run(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Lake_tar(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* l_Lake_Workspace_findLeanExe_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* l_Lake_untar(lean_object*, lean_object*, uint8_t, lean_object*);
lean_object* l_Lake_prepareLeanCommand___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_proc(lean_object*, uint8_t, lean_object*, lean_object*);
extern lean_object* l_Lake_defaultLakeDir;
static const lean_ctor_object l_Lake_env___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_env___closed__0 = (const lean_object*)&l_Lake_env___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lake_env(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_env___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_exe___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_exe___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_exe___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "unknown executable `"};
static const lean_object* l_Lake_exe___closed__0 = (const lean_object*)&l_Lake_exe___closed__0_value;
static const lean_string_object l_Lake_exe___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lake_exe___closed__1 = (const lean_object*)&l_Lake_exe___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_exe(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_exe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_pack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "packing "};
static const lean_object* l_Lake_Package_pack___closed__0 = (const lean_object*)&l_Lake_Package_pack___closed__0_value;
static const lean_array_object l_Lake_Package_pack___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Package_pack___closed__1 = (const lean_object*)&l_Lake_Package_pack___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_Package_pack(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_pack___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_unpack___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "unpacking "};
static const lean_object* l_Lake_Package_unpack___closed__0 = (const lean_object*)&l_Lake_Package_unpack___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_unpack(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_unpack___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_uploadRelease___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "gh"};
static const lean_object* l_Lake_Package_uploadRelease___closed__0 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__0_value;
static const lean_array_object l_Lake_Package_uploadRelease___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Package_uploadRelease___closed__1 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__1_value;
static const lean_string_object l_Lake_Package_uploadRelease___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "uploading "};
static const lean_object* l_Lake_Package_uploadRelease___closed__2 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__2_value;
static const lean_string_object l_Lake_Package_uploadRelease___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l_Lake_Package_uploadRelease___closed__3 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__3_value;
static const lean_string_object l_Lake_Package_uploadRelease___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "release"};
static const lean_object* l_Lake_Package_uploadRelease___closed__4 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__4_value;
static const lean_string_object l_Lake_Package_uploadRelease___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "upload"};
static const lean_object* l_Lake_Package_uploadRelease___closed__5 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__5_value;
static const lean_string_object l_Lake_Package_uploadRelease___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "--clobber"};
static const lean_object* l_Lake_Package_uploadRelease___closed__6 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__6_value;
static lean_once_cell_t l_Lake_Package_uploadRelease___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_uploadRelease___closed__7;
static lean_once_cell_t l_Lake_Package_uploadRelease___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_uploadRelease___closed__8;
static const lean_string_object l_Lake_Package_uploadRelease___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-R"};
static const lean_object* l_Lake_Package_uploadRelease___closed__9 = (const lean_object*)&l_Lake_Package_uploadRelease___closed__9_value;
static lean_once_cell_t l_Lake_Package_uploadRelease___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_uploadRelease___closed__10;
LEAN_EXPORT lean_object* l_Lake_Package_uploadRelease(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_uploadRelease___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___boxed(lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_resolveDriver___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ": invalid "};
static const lean_object* l_Lake_Package_resolveDriver___closed__0 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__0_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " driver '"};
static const lean_object* l_Lake_Package_resolveDriver___closed__1 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__1_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "' (too many '/')"};
static const lean_object* l_Lake_Package_resolveDriver___closed__2 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__2_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = ": unknown "};
static const lean_object* l_Lake_Package_resolveDriver___closed__3 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__3_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = " driver package '"};
static const lean_object* l_Lake_Package_resolveDriver___closed__4 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__4_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lake_Package_resolveDriver___closed__5 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__5_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ": no "};
static const lean_object* l_Lake_Package_resolveDriver___closed__6 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__6_value;
static const lean_string_object l_Lake_Package_resolveDriver___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " driver configured"};
static const lean_object* l_Lake_Package_resolveDriver___closed__7 = (const lean_object*)&l_Lake_Package_resolveDriver___closed__7_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Package_resolveDriver(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_resolveDriver___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_test___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "test"};
static const lean_object* l_Lake_Package_test___closed__0 = (const lean_object*)&l_Lake_Package_test___closed__0_value;
static const lean_string_object l_Lake_Package_test___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = ": invalid test driver: unknown script, executable, or library '"};
static const lean_object* l_Lake_Package_test___closed__1 = (const lean_object*)&l_Lake_Package_test___closed__1_value;
static const lean_string_object l_Lake_Package_test___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = ": arguments cannot be passed to a library test driver"};
static const lean_object* l_Lake_Package_test___closed__2 = (const lean_object*)&l_Lake_Package_test___closed__2_value;
static const lean_string_object l_Lake_Package_test___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lean_lib"};
static const lean_object* l_Lake_Package_test___closed__3 = (const lean_object*)&l_Lake_Package_test___closed__3_value;
static const lean_ctor_object l_Lake_Package_test___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lake_Package_test___closed__3_value),LEAN_SCALAR_PTR_LITERAL(99, 123, 8, 14, 20, 41, 164, 170)}};
static const lean_object* l_Lake_Package_test___closed__4 = (const lean_object*)&l_Lake_Package_test___closed__4_value;
LEAN_EXPORT lean_object* l_Lake_Package_test___boxed__const__1;
LEAN_EXPORT struct lean_results_1 l_Lake_Package_test(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_test___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_lint___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lint"};
static const lean_object* l_Lake_Package_lint___closed__0 = (const lean_object*)&l_Lake_Package_lint___closed__0_value;
static const lean_string_object l_Lake_Package_lint___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = ": invalid lint driver: unknown script or executable '"};
static const lean_object* l_Lake_Package_lint___closed__1 = (const lean_object*)&l_Lake_Package_lint___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_Package_lint(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_lint___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_Workspace_evalLeanFile(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Workspace_evalLeanFile___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lake_env(lean_object* v_cmd_3_, lean_object* v_args_4_, lean_object* v_a_5_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; uint8_t v___x_10_; uint8_t v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
lean_inc(v_a_5_);
v___x_7_ = l_Lake_Workspace_augmentedEnvVars(v_a_5_);
v___x_8_ = ((lean_object*)(l_Lake_env___closed__0));
v___x_9_ = lean_box(0);
v___x_10_ = 1;
v___x_11_ = 0;
v___x_12_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_12_, 0, v___x_8_);
lean_ctor_set(v___x_12_, 1, v_cmd_3_);
lean_ctor_set(v___x_12_, 2, v_args_4_);
lean_ctor_set(v___x_12_, 3, v___x_9_);
lean_ctor_set(v___x_12_, 4, v___x_7_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*5, v___x_10_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*5 + 1, v___x_11_);
v___x_13_ = lean_io_process_spawn(v___x_12_);
if (lean_ptr_tag(v___x_13_) == 0)
{
lean_object* v_a_14_; lean_object* v___y_15_; uint8_t v___y_16_; 
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
lean_dec_ref_known(v___x_13_, 1);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v___x_8_, v_a_14_);
v___y_15_ = _res.v0;
v___y_16_ = _res.v1;
}
lean_dec(v_a_14_);
struct lean_results_1 _res = {v___y_15_, v___y_16_};
return _res;
}
else
{
lean_object* v_a_17_; uint8_t v_tag_18_; 
v_a_17_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_17_);
lean_dec_ref_known(v___x_13_, 1);
v_tag_18_ = 1;
struct lean_results_1 _res = {v_a_17_, v_tag_18_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_env___boxed(lean_object* v_cmd_19_, lean_object* v_args_20_, lean_object* v_a_21_, lean_object* v_a_22_){
_start:
{
lean_object* v_res_23_; 
{
struct lean_results_1 _res = l_Lake_env(v_cmd_19_, v_args_20_, v_a_21_);
v_res_23_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_23_, 0, _res.v0);
}
lean_dec(v_a_21_);
return v_res_23_;
}
}
LEAN_EXPORT lean_object* l_Lake_exe___lam__0(lean_object* v_val_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_pkg_32_; lean_object* v_name_33_; lean_object* v_keyName_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; lean_object* v___x_39_; 
v_pkg_32_ = lean_ctor_get(v_val_24_, 0);
v_name_33_ = lean_ctor_get(v_val_24_, 1);
v_keyName_34_ = lean_ctor_get(v_pkg_32_, 2);
v___x_35_ = l_Lake_LeanExe_exeFacet;
lean_inc(v_name_33_);
lean_inc(v_keyName_34_);
v___x_36_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_36_, 0, v_keyName_34_);
lean_ctor_set(v___x_36_, 1, v_name_33_);
v___x_37_ = l_Lake_LeanExe_keyword;
v___x_38_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_38_, 0, v___x_36_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
lean_ctor_set(v___x_38_, 2, v_val_24_);
lean_ctor_set(v___x_38_, 3, v___x_35_);
v___x_39_ = lean_apply_7(v___y_25_, v___x_38_, v___y_26_, v___y_27_, v___y_28_, v___y_29_, v___y_30_, lean_box(0));
return v___x_39_;
}
}
LEAN_EXPORT lean_object* l_Lake_exe___lam__0___boxed(lean_object* v_val_40_, lean_object* v___y_41_, lean_object* v___y_42_, lean_object* v___y_43_, lean_object* v___y_44_, lean_object* v___y_45_, lean_object* v___y_46_, lean_object* v___y_47_){
_start:
{
lean_object* v_res_48_; 
v_res_48_ = l_Lake_exe___lam__0(v_val_40_, v___y_41_, v___y_42_, v___y_43_, v___y_44_, v___y_45_, v___y_46_);
return v_res_48_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_exe(lean_object* v_name_51_, lean_object* v_args_52_, lean_object* v_buildConfig_53_, lean_object* v_a_54_){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = l_Lake_Workspace_findLeanExe_x3f(v_name_51_, v_a_54_);
if (lean_obj_tag(v___x_56_) == 1)
{
lean_object* v_val_57_; lean_object* v___f_58_; lean_object* v___y_59_; uint8_t v___y_60_; 
lean_dec(v_name_51_);
v_val_57_ = lean_ctor_get(v___x_56_, 0);
lean_inc(v_val_57_);
lean_dec_ref_known(v___x_56_, 1);
v___f_58_ = lean_alloc_closure((void*)(l_Lake_exe___lam__0___boxed), 8, 1);
lean_closure_set(v___f_58_, 0, v_val_57_);
lean_inc(v_a_54_);
{
struct lean_results_1 _res = l_Lake_Workspace_runBuild___redArg(v_a_54_, v___f_58_, v_buildConfig_53_);
v___y_59_ = _res.v0;
v___y_60_ = _res.v1;
}
if (v___y_60_ == 0)
{
return l_Lake_env(v___y_59_, v_args_52_, v_a_54_);
}
else
{
uint8_t v_tag_63_; 
lean_dec_ref(v_args_52_);
v_tag_63_ = 1;
struct lean_results_1 _res = {v___y_59_, v_tag_63_};
return _res;
}
}
else
{
lean_object* v___x_64_; uint8_t v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v_tag_71_; 
lean_dec(v___x_56_);
lean_dec_ref(v_buildConfig_53_);
lean_dec_ref(v_args_52_);
v___x_64_ = ((lean_object*)(l_Lake_exe___closed__0));
v___x_65_ = 1;
v___x_66_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_51_, v___x_65_);
v___x_67_ = lean_string_append(v___x_64_, v___x_66_);
lean_dec_ref(v___x_66_);
v___x_68_ = ((lean_object*)(l_Lake_exe___closed__1));
v___x_69_ = lean_string_append(v___x_67_, v___x_68_);
v___x_70_ = lean_mk_io_user_error(v___x_69_);
v_tag_71_ = 1;
struct lean_results_1 _res = {v___x_70_, v_tag_71_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_exe___boxed(lean_object* v_name_72_, lean_object* v_args_73_, lean_object* v_buildConfig_74_, lean_object* v_a_75_, lean_object* v_a_76_){
_start:
{
lean_object* v_res_77_; 
{
struct lean_results_1 _res = l_Lake_exe(v_name_72_, v_args_73_, v_buildConfig_74_, v_a_75_);
v_res_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_77_, 0, _res.v0);
}
lean_dec(v_a_75_);
return v_res_77_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_pack(lean_object* v_pkg_81_, lean_object* v_file_82_, lean_object* v_a_83_){
_start:
{
lean_object* v_config_85_; lean_object* v_dir_86_; lean_object* v_buildDir_87_; lean_object* v___x_88_; lean_object* v___x_89_; uint8_t v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v_config_85_ = lean_ctor_get(v_pkg_81_, 6);
lean_inc_ref(v_config_85_);
v_dir_86_ = lean_ctor_get(v_pkg_81_, 4);
lean_inc_ref(v_dir_86_);
lean_dec_ref(v_pkg_81_);
v_buildDir_87_ = lean_ctor_get(v_config_85_, 5);
lean_inc_ref(v_buildDir_87_);
lean_dec_ref(v_config_85_);
v___x_88_ = ((lean_object*)(l_Lake_Package_pack___closed__0));
v___x_89_ = lean_string_append(v___x_88_, v_file_82_);
v___x_90_ = 1;
v___x_91_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_91_, 0, v___x_89_);
lean_ctor_set_uint8(v___x_91_, sizeof(void*)*1, v___x_90_);
v___x_92_ = lean_array_push(v_a_83_, v___x_91_);
v___x_93_ = l_System_FilePath_normalize(v_buildDir_87_);
v___x_94_ = l_Lake_joinRelative(v_dir_86_, v___x_93_);
v___x_95_ = 1;
v___x_96_ = ((lean_object*)(l_Lake_Package_pack___closed__1));
v___x_97_ = l_Lake_tar(v___x_94_, v_file_82_, v___x_95_, v___x_96_, v___x_92_);
return v___x_97_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_pack___boxed(lean_object* v_pkg_98_, lean_object* v_file_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
lean_object* v_res_102_; 
v_res_102_ = l_Lake_Package_pack(v_pkg_98_, v_file_99_, v_a_100_);
return v_res_102_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_unpack(lean_object* v_pkg_104_, lean_object* v_file_105_, lean_object* v_a_106_){
_start:
{
lean_object* v_config_108_; lean_object* v_dir_109_; lean_object* v_buildDir_110_; lean_object* v___x_111_; lean_object* v___x_112_; uint8_t v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; lean_object* v___x_119_; 
v_config_108_ = lean_ctor_get(v_pkg_104_, 6);
lean_inc_ref(v_config_108_);
v_dir_109_ = lean_ctor_get(v_pkg_104_, 4);
lean_inc_ref(v_dir_109_);
lean_dec_ref(v_pkg_104_);
v_buildDir_110_ = lean_ctor_get(v_config_108_, 5);
lean_inc_ref(v_buildDir_110_);
lean_dec_ref(v_config_108_);
v___x_111_ = ((lean_object*)(l_Lake_Package_unpack___closed__0));
v___x_112_ = lean_string_append(v___x_111_, v_file_105_);
v___x_113_ = 1;
v___x_114_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_114_, 0, v___x_112_);
lean_ctor_set_uint8(v___x_114_, sizeof(void*)*1, v___x_113_);
v___x_115_ = lean_array_push(v_a_106_, v___x_114_);
v___x_116_ = l_System_FilePath_normalize(v_buildDir_110_);
v___x_117_ = l_Lake_joinRelative(v_dir_109_, v___x_116_);
v___x_118_ = 1;
v___x_119_ = l_Lake_untar(v_file_105_, v___x_117_, v___x_118_, v___x_115_);
return v___x_119_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_unpack___boxed(lean_object* v_pkg_120_, lean_object* v_file_121_, lean_object* v_a_122_, lean_object* v_a_123_){
_start:
{
lean_object* v_res_124_; 
v_res_124_ = l_Lake_Package_unpack(v_pkg_120_, v_file_121_, v_a_122_);
return v_res_124_;
}
}
static lean_object* _init_l_Lake_Package_uploadRelease___closed__7(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_133_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__4));
v___x_134_ = lean_unsigned_to_nat(5u);
v___x_135_ = lean_mk_empty_array_with_capacity(v___x_134_);
v___x_136_ = lean_array_push(v___x_135_, v___x_133_);
return v___x_136_;
}
}
static lean_object* _init_l_Lake_Package_uploadRelease___closed__8(void){
_start:
{
lean_object* v___x_137_; lean_object* v___x_138_; lean_object* v___x_139_; 
v___x_137_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__5));
v___x_138_ = lean_obj_once(&l_Lake_Package_uploadRelease___closed__7, &l_Lake_Package_uploadRelease___closed__7_once, _init_l_Lake_Package_uploadRelease___closed__7);
v___x_139_ = lean_array_push(v___x_138_, v___x_137_);
return v___x_139_;
}
}
static lean_object* _init_l_Lake_Package_uploadRelease___closed__10(void){
_start:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_141_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__9));
v___x_142_ = lean_unsigned_to_nat(2u);
v___x_143_ = lean_mk_empty_array_with_capacity(v___x_142_);
v___x_144_ = lean_array_push(v___x_143_, v___x_141_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_uploadRelease(lean_object* v_pkg_145_, lean_object* v_tag_146_, lean_object* v_a_147_){
_start:
{
lean_object* v_args_150_; lean_object* v___y_151_; lean_object* v_dir_160_; lean_object* v_config_161_; lean_object* v_buildArchive_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_165_; lean_object* v___x_166_; 
v_dir_160_ = lean_ctor_get(v_pkg_145_, 4);
v_config_161_ = lean_ctor_get(v_pkg_145_, 6);
lean_inc_ref(v_config_161_);
v_buildArchive_162_ = lean_ctor_get(v_pkg_145_, 22);
lean_inc_ref_n(v_buildArchive_162_, 2);
v___x_163_ = l_Lake_defaultLakeDir;
lean_inc_ref(v_dir_160_);
v___x_164_ = l_Lake_joinRelative(v_dir_160_, v___x_163_);
v___x_165_ = l_Lake_joinRelative(v___x_164_, v_buildArchive_162_);
lean_inc_ref(v___x_165_);
v___x_166_ = l_Lake_Package_pack(v_pkg_145_, v___x_165_, v_a_147_);
if (lean_ptr_tag(v___x_166_) == 0)
{
lean_object* v_a_167_; lean_object* v_releaseRepo_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; uint8_t v___x_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; lean_object* v___x_180_; lean_object* v___x_181_; 
v_a_167_ = lean_ctor_get(v___x_166_, 1);
lean_inc(v_a_167_);
lean_dec_ref_known(v___x_166_, 2);
v_releaseRepo_168_ = lean_ctor_get(v_config_161_, 10);
lean_inc(v_releaseRepo_168_);
lean_dec_ref(v_config_161_);
v___x_169_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__2));
v___x_170_ = lean_string_append(v___x_169_, v_tag_146_);
v___x_171_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__3));
v___x_172_ = lean_string_append(v___x_170_, v___x_171_);
v___x_173_ = lean_string_append(v___x_172_, v_buildArchive_162_);
lean_dec_ref(v_buildArchive_162_);
v___x_174_ = 1;
v___x_175_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_175_, 0, v___x_173_);
lean_ctor_set_uint8(v___x_175_, sizeof(void*)*1, v___x_174_);
v___x_176_ = lean_array_push(v_a_167_, v___x_175_);
v___x_177_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__6));
v___x_178_ = lean_obj_once(&l_Lake_Package_uploadRelease___closed__8, &l_Lake_Package_uploadRelease___closed__8_once, _init_l_Lake_Package_uploadRelease___closed__8);
v___x_179_ = lean_array_push(v___x_178_, v_tag_146_);
v___x_180_ = lean_array_push(v___x_179_, v___x_165_);
v___x_181_ = lean_array_push(v___x_180_, v___x_177_);
if (lean_obj_tag(v_releaseRepo_168_) == 1)
{
lean_object* v_val_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; 
v_val_182_ = lean_ctor_get(v_releaseRepo_168_, 0);
lean_inc(v_val_182_);
lean_dec_ref_known(v_releaseRepo_168_, 1);
v___x_183_ = lean_obj_once(&l_Lake_Package_uploadRelease___closed__10, &l_Lake_Package_uploadRelease___closed__10_once, _init_l_Lake_Package_uploadRelease___closed__10);
v___x_184_ = lean_array_push(v___x_183_, v_val_182_);
v___x_185_ = l_Array_append___redArg(v___x_181_, v___x_184_);
lean_dec_ref(v___x_184_);
v_args_150_ = v___x_185_;
v___y_151_ = v___x_176_;
goto v___jp_149_;
}
else
{
lean_dec(v_releaseRepo_168_);
v_args_150_ = v___x_181_;
v___y_151_ = v___x_176_;
goto v___jp_149_;
}
}
else
{
lean_dec_ref(v___x_165_);
lean_dec_ref(v_buildArchive_162_);
lean_dec_ref(v_config_161_);
lean_dec_ref(v_tag_146_);
return v___x_166_;
}
v___jp_149_:
{
lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; uint8_t v___x_157_; lean_object* v___x_158_; lean_object* v___x_159_; 
v___x_152_ = ((lean_object*)(l_Lake_env___closed__0));
v___x_153_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__0));
v___x_154_ = lean_box(0);
v___x_155_ = ((lean_object*)(l_Lake_Package_uploadRelease___closed__1));
v___x_156_ = 1;
v___x_157_ = 0;
v___x_158_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_158_, 0, v___x_152_);
lean_ctor_set(v___x_158_, 1, v___x_153_);
lean_ctor_set(v___x_158_, 2, v_args_150_);
lean_ctor_set(v___x_158_, 3, v___x_154_);
lean_ctor_set(v___x_158_, 4, v___x_155_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5, v___x_156_);
lean_ctor_set_uint8(v___x_158_, sizeof(void*)*5 + 1, v___x_157_);
v___x_159_ = l_Lake_proc(v___x_158_, v___x_157_, v___x_154_, v___y_151_);
return v___x_159_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_uploadRelease___boxed(lean_object* v_pkg_186_, lean_object* v_tag_187_, lean_object* v_a_188_, lean_object* v_a_189_){
_start:
{
lean_object* v_res_190_; 
v_res_190_ = l_Lake_Package_uploadRelease(v_pkg_186_, v_tag_187_, v_a_188_);
return v_res_190_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg(){
_start:
{
lean_object* v___x_194_; 
v___x_194_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg___closed__0));
return v___x_194_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg___boxed(lean_object* v___dummy_195_){
_start:
{
lean_object* v_res_196_; 
v_res_196_ = l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg();
return v_res_196_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0(void){
_start:
{
lean_object* v___x_197_; 
v___x_197_ = l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___redArg();
return v___x_197_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0(lean_object* v_s_198_){
_start:
{
lean_object* v___x_199_; 
v___x_199_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0);
return v___x_199_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___boxed(lean_object* v_s_200_){
_start:
{
lean_object* v_res_201_; 
v_res_201_ = l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0(v_s_200_);
lean_dec_ref(v_s_200_);
return v_res_201_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2(lean_object* v___x_205_, lean_object* v_as_206_, size_t v_sz_207_, size_t v_i_208_, lean_object* v_b_209_){
_start:
{
uint8_t v___x_210_; 
v___x_210_ = lean_usize_dec_lt(v_i_208_, v_sz_207_);
if (v___x_210_ == 0)
{
lean_inc_ref(v_b_209_);
return v_b_209_;
}
else
{
lean_object* v_a_211_; lean_object* v_baseName_212_; lean_object* v___x_213_; uint8_t v___x_214_; 
v_a_211_ = lean_array_uget_borrowed(v_as_206_, v_i_208_);
v_baseName_212_ = lean_ctor_get(v_a_211_, 1);
v___x_213_ = lean_box(0);
v___x_214_ = lean_name_eq(v_baseName_212_, v___x_205_);
if (v___x_214_ == 0)
{
lean_object* v___x_215_; size_t v___x_216_; size_t v___x_217_; 
v___x_215_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___closed__0));
v___x_216_ = ((size_t)1ULL);
v___x_217_ = lean_usize_add(v_i_208_, v___x_216_);
v_i_208_ = v___x_217_;
v_b_209_ = v___x_215_;
goto _start;
}
else
{
lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
lean_inc(v_a_211_);
v___x_219_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_219_, 0, v_a_211_);
v___x_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_220_, 0, v___x_219_);
v___x_221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
lean_ctor_set(v___x_221_, 1, v___x_213_);
return v___x_221_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___boxed(lean_object* v___x_222_, lean_object* v_as_223_, lean_object* v_sz_224_, lean_object* v_i_225_, lean_object* v_b_226_){
_start:
{
size_t v_sz_boxed_227_; size_t v_i_boxed_228_; lean_object* v_res_229_; 
v_sz_boxed_227_ = lean_unbox_usize(v_sz_224_);
lean_dec(v_sz_224_);
v_i_boxed_228_ = lean_unbox_usize(v_i_225_);
lean_dec(v_i_225_);
v_res_229_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2(v___x_222_, v_as_223_, v_sz_boxed_227_, v_i_boxed_228_, v_b_226_);
lean_dec_ref(v_b_226_);
lean_dec_ref(v_as_223_);
lean_dec(v___x_222_);
return v_res_229_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg(lean_object* v_driver_230_, lean_object* v___x_231_, lean_object* v___x_232_, lean_object* v_a_233_, lean_object* v_b_234_){
_start:
{
lean_object* v_it_236_; lean_object* v_startInclusive_237_; lean_object* v_endExclusive_238_; 
if (!lean_is_scalar(v_a_233_))
{
lean_object* v_currPos_243_; lean_object* v_searcher_244_; lean_object* v___x_246_; uint8_t v_isShared_247_; uint8_t v_isSharedCheck_267_; 
v_currPos_243_ = lean_ctor_get(v_a_233_, 0);
v_searcher_244_ = lean_ctor_get(v_a_233_, 1);
v_isSharedCheck_267_ = !lean_is_exclusive(v_a_233_);
if (v_isSharedCheck_267_ == 0)
{
v___x_246_ = v_a_233_;
v_isShared_247_ = v_isSharedCheck_267_;
goto v_resetjp_245_;
}
else
{
lean_inc(v_searcher_244_);
lean_inc(v_currPos_243_);
lean_dec(v_a_233_);
v___x_246_ = lean_box(0);
v_isShared_247_ = v_isSharedCheck_267_;
goto v_resetjp_245_;
}
v_resetjp_245_:
{
uint8_t v_decide_248_; 
v_decide_248_ = lean_nat_dec_eq(v_searcher_244_, v___x_232_);
if (v_decide_248_ == 0)
{
uint32_t v___x_249_; uint32_t v___x_250_; uint8_t v___x_251_; 
v___x_249_ = 47;
v___x_250_ = lean_string_utf8_get_fast(v_driver_230_, v_searcher_244_);
v___x_251_ = lean_uint32_dec_eq(v___x_250_, v___x_249_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___x_254_; 
v___x_252_ = lean_string_utf8_next_fast(v_driver_230_, v_searcher_244_);
lean_dec(v_searcher_244_);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 1, v___x_252_);
v___x_254_ = v___x_246_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_256_; 
v_reuseFailAlloc_256_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_256_, 0, v_currPos_243_);
lean_ctor_set(v_reuseFailAlloc_256_, 1, v___x_252_);
v___x_254_ = v_reuseFailAlloc_256_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
v_a_233_ = v___x_254_;
goto _start;
}
}
else
{
lean_object* v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v_slice_260_; lean_object* v_nextIt_262_; 
v___x_257_ = lean_string_utf8_next_fast(v_driver_230_, v_searcher_244_);
v___x_258_ = lean_nat_sub(v___x_257_, v_searcher_244_);
v___x_259_ = lean_nat_add(v_searcher_244_, v___x_258_);
lean_dec(v___x_258_);
v_slice_260_ = l_String_Slice_subslice_x21(v___x_231_, v_currPos_243_, v_searcher_244_);
lean_inc(v___x_259_);
if (v_isShared_247_ == 0)
{
lean_ctor_set(v___x_246_, 1, v___x_259_);
lean_ctor_set(v___x_246_, 0, v___x_259_);
v_nextIt_262_ = v___x_246_;
goto v_reusejp_261_;
}
else
{
lean_object* v_reuseFailAlloc_265_; 
v_reuseFailAlloc_265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_265_, 0, v___x_259_);
lean_ctor_set(v_reuseFailAlloc_265_, 1, v___x_259_);
v_nextIt_262_ = v_reuseFailAlloc_265_;
goto v_reusejp_261_;
}
v_reusejp_261_:
{
lean_object* v_startInclusive_263_; lean_object* v_endExclusive_264_; 
v_startInclusive_263_ = lean_ctor_get(v_slice_260_, 0);
lean_inc(v_startInclusive_263_);
v_endExclusive_264_ = lean_ctor_get(v_slice_260_, 1);
lean_inc(v_endExclusive_264_);
lean_dec_ref(v_slice_260_);
v_it_236_ = v_nextIt_262_;
v_startInclusive_237_ = v_startInclusive_263_;
v_endExclusive_238_ = v_endExclusive_264_;
goto v___jp_235_;
}
}
}
else
{
lean_object* v___x_266_; 
lean_del_object(v___x_246_);
lean_dec(v_searcher_244_);
v___x_266_ = lean_box(1);
lean_inc(v___x_232_);
v_it_236_ = v___x_266_;
v_startInclusive_237_ = v_currPos_243_;
v_endExclusive_238_ = v___x_232_;
goto v___jp_235_;
}
}
}
else
{
lean_dec(v___x_232_);
lean_dec_ref(v_driver_230_);
return v_b_234_;
}
v___jp_235_:
{
lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; 
lean_inc_ref(v_driver_230_);
v___x_239_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_239_, 0, v_driver_230_);
lean_ctor_set(v___x_239_, 1, v_startInclusive_237_);
lean_ctor_set(v___x_239_, 2, v_endExclusive_238_);
v___x_240_ = l_String_Slice_toString(v___x_239_);
lean_dec_ref_known(v___x_239_, 3);
v___x_241_ = lean_array_push(v_b_234_, v___x_240_);
v_a_233_ = v_it_236_;
v_b_234_ = v___x_241_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg___boxed(lean_object* v_driver_268_, lean_object* v___x_269_, lean_object* v___x_270_, lean_object* v_a_271_, lean_object* v_b_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg(v_driver_268_, v___x_269_, v___x_270_, v_a_271_, v_b_272_);
lean_dec_ref(v___x_269_);
return v_res_273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Package_resolveDriver(lean_object* v_pkg_282_, lean_object* v_kind_283_, lean_object* v_driver_284_, lean_object* v_a_285_){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; uint8_t v___x_289_; 
v___x_287_ = lean_string_utf8_byte_size(v_driver_284_);
v___x_288_ = lean_unsigned_to_nat(0u);
v___x_289_ = lean_nat_dec_eq(v___x_287_, v___x_288_);
if (v___x_289_ == 0)
{
lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; 
lean_inc_ref_n(v_driver_284_, 2);
v___x_303_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_303_, 0, v_driver_284_);
lean_ctor_set(v___x_303_, 1, v___x_288_);
lean_ctor_set(v___x_303_, 2, v___x_287_);
v___x_304_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_Package_resolveDriver_spec__0___closed__0);
v___x_305_ = ((lean_object*)(l_Lake_Package_pack___closed__1));
v___x_306_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg(v_driver_284_, v___x_303_, v___x_287_, v___x_304_, v___x_305_);
lean_dec_ref_known(v___x_303_, 3);
v___x_307_ = lean_array_to_list(v___x_306_);
if (lean_obj_tag(v___x_307_) == 1)
{
lean_object* v_head_308_; lean_object* v_tail_309_; lean_object* v___x_311_; uint8_t v_isShared_312_; uint8_t v_isSharedCheck_350_; 
v_head_308_ = lean_ctor_get(v___x_307_, 0);
v_tail_309_ = lean_ctor_get(v___x_307_, 1);
v_isSharedCheck_350_ = !lean_is_exclusive(v___x_307_);
if (v_isSharedCheck_350_ == 0)
{
v___x_311_ = v___x_307_;
v_isShared_312_ = v_isSharedCheck_350_;
goto v_resetjp_310_;
}
else
{
lean_inc(v_tail_309_);
lean_inc(v_head_308_);
lean_dec(v___x_307_);
v___x_311_ = lean_box(0);
v_isShared_312_ = v_isSharedCheck_350_;
goto v_resetjp_310_;
}
v_resetjp_310_:
{
if (!lean_is_scalar(v_tail_309_))
{
lean_object* v_tail_330_; 
lean_del_object(v___x_311_);
v_tail_330_ = lean_ctor_get(v_tail_309_, 1);
if (lean_obj_tag(v_tail_330_) == 0)
{
lean_object* v_head_331_; lean_object* v_packages_332_; lean_object* v___x_333_; lean_object* v___x_334_; size_t v_sz_335_; size_t v___x_336_; lean_object* v___x_337_; lean_object* v_fst_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_348_; 
lean_dec_ref(v_driver_284_);
v_head_331_ = lean_ctor_get(v_tail_309_, 0);
lean_inc(v_head_331_);
lean_dec_ref_known(v_tail_309_, 2);
v_packages_332_ = lean_ctor_get(v_a_285_, 4);
lean_inc(v_head_308_);
v___x_333_ = l_String_toName(v_head_308_);
v___x_334_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2___closed__0));
v_sz_335_ = lean_array_size(v_packages_332_);
v___x_336_ = ((size_t)0ULL);
v___x_337_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_Package_resolveDriver_spec__2(v___x_333_, v_packages_332_, v_sz_335_, v___x_336_, v___x_334_);
lean_dec(v___x_333_);
v_fst_338_ = lean_ctor_get(v___x_337_, 0);
v_isSharedCheck_348_ = !lean_is_exclusive(v___x_337_);
if (v_isSharedCheck_348_ == 0)
{
lean_object* v_unused_349_; 
v_unused_349_ = lean_ctor_get(v___x_337_, 1);
lean_dec(v_unused_349_);
v___x_340_ = v___x_337_;
v_isShared_341_ = v_isSharedCheck_348_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_fst_338_);
lean_dec(v___x_337_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_348_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
if (!lean_is_scalar(v_fst_338_))
{
lean_object* v_val_342_; 
v_val_342_ = lean_ctor_get(v_fst_338_, 0);
lean_inc(v_val_342_);
lean_dec_ref_known(v_fst_338_, 1);
if (lean_obj_tag(v_val_342_) == 1)
{
lean_object* v_val_343_; lean_object* v___x_345_; 
lean_dec(v_head_308_);
lean_dec_ref(v_pkg_282_);
v_val_343_ = lean_ctor_get(v_val_342_, 0);
lean_inc(v_val_343_);
lean_dec_ref_known(v_val_342_, 1);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 1, v_head_331_);
lean_ctor_set(v___x_340_, 0, v_val_343_);
v___x_345_ = v___x_340_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v_val_343_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_head_331_);
v___x_345_ = v_reuseFailAlloc_347_;
goto v_reusejp_344_;
}
v_reusejp_344_:
{
uint8_t v_tag_346_; 
v_tag_346_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_346_};
return _res;
}
}
else
{
lean_dec(v_val_342_);
lean_del_object(v___x_340_);
lean_dec(v_head_331_);
goto v___jp_313_;
}
}
else
{
lean_del_object(v___x_340_);
lean_dec(v_head_331_);
goto v___jp_313_;
}
}
}
else
{
lean_dec_ref_known(v_tail_309_, 2);
lean_dec(v_head_308_);
goto v___jp_290_;
}
}
else
{
lean_object* v___x_327_; 
lean_dec_ref(v_driver_284_);
if (v_isShared_312_ == 0)
{
lean_ctor_set_tag(v___x_311_, 0);
lean_ctor_set(v___x_311_, 1, v_head_308_);
lean_ctor_set(v___x_311_, 0, v_pkg_282_);
v___x_327_ = v___x_311_;
goto v_reusejp_326_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v_pkg_282_);
lean_ctor_set(v_reuseFailAlloc_329_, 1, v_head_308_);
v___x_327_ = v_reuseFailAlloc_329_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
uint8_t v_tag_328_; 
v_tag_328_ = 0;
struct lean_results_1 _res = {v___x_327_, v_tag_328_};
return _res;
}
}
v___jp_313_:
{
lean_object* v_baseName_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; uint8_t v_tag_325_; 
v_baseName_314_ = lean_ctor_get(v_pkg_282_, 1);
lean_inc(v_baseName_314_);
lean_dec_ref(v_pkg_282_);
v___x_315_ = l_Lean_Name_toString(v_baseName_314_, v___x_289_);
v___x_316_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__3));
v___x_317_ = lean_string_append(v___x_315_, v___x_316_);
v___x_318_ = lean_string_append(v___x_317_, v_kind_283_);
v___x_319_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__4));
v___x_320_ = lean_string_append(v___x_318_, v___x_319_);
v___x_321_ = lean_string_append(v___x_320_, v_head_308_);
lean_dec(v_head_308_);
v___x_322_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__5));
v___x_323_ = lean_string_append(v___x_321_, v___x_322_);
v___x_324_ = lean_mk_io_user_error(v___x_323_);
v_tag_325_ = 1;
struct lean_results_1 _res = {v___x_324_, v_tag_325_};
return _res;
}
}
}
else
{
lean_dec(v___x_307_);
goto v___jp_290_;
}
}
else
{
lean_object* v_baseName_351_; uint8_t v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; uint8_t v_tag_360_; 
lean_dec_ref(v_driver_284_);
v_baseName_351_ = lean_ctor_get(v_pkg_282_, 1);
lean_inc(v_baseName_351_);
lean_dec_ref(v_pkg_282_);
v___x_352_ = 0;
v___x_353_ = l_Lean_Name_toString(v_baseName_351_, v___x_352_);
v___x_354_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__6));
v___x_355_ = lean_string_append(v___x_353_, v___x_354_);
v___x_356_ = lean_string_append(v___x_355_, v_kind_283_);
v___x_357_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__7));
v___x_358_ = lean_string_append(v___x_356_, v___x_357_);
v___x_359_ = lean_mk_io_user_error(v___x_358_);
v_tag_360_ = 1;
struct lean_results_1 _res = {v___x_359_, v_tag_360_};
return _res;
}
v___jp_290_:
{
lean_object* v_baseName_291_; lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; uint8_t v_tag_302_; 
v_baseName_291_ = lean_ctor_get(v_pkg_282_, 1);
lean_inc(v_baseName_291_);
lean_dec_ref(v_pkg_282_);
v___x_292_ = l_Lean_Name_toString(v_baseName_291_, v___x_289_);
v___x_293_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__0));
v___x_294_ = lean_string_append(v___x_292_, v___x_293_);
v___x_295_ = lean_string_append(v___x_294_, v_kind_283_);
v___x_296_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__1));
v___x_297_ = lean_string_append(v___x_295_, v___x_296_);
v___x_298_ = lean_string_append(v___x_297_, v_driver_284_);
lean_dec_ref(v_driver_284_);
v___x_299_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__2));
v___x_300_ = lean_string_append(v___x_298_, v___x_299_);
v___x_301_ = lean_mk_io_user_error(v___x_300_);
v_tag_302_ = 1;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_resolveDriver___boxed(lean_object* v_pkg_361_, lean_object* v_kind_362_, lean_object* v_driver_363_, lean_object* v_a_364_, lean_object* v_a_365_){
_start:
{
lean_object* v_res_366_; 
{
struct lean_results_1 _res = l_Lake_Package_resolveDriver(v_pkg_361_, v_kind_362_, v_driver_363_, v_a_364_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec(v_a_364_);
lean_dec_ref(v_kind_362_);
return v_res_366_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1(lean_object* v_driver_367_, lean_object* v___x_368_, lean_object* v___x_369_, lean_object* v_inst_370_, lean_object* v_R_371_, lean_object* v_a_372_, lean_object* v_b_373_){
_start:
{
lean_object* v___x_374_; 
v___x_374_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___redArg(v_driver_367_, v___x_368_, v___x_369_, v_a_372_, v_b_373_);
return v___x_374_;
}
}
LEAN_EXPORT lean_object* l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1___boxed(lean_object* v_driver_375_, lean_object* v___x_376_, lean_object* v___x_377_, lean_object* v_inst_378_, lean_object* v_R_379_, lean_object* v_a_380_, lean_object* v_b_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l___private_Init_WFExtrinsicFix_0__WellFounded_opaqueFix_u2082___at___00Lake_Package_resolveDriver_spec__1(v_driver_375_, v___x_376_, v___x_377_, v_inst_378_, v_R_379_, v_a_380_, v_b_381_);
lean_dec_ref(v___x_376_);
return v_res_382_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__0(lean_object* v_keyName_383_, lean_object* v_name_384_, lean_object* v___x_385_, lean_object* v___x_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; 
v___x_394_ = l_Lake_LeanLib_defaultFacet;
v___x_395_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_395_, 0, v_keyName_383_);
lean_ctor_set(v___x_395_, 1, v_name_384_);
v___x_396_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_396_, 0, v___x_395_);
lean_ctor_set(v___x_396_, 1, v___x_385_);
lean_ctor_set(v___x_396_, 2, v___x_386_);
lean_ctor_set(v___x_396_, 3, v___x_394_);
v___x_397_ = lean_apply_7(v___y_387_, v___x_396_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, lean_box(0));
return v___x_397_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__0___boxed(lean_object* v_keyName_398_, lean_object* v_name_399_, lean_object* v___x_400_, lean_object* v___x_401_, lean_object* v___y_402_, lean_object* v___y_403_, lean_object* v___y_404_, lean_object* v___y_405_, lean_object* v___y_406_, lean_object* v___y_407_, lean_object* v___y_408_){
_start:
{
lean_object* v_res_409_; 
v_res_409_ = l_Lake_Package_test___lam__0(v_keyName_398_, v_name_399_, v___x_400_, v___x_401_, v___y_402_, v___y_403_, v___y_404_, v___y_405_, v___y_406_, v___y_407_);
return v_res_409_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__1(lean_object* v_keyName_410_, lean_object* v_name_411_, lean_object* v___x_412_, lean_object* v___x_413_, lean_object* v___y_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_){
_start:
{
lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; 
v___x_421_ = l_Lake_LeanExe_exeFacet;
v___x_422_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_422_, 0, v_keyName_410_);
lean_ctor_set(v___x_422_, 1, v_name_411_);
v___x_423_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_423_, 0, v___x_422_);
lean_ctor_set(v___x_423_, 1, v___x_412_);
lean_ctor_set(v___x_423_, 2, v___x_413_);
lean_ctor_set(v___x_423_, 3, v___x_421_);
v___x_424_ = lean_apply_7(v___y_414_, v___x_423_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_, lean_box(0));
return v___x_424_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_test___lam__1___boxed(lean_object* v_keyName_425_, lean_object* v_name_426_, lean_object* v___x_427_, lean_object* v___x_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v_res_436_; 
v_res_436_ = l_Lake_Package_test___lam__1(v_keyName_425_, v_name_426_, v___x_427_, v___x_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_);
return v_res_436_;
}
}
static lean_object* _init_l_Lake_Package_test___boxed__const__1(void){
_start:
{
uint32_t v___x_443_; lean_object* v___x_444_; 
v___x_443_ = 0;
v___x_444_ = lean_box_uint32(v___x_443_);
return v___x_444_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Package_test(lean_object* v_pkg_445_, lean_object* v_args_446_, lean_object* v_buildConfig_447_, lean_object* v_a_448_){
_start:
{
lean_object* v_config_450_; lean_object* v_testDriver_451_; lean_object* v_testDriverArgs_452_; lean_object* v___x_453_; lean_object* v___y_454_; uint8_t v___y_455_; 
v_config_450_ = lean_ctor_get(v_pkg_445_, 6);
v_testDriver_451_ = lean_ctor_get(v_pkg_445_, 23);
lean_inc_ref(v_testDriver_451_);
v_testDriverArgs_452_ = lean_ctor_get(v_config_450_, 14);
lean_inc_ref(v_testDriverArgs_452_);
v___x_453_ = ((lean_object*)(l_Lake_Package_test___closed__0));
{
struct lean_results_1 _res = l_Lake_Package_resolveDriver(v_pkg_445_, v___x_453_, v_testDriver_451_, v_a_448_);
v___y_454_ = _res.v0;
v___y_455_ = _res.v1;
}
if (v___y_455_ == 0)
{
lean_object* v_fst_456_; lean_object* v_snd_457_; lean_object* v_baseName_458_; lean_object* v_keyName_459_; lean_object* v_scripts_460_; uint8_t v___y_472_; lean_object* v___x_529_; lean_object* v___x_530_; 
v_fst_456_ = lean_ctor_get(v___y_454_, 0);
lean_inc(v_fst_456_);
v_snd_457_ = lean_ctor_get(v___y_454_, 1);
lean_inc_n(v_snd_457_, 2);
lean_dec(v___y_454_);
v_baseName_458_ = lean_ctor_get(v_fst_456_, 1);
v_keyName_459_ = lean_ctor_get(v_fst_456_, 2);
lean_inc(v_keyName_459_);
v_scripts_460_ = lean_ctor_get(v_fst_456_, 19);
v___x_529_ = l_String_toName(v_snd_457_);
v___x_530_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_scripts_460_, v___x_529_);
if (lean_obj_tag(v___x_530_) == 1)
{
lean_object* v_val_531_; lean_object* v___x_532_; lean_object* v___x_533_; 
lean_dec(v___x_529_);
lean_dec(v_keyName_459_);
lean_dec(v_snd_457_);
lean_dec(v_fst_456_);
lean_dec_ref(v_buildConfig_447_);
v_val_531_ = lean_ctor_get(v___x_530_, 0);
lean_inc(v_val_531_);
lean_dec_ref_known(v___x_530_, 1);
v___x_532_ = lean_array_to_list(v_testDriverArgs_452_);
v___x_533_ = l_List_appendTR___redArg(v___x_532_, v_args_446_);
return l_Lake_Script_run(v___x_533_, v_val_531_, v_a_448_);
}
else
{
lean_object* v___x_536_; 
lean_dec(v___x_530_);
v___x_536_ = l_Lake_Package_findTargetDecl_x3f(v___x_529_, v_fst_456_);
lean_dec(v___x_529_);
if (!lean_is_scalar(v___x_536_))
{
lean_object* v_val_537_; lean_object* v_name_538_; lean_object* v_kind_539_; lean_object* v_config_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v_val_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v___x_536_, 1);
v_name_538_ = lean_ctor_get(v_val_537_, 1);
lean_inc(v_name_538_);
v_kind_539_ = lean_ctor_get(v_val_537_, 2);
lean_inc(v_kind_539_);
v_config_540_ = lean_ctor_get(v_val_537_, 3);
lean_inc(v_config_540_);
lean_dec(v_val_537_);
v___x_541_ = l_Lake_LeanExe_keyword;
v___x_542_ = lean_name_eq(v_kind_539_, v___x_541_);
lean_dec(v_kind_539_);
if (v___x_542_ == 0)
{
lean_dec(v_config_540_);
lean_dec(v_name_538_);
goto v___jp_478_;
}
else
{
lean_object* v___x_543_; lean_object* v___f_544_; lean_object* v___y_545_; uint8_t v___y_546_; 
lean_dec(v_snd_457_);
lean_inc(v_name_538_);
v___x_543_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_543_, 0, v_fst_456_);
lean_ctor_set(v___x_543_, 1, v_name_538_);
lean_ctor_set(v___x_543_, 2, v_config_540_);
v___f_544_ = lean_alloc_closure((void*)(l_Lake_Package_test___lam__1___boxed), 11, 4);
lean_closure_set(v___f_544_, 0, v_keyName_459_);
lean_closure_set(v___f_544_, 1, v_name_538_);
lean_closure_set(v___f_544_, 2, v___x_541_);
lean_closure_set(v___f_544_, 3, v___x_543_);
lean_inc(v_a_448_);
{
struct lean_results_1 _res = l_Lake_Workspace_runBuild___redArg(v_a_448_, v___f_544_, v_buildConfig_447_);
v___y_545_ = _res.v0;
v___y_546_ = _res.v1;
}
if (v___y_546_ == 0)
{
lean_object* v___x_547_; lean_object* v___x_548_; 
v___x_547_ = lean_array_mk(v_args_446_);
v___x_548_ = l_Array_append___redArg(v_testDriverArgs_452_, v___x_547_);
lean_dec_ref(v___x_547_);
return l_Lake_env(v___y_545_, v___x_548_, v_a_448_);
}
else
{
uint8_t v_tag_551_; 
lean_dec_ref(v_testDriverArgs_452_);
lean_dec(v_args_446_);
v_tag_551_ = 1;
struct lean_results_1 _res = {v___y_545_, v_tag_551_};
return _res;
}
}
}
else
{
goto v___jp_478_;
}
}
v___jp_461_:
{
uint8_t v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v_tag_470_; 
v___x_462_ = 0;
v___x_463_ = l_Lean_Name_toString(v_baseName_458_, v___x_462_);
v___x_464_ = ((lean_object*)(l_Lake_Package_test___closed__1));
v___x_465_ = lean_string_append(v___x_463_, v___x_464_);
v___x_466_ = lean_string_append(v___x_465_, v_snd_457_);
lean_dec(v_snd_457_);
v___x_467_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__5));
v___x_468_ = lean_string_append(v___x_466_, v___x_467_);
v___x_469_ = lean_mk_io_user_error(v___x_468_);
v_tag_470_ = 1;
struct lean_results_1 _res = {v___x_469_, v_tag_470_};
return _res;
}
v___jp_471_:
{
lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v_tag_477_; 
v___x_473_ = l_Lean_Name_toString(v_baseName_458_, v___y_472_);
v___x_474_ = ((lean_object*)(l_Lake_Package_test___closed__2));
v___x_475_ = lean_string_append(v___x_473_, v___x_474_);
v___x_476_ = lean_mk_io_user_error(v___x_475_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___x_476_, v_tag_477_};
return _res;
}
v___jp_478_:
{
lean_object* v___x_479_; lean_object* v___x_480_; 
lean_inc(v_snd_457_);
v___x_479_ = l_String_toName(v_snd_457_);
v___x_480_ = l_Lake_Package_findTargetDecl_x3f(v___x_479_, v_fst_456_);
lean_dec(v___x_479_);
if (!lean_is_scalar(v___x_480_))
{
lean_object* v_val_481_; lean_object* v_name_482_; lean_object* v_kind_483_; lean_object* v_config_484_; lean_object* v___x_485_; uint8_t v___x_486_; 
v_val_481_ = lean_ctor_get(v___x_480_, 0);
lean_inc(v_val_481_);
lean_dec_ref_known(v___x_480_, 1);
v_name_482_ = lean_ctor_get(v_val_481_, 1);
lean_inc(v_name_482_);
v_kind_483_ = lean_ctor_get(v_val_481_, 2);
lean_inc(v_kind_483_);
v_config_484_ = lean_ctor_get(v_val_481_, 3);
lean_inc(v_config_484_);
lean_dec(v_val_481_);
v___x_485_ = ((lean_object*)(l_Lake_Package_test___closed__4));
v___x_486_ = lean_name_eq(v_kind_483_, v___x_485_);
lean_dec(v_kind_483_);
if (v___x_486_ == 0)
{
lean_inc(v_baseName_458_);
lean_dec(v_config_484_);
lean_dec(v_name_482_);
lean_dec(v_keyName_459_);
lean_dec(v_fst_456_);
lean_dec_ref(v_testDriverArgs_452_);
lean_dec_ref(v_buildConfig_447_);
lean_dec(v_args_446_);
goto v___jp_461_;
}
else
{
lean_object* v___x_487_; lean_object* v___x_488_; uint8_t v___x_489_; 
lean_dec(v_snd_457_);
v___x_487_ = lean_array_get_size(v_testDriverArgs_452_);
lean_dec_ref(v_testDriverArgs_452_);
v___x_488_ = lean_unsigned_to_nat(0u);
v___x_489_ = lean_nat_dec_eq(v___x_487_, v___x_488_);
if (v___x_489_ == 0)
{
lean_inc(v_baseName_458_);
lean_dec(v_config_484_);
lean_dec(v_name_482_);
lean_dec(v_keyName_459_);
lean_dec(v_fst_456_);
lean_dec_ref(v_buildConfig_447_);
lean_dec(v_args_446_);
v___y_472_ = v___x_489_;
goto v___jp_471_;
}
else
{
uint8_t v___x_490_; 
v___x_490_ = l_List_isEmpty___redArg(v_args_446_);
lean_dec(v_args_446_);
if (v___x_490_ == 0)
{
lean_inc(v_baseName_458_);
lean_dec(v_config_484_);
lean_dec(v_name_482_);
lean_dec(v_keyName_459_);
lean_dec(v_fst_456_);
lean_dec_ref(v_buildConfig_447_);
v___y_472_ = v___x_490_;
goto v___jp_471_;
}
else
{
lean_object* v_toLogConfig_491_; uint8_t v_oldMode_492_; uint8_t v_trustHash_493_; uint8_t v_noBuild_494_; uint8_t v_failFast_495_; uint8_t v_verbosity_496_; uint8_t v_showSuccess_497_; lean_object* v_outputsFile_x3f_498_; lean_object* v_outputsIdx_499_; lean_object* v_leanOptOverrides_500_; lean_object* v_macosxDeploymentTarget_x3f_501_; lean_object* v_maxRevs_502_; lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_528_; 
v_toLogConfig_491_ = lean_ctor_get(v_buildConfig_447_, 0);
v_oldMode_492_ = lean_ctor_get_uint8(v_buildConfig_447_, sizeof(void*)*6);
v_trustHash_493_ = lean_ctor_get_uint8(v_buildConfig_447_, sizeof(void*)*6 + 1);
v_noBuild_494_ = lean_ctor_get_uint8(v_buildConfig_447_, sizeof(void*)*6 + 2);
v_failFast_495_ = lean_ctor_get_uint8(v_buildConfig_447_, sizeof(void*)*6 + 3);
v_verbosity_496_ = lean_ctor_get_uint8(v_buildConfig_447_, sizeof(void*)*6 + 4);
v_showSuccess_497_ = lean_ctor_get_uint8(v_buildConfig_447_, sizeof(void*)*6 + 5);
v_outputsFile_x3f_498_ = lean_ctor_get(v_buildConfig_447_, 1);
v_outputsIdx_499_ = lean_ctor_get(v_buildConfig_447_, 2);
v_leanOptOverrides_500_ = lean_ctor_get(v_buildConfig_447_, 3);
v_macosxDeploymentTarget_x3f_501_ = lean_ctor_get(v_buildConfig_447_, 4);
v_maxRevs_502_ = lean_ctor_get(v_buildConfig_447_, 5);
v_isSharedCheck_528_ = !lean_is_exclusive(v_buildConfig_447_);
if (v_isSharedCheck_528_ == 0)
{
v___x_504_ = v_buildConfig_447_;
v_isShared_505_ = v_isSharedCheck_528_;
goto v_resetjp_503_;
}
else
{
lean_inc(v_maxRevs_502_);
lean_inc(v_macosxDeploymentTarget_x3f_501_);
lean_inc(v_leanOptOverrides_500_);
lean_inc(v_outputsIdx_499_);
lean_inc(v_outputsFile_x3f_498_);
lean_inc(v_toLogConfig_491_);
lean_dec(v_buildConfig_447_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_528_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
uint8_t v_failLv_506_; uint8_t v_outLv_507_; uint8_t v_ansiMode_508_; lean_object* v___x_510_; uint8_t v_isShared_511_; uint8_t v_isSharedCheck_526_; 
v_failLv_506_ = lean_ctor_get_uint8(v_toLogConfig_491_, sizeof(void*)*1);
v_outLv_507_ = lean_ctor_get_uint8(v_toLogConfig_491_, sizeof(void*)*1 + 1);
v_ansiMode_508_ = lean_ctor_get_uint8(v_toLogConfig_491_, sizeof(void*)*1 + 2);
v_isSharedCheck_526_ = !lean_is_exclusive(v_toLogConfig_491_);
if (v_isSharedCheck_526_ == 0)
{
lean_object* v_unused_527_; 
v_unused_527_ = lean_ctor_get(v_toLogConfig_491_, 0);
lean_dec(v_unused_527_);
v___x_510_ = v_toLogConfig_491_;
v_isShared_511_ = v_isSharedCheck_526_;
goto v_resetjp_509_;
}
else
{
lean_dec(v_toLogConfig_491_);
v___x_510_ = lean_box(0);
v_isShared_511_ = v_isSharedCheck_526_;
goto v_resetjp_509_;
}
v_resetjp_509_:
{
lean_object* v___x_512_; lean_object* v___f_513_; lean_object* v___x_514_; lean_object* v___x_516_; 
lean_inc(v_name_482_);
v___x_512_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_512_, 0, v_fst_456_);
lean_ctor_set(v___x_512_, 1, v_name_482_);
lean_ctor_set(v___x_512_, 2, v_config_484_);
v___f_513_ = lean_alloc_closure((void*)(l_Lake_Package_test___lam__0___boxed), 11, 4);
lean_closure_set(v___f_513_, 0, v_keyName_459_);
lean_closure_set(v___f_513_, 1, v_name_482_);
lean_closure_set(v___f_513_, 2, v___x_485_);
lean_closure_set(v___f_513_, 3, v___x_512_);
v___x_514_ = lean_box(0);
if (v_isShared_511_ == 0)
{
lean_ctor_set(v___x_510_, 0, v___x_514_);
v___x_516_ = v___x_510_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_525_; 
v_reuseFailAlloc_525_ = lean_alloc_ctor(0, 1, 3);
lean_ctor_set(v_reuseFailAlloc_525_, 0, v___x_514_);
lean_ctor_set_uint8(v_reuseFailAlloc_525_, sizeof(void*)*1, v_failLv_506_);
lean_ctor_set_uint8(v_reuseFailAlloc_525_, sizeof(void*)*1 + 1, v_outLv_507_);
lean_ctor_set_uint8(v_reuseFailAlloc_525_, sizeof(void*)*1 + 2, v_ansiMode_508_);
v___x_516_ = v_reuseFailAlloc_525_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
lean_object* v___x_518_; 
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 0, v___x_516_);
v___x_518_ = v___x_504_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_524_; 
v_reuseFailAlloc_524_ = lean_alloc_ctor(0, 6, 6);
lean_ctor_set(v_reuseFailAlloc_524_, 0, v___x_516_);
lean_ctor_set(v_reuseFailAlloc_524_, 1, v_outputsFile_x3f_498_);
lean_ctor_set(v_reuseFailAlloc_524_, 2, v_outputsIdx_499_);
lean_ctor_set(v_reuseFailAlloc_524_, 3, v_leanOptOverrides_500_);
lean_ctor_set(v_reuseFailAlloc_524_, 4, v_macosxDeploymentTarget_x3f_501_);
lean_ctor_set(v_reuseFailAlloc_524_, 5, v_maxRevs_502_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*6, v_oldMode_492_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*6 + 1, v_trustHash_493_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*6 + 2, v_noBuild_494_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*6 + 3, v_failFast_495_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*6 + 4, v_verbosity_496_);
lean_ctor_set_uint8(v_reuseFailAlloc_524_, sizeof(void*)*6 + 5, v_showSuccess_497_);
v___x_518_ = v_reuseFailAlloc_524_;
goto v_reusejp_517_;
}
v_reusejp_517_:
{
lean_object* v___y_519_; uint8_t v___y_520_; 
lean_inc(v_a_448_);
{
struct lean_results_1 _res = l_Lake_Workspace_runBuild___redArg(v_a_448_, v___f_513_, v___x_518_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
uint8_t v_tag_521_; lean_object* v___x_522_; 
lean_dec(v___y_519_);
v_tag_521_ = 0;
v___x_522_ = l_Lake_Package_test___boxed__const__1;
struct lean_results_1 _res = {v___x_522_, v_tag_521_};
return _res;
}
else
{
uint8_t v_tag_523_; 
v_tag_523_ = 1;
struct lean_results_1 _res = {v___y_519_, v_tag_523_};
return _res;
}
}
}
}
}
}
}
}
}
else
{
lean_inc(v_baseName_458_);
lean_dec(v_keyName_459_);
lean_dec(v_fst_456_);
lean_dec_ref(v_testDriverArgs_452_);
lean_dec_ref(v_buildConfig_447_);
lean_dec(v_args_446_);
goto v___jp_461_;
}
}
}
else
{
uint8_t v_tag_552_; 
lean_dec_ref(v_testDriverArgs_452_);
lean_dec_ref(v_buildConfig_447_);
lean_dec(v_args_446_);
v_tag_552_ = 1;
struct lean_results_1 _res = {v___y_454_, v_tag_552_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_test___boxed(lean_object* v_pkg_553_, lean_object* v_args_554_, lean_object* v_buildConfig_555_, lean_object* v_a_556_, lean_object* v_a_557_){
_start:
{
lean_object* v_res_558_; 
{
struct lean_results_1 _res = l_Lake_Package_test(v_pkg_553_, v_args_554_, v_buildConfig_555_, v_a_556_);
v_res_558_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_558_, 0, _res.v0);
}
lean_dec(v_a_556_);
return v_res_558_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Package_lint(lean_object* v_pkg_561_, lean_object* v_args_562_, lean_object* v_buildConfig_563_, lean_object* v_a_564_){
_start:
{
lean_object* v_config_566_; lean_object* v_lintDriver_567_; lean_object* v_lintDriverArgs_568_; lean_object* v___x_569_; lean_object* v___y_570_; uint8_t v___y_571_; 
v_config_566_ = lean_ctor_get(v_pkg_561_, 6);
v_lintDriver_567_ = lean_ctor_get(v_pkg_561_, 24);
lean_inc_ref(v_lintDriver_567_);
v_lintDriverArgs_568_ = lean_ctor_get(v_config_566_, 16);
lean_inc_ref(v_lintDriverArgs_568_);
v___x_569_ = ((lean_object*)(l_Lake_Package_lint___closed__0));
{
struct lean_results_1 _res = l_Lake_Package_resolveDriver(v_pkg_561_, v___x_569_, v_lintDriver_567_, v_a_564_);
v___y_570_ = _res.v0;
v___y_571_ = _res.v1;
}
if (v___y_571_ == 0)
{
lean_object* v_fst_572_; lean_object* v_snd_573_; lean_object* v_baseName_574_; lean_object* v_keyName_575_; lean_object* v_scripts_576_; lean_object* v___x_587_; lean_object* v___x_588_; 
v_fst_572_ = lean_ctor_get(v___y_570_, 0);
lean_inc(v_fst_572_);
v_snd_573_ = lean_ctor_get(v___y_570_, 1);
lean_inc_n(v_snd_573_, 2);
lean_dec(v___y_570_);
v_baseName_574_ = lean_ctor_get(v_fst_572_, 1);
v_keyName_575_ = lean_ctor_get(v_fst_572_, 2);
lean_inc(v_keyName_575_);
v_scripts_576_ = lean_ctor_get(v_fst_572_, 19);
v___x_587_ = l_String_toName(v_snd_573_);
v___x_588_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_scripts_576_, v___x_587_);
if (lean_obj_tag(v___x_588_) == 1)
{
lean_object* v_val_589_; lean_object* v___x_590_; lean_object* v___x_591_; 
lean_dec(v___x_587_);
lean_dec(v_keyName_575_);
lean_dec(v_snd_573_);
lean_dec(v_fst_572_);
lean_dec_ref(v_buildConfig_563_);
v_val_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_val_589_);
lean_dec_ref_known(v___x_588_, 1);
v___x_590_ = lean_array_to_list(v_lintDriverArgs_568_);
v___x_591_ = l_List_appendTR___redArg(v___x_590_, v_args_562_);
return l_Lake_Script_run(v___x_591_, v_val_589_, v_a_564_);
}
else
{
lean_object* v___x_594_; 
lean_dec(v___x_588_);
v___x_594_ = l_Lake_Package_findTargetDecl_x3f(v___x_587_, v_fst_572_);
lean_dec(v___x_587_);
if (!lean_is_scalar(v___x_594_))
{
lean_object* v_val_595_; lean_object* v_name_596_; lean_object* v_kind_597_; lean_object* v_config_598_; lean_object* v___x_599_; uint8_t v___x_600_; 
v_val_595_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_val_595_);
lean_dec_ref_known(v___x_594_, 1);
v_name_596_ = lean_ctor_get(v_val_595_, 1);
lean_inc(v_name_596_);
v_kind_597_ = lean_ctor_get(v_val_595_, 2);
lean_inc(v_kind_597_);
v_config_598_ = lean_ctor_get(v_val_595_, 3);
lean_inc(v_config_598_);
lean_dec(v_val_595_);
v___x_599_ = l_Lake_LeanExe_keyword;
v___x_600_ = lean_name_eq(v_kind_597_, v___x_599_);
lean_dec(v_kind_597_);
if (v___x_600_ == 0)
{
lean_inc(v_baseName_574_);
lean_dec(v_config_598_);
lean_dec(v_name_596_);
lean_dec(v_keyName_575_);
lean_dec(v_fst_572_);
lean_dec_ref(v_lintDriverArgs_568_);
lean_dec_ref(v_buildConfig_563_);
lean_dec(v_args_562_);
goto v___jp_577_;
}
else
{
lean_object* v___x_601_; lean_object* v___f_602_; lean_object* v___y_603_; uint8_t v___y_604_; 
lean_dec(v_snd_573_);
lean_inc(v_name_596_);
v___x_601_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_601_, 0, v_fst_572_);
lean_ctor_set(v___x_601_, 1, v_name_596_);
lean_ctor_set(v___x_601_, 2, v_config_598_);
v___f_602_ = lean_alloc_closure((void*)(l_Lake_Package_test___lam__1___boxed), 11, 4);
lean_closure_set(v___f_602_, 0, v_keyName_575_);
lean_closure_set(v___f_602_, 1, v_name_596_);
lean_closure_set(v___f_602_, 2, v___x_599_);
lean_closure_set(v___f_602_, 3, v___x_601_);
lean_inc(v_a_564_);
{
struct lean_results_1 _res = l_Lake_Workspace_runBuild___redArg(v_a_564_, v___f_602_, v_buildConfig_563_);
v___y_603_ = _res.v0;
v___y_604_ = _res.v1;
}
if (v___y_604_ == 0)
{
lean_object* v___x_605_; lean_object* v___x_606_; 
v___x_605_ = lean_array_mk(v_args_562_);
v___x_606_ = l_Array_append___redArg(v_lintDriverArgs_568_, v___x_605_);
lean_dec_ref(v___x_605_);
return l_Lake_env(v___y_603_, v___x_606_, v_a_564_);
}
else
{
uint8_t v_tag_609_; 
lean_dec_ref(v_lintDriverArgs_568_);
lean_dec(v_args_562_);
v_tag_609_ = 1;
struct lean_results_1 _res = {v___y_603_, v_tag_609_};
return _res;
}
}
}
else
{
lean_inc(v_baseName_574_);
lean_dec(v_keyName_575_);
lean_dec(v_fst_572_);
lean_dec_ref(v_lintDriverArgs_568_);
lean_dec_ref(v_buildConfig_563_);
lean_dec(v_args_562_);
goto v___jp_577_;
}
}
v___jp_577_:
{
uint8_t v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; uint8_t v_tag_586_; 
v___x_578_ = 0;
v___x_579_ = l_Lean_Name_toString(v_baseName_574_, v___x_578_);
v___x_580_ = ((lean_object*)(l_Lake_Package_lint___closed__1));
v___x_581_ = lean_string_append(v___x_579_, v___x_580_);
v___x_582_ = lean_string_append(v___x_581_, v_snd_573_);
lean_dec(v_snd_573_);
v___x_583_ = ((lean_object*)(l_Lake_Package_resolveDriver___closed__5));
v___x_584_ = lean_string_append(v___x_582_, v___x_583_);
v___x_585_ = lean_mk_io_user_error(v___x_584_);
v_tag_586_ = 1;
struct lean_results_1 _res = {v___x_585_, v_tag_586_};
return _res;
}
}
else
{
uint8_t v_tag_610_; 
lean_dec_ref(v_lintDriverArgs_568_);
lean_dec_ref(v_buildConfig_563_);
lean_dec(v_args_562_);
v_tag_610_ = 1;
struct lean_results_1 _res = {v___y_570_, v_tag_610_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_lint___boxed(lean_object* v_pkg_611_, lean_object* v_args_612_, lean_object* v_buildConfig_613_, lean_object* v_a_614_, lean_object* v_a_615_){
_start:
{
lean_object* v_res_616_; 
{
struct lean_results_1 _res = l_Lake_Package_lint(v_pkg_611_, v_args_612_, v_buildConfig_613_, v_a_614_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
lean_dec(v_a_614_);
return v_res_616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_Workspace_evalLeanFile(lean_object* v_ws_617_, lean_object* v_leanFile_618_, lean_object* v_moreArgs_619_, lean_object* v_buildConfig_620_){
_start:
{
lean_object* v___x_622_; lean_object* v___y_623_; uint8_t v___y_624_; 
v___x_622_ = lean_alloc_closure((void*)(l_Lake_prepareLeanCommand___boxed), 9, 2);
lean_closure_set(v___x_622_, 0, v_leanFile_618_);
lean_closure_set(v___x_622_, 1, v_moreArgs_619_);
{
struct lean_results_1 _res = l_Lake_Workspace_runBuild___redArg(v_ws_617_, v___x_622_, v_buildConfig_620_);
v___y_623_ = _res.v0;
v___y_624_ = _res.v1;
}
if (v___y_624_ == 0)
{
lean_object* v___x_625_; 
lean_inc(v___y_623_);
v___x_625_ = lean_io_process_spawn(v___y_623_);
if (lean_ptr_tag(v___x_625_) == 0)
{
lean_object* v_a_626_; lean_object* v_toStdioConfig_627_; lean_object* v___y_628_; uint8_t v___y_629_; 
v_a_626_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_a_626_);
lean_dec_ref_known(v___x_625_, 1);
v_toStdioConfig_627_ = lean_ctor_get(v___y_623_, 0);
lean_inc_ref(v_toStdioConfig_627_);
lean_dec(v___y_623_);
{
struct lean_results_1 _res = l_IO_Process_Child_wait(v_toStdioConfig_627_, v_a_626_);
v___y_628_ = _res.v0;
v___y_629_ = _res.v1;
}
lean_dec(v_a_626_);
lean_dec_ref(v_toStdioConfig_627_);
struct lean_results_1 _res = {v___y_628_, v___y_629_};
return _res;
}
else
{
lean_object* v_a_630_; uint8_t v_tag_631_; 
lean_dec(v___y_623_);
v_a_630_ = lean_ctor_get(v___x_625_, 0);
lean_inc(v_a_630_);
lean_dec_ref_known(v___x_625_, 1);
v_tag_631_ = 1;
struct lean_results_1 _res = {v_a_630_, v_tag_631_};
return _res;
}
}
else
{
uint8_t v_tag_632_; 
v_tag_632_ = 1;
struct lean_results_1 _res = {v___y_623_, v_tag_632_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Workspace_evalLeanFile___boxed(lean_object* v_ws_633_, lean_object* v_leanFile_634_, lean_object* v_moreArgs_635_, lean_object* v_buildConfig_636_, lean_object* v_a_637_){
_start:
{
lean_object* v_res_638_; 
{
struct lean_results_1 _res = l_Lake_Workspace_evalLeanFile(v_ws_633_, v_leanFile_634_, v_moreArgs_635_, v_buildConfig_636_);
v_res_638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_638_, 0, _res.v0);
}
return v_res_638_;
}
}
lean_object* runtime_initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Run(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Actions(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Targets(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Module(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Proc(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_CLI_Actions(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Run(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Targets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_Package_test___boxed__const__1 = _init_l_Lake_Package_test___boxed__const__1();
lean_mark_persistent(l_Lake_Package_test___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_CLI_Actions(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_Workspace(uint8_t builtin);
lean_object* initialize_Lake_Build_Run(uint8_t builtin);
lean_object* initialize_Lake_Build_Actions(uint8_t builtin);
lean_object* initialize_Lake_Build_Targets(uint8_t builtin);
lean_object* initialize_Lake_Build_Module(uint8_t builtin);
lean_object* initialize_Lake_Util_Proc(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_CLI_Actions(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_Workspace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Run(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Targets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_CLI_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_CLI_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_CLI_Actions(builtin);
}
#ifdef __cplusplus
}
#endif
