// Lean compiler output
// Module: Lake.Build.Actions
// Imports: public import Lake.Util.Log import Lake.Util.Proc import Lake.Util.FilePath import Lake.Util.IO import Lake.Util.Url import Init.Data.String.Search import Init.Data.String.TakeDrop import Init.System.Platform import Lean.CoreM import Lean.Compiler.Options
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
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Json_parse(lean_object*);
struct lean_results_1 l_Lean_instFromJsonSerialMessage_fromJson(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lake_mkRelPathString(lean_object*);
lean_object* l_Lake_LogEntry_ofSerialMessage(lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_String_Slice_subslice_x21(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_io_prim_handle_put_str(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_array_get_size(lean_object*);
struct lean_results_1 l_Lake_createParentDirs(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lake_proc(lean_object*, uint8_t, lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_array_size(lean_object*);
extern uint8_t l_System_Platform_isOSX;
lean_object* l_Lean_instToJsonModuleSetup_toJson(lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
struct lean_results_1 l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* l_System_SearchPath_toString(lean_object*);
lean_object* l_Lake_mkCmdLog(lean_object*);
struct lean_results_1 l_IO_Process_output(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lake_removeFileIfExists(lean_object*);
lean_object* lean_io_getenv(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
struct lean_results_1 l_IO_FS_createDirAll(lean_object*);
static const lean_ctor_object l_Lake_compileLeanIR___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_compileLeanIR___closed__0 = (const lean_object*)&l_Lake_compileLeanIR___closed__0_value;
static const lean_string_object l_Lake_compileLeanIR___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LEAN_PATH"};
static const lean_object* l_Lake_compileLeanIR___closed__1 = (const lean_object*)&l_Lake_compileLeanIR___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_compileLeanIR(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileLeanIR___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___closed__0 = (const lean_object*)&l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg();
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___boxed(lean_object*);
static lean_once_cell_t l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0;
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_compileLeanModule___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "Lean exited with code "};
static const lean_object* l_Lake_compileLeanModule___lam__0___closed__0 = (const lean_object*)&l_Lake_compileLeanModule___lam__0___closed__0_value;
static const lean_string_object l_Lake_compileLeanModule___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stderr:\n"};
static const lean_object* l_Lake_compileLeanModule___lam__0___closed__1 = (const lean_object*)&l_Lake_compileLeanModule___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___lam__0(uint32_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__0_value;
static const lean_string_object l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "stdout:\n"};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_compileLeanModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "--setup"};
static const lean_object* l_Lake_compileLeanModule___closed__0 = (const lean_object*)&l_Lake_compileLeanModule___closed__0_value;
static lean_once_cell_t l_Lake_compileLeanModule___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileLeanModule___closed__1;
static const lean_string_object l_Lake_compileLeanModule___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--json"};
static const lean_object* l_Lake_compileLeanModule___closed__2 = (const lean_object*)&l_Lake_compileLeanModule___closed__2_value;
static const lean_string_object l_Lake_compileLeanModule___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lake_compileLeanModule___closed__3 = (const lean_object*)&l_Lake_compileLeanModule___closed__3_value;
static const lean_string_object l_Lake_compileLeanModule___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "failed to execute '"};
static const lean_object* l_Lake_compileLeanModule___closed__4 = (const lean_object*)&l_Lake_compileLeanModule___closed__4_value;
static const lean_string_object l_Lake_compileLeanModule___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "': "};
static const lean_object* l_Lake_compileLeanModule___closed__5 = (const lean_object*)&l_Lake_compileLeanModule___closed__5_value;
static const lean_string_object l_Lake_compileLeanModule___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-b"};
static const lean_object* l_Lake_compileLeanModule___closed__6 = (const lean_object*)&l_Lake_compileLeanModule___closed__6_value;
static lean_once_cell_t l_Lake_compileLeanModule___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileLeanModule___closed__7;
static const lean_string_object l_Lake_compileLeanModule___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-c"};
static const lean_object* l_Lake_compileLeanModule___closed__8 = (const lean_object*)&l_Lake_compileLeanModule___closed__8_value;
static lean_once_cell_t l_Lake_compileLeanModule___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileLeanModule___closed__9;
static const lean_string_object l_Lake_compileLeanModule___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-i"};
static const lean_object* l_Lake_compileLeanModule___closed__10 = (const lean_object*)&l_Lake_compileLeanModule___closed__10_value;
static lean_once_cell_t l_Lake_compileLeanModule___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileLeanModule___closed__11;
static const lean_string_object l_Lake_compileLeanModule___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-o"};
static const lean_object* l_Lake_compileLeanModule___closed__12 = (const lean_object*)&l_Lake_compileLeanModule___closed__12_value;
static lean_once_cell_t l_Lake_compileLeanModule___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileLeanModule___closed__13;
LEAN_EXPORT lean_object* l_Lake_compileLeanModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_compileO___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileO___closed__0;
static lean_once_cell_t l_Lake_compileO___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileO___closed__1;
static const lean_array_object l_Lake_compileO___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_compileO___closed__2 = (const lean_object*)&l_Lake_compileO___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_compileO(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileO___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "\"\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_mkArgs___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rsp"};
static const lean_object* l_Lake_mkArgs___closed__0 = (const lean_object*)&l_Lake_mkArgs___closed__0_value;
static const lean_string_object l_Lake_mkArgs___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l_Lake_mkArgs___closed__1 = (const lean_object*)&l_Lake_mkArgs___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_mkArgs(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_mkArgs___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_compileStaticLib___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rcs"};
static const lean_object* l_Lake_compileStaticLib___closed__0 = (const lean_object*)&l_Lake_compileStaticLib___closed__0_value;
static const lean_array_object l_Lake_compileStaticLib___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lake_compileStaticLib___closed__0_value)}};
static const lean_object* l_Lake_compileStaticLib___closed__1 = (const lean_object*)&l_Lake_compileStaticLib___closed__1_value;
static const lean_string_object l_Lake_compileStaticLib___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "--thin"};
static const lean_object* l_Lake_compileStaticLib___closed__2 = (const lean_object*)&l_Lake_compileStaticLib___closed__2_value;
static lean_once_cell_t l_Lake_compileStaticLib___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileStaticLib___closed__3;
LEAN_EXPORT lean_object* l_Lake_compileStaticLib(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileStaticLib___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_compileSharedLib___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "-shared"};
static const lean_object* l_Lake_compileSharedLib___closed__0 = (const lean_object*)&l_Lake_compileSharedLib___closed__0_value;
static lean_once_cell_t l_Lake_compileSharedLib___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileSharedLib___closed__1;
static lean_once_cell_t l_Lake_compileSharedLib___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_compileSharedLib___closed__2;
static const lean_string_object l_Lake_compileSharedLib___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "MACOSX_DEPLOYMENT_TARGET"};
static const lean_object* l_Lake_compileSharedLib___closed__3 = (const lean_object*)&l_Lake_compileSharedLib___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_compileSharedLib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileSharedLib___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileExe(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileExe___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-H"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_download___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "CURL"};
static const lean_object* l_Lake_download___closed__0 = (const lean_object*)&l_Lake_download___closed__0_value;
static const lean_string_object l_Lake_download___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "curl"};
static const lean_object* l_Lake_download___closed__1 = (const lean_object*)&l_Lake_download___closed__1_value;
static const lean_string_object l_Lake_download___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-s"};
static const lean_object* l_Lake_download___closed__2 = (const lean_object*)&l_Lake_download___closed__2_value;
static const lean_string_object l_Lake_download___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-S"};
static const lean_object* l_Lake_download___closed__3 = (const lean_object*)&l_Lake_download___closed__3_value;
static const lean_string_object l_Lake_download___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-f"};
static const lean_object* l_Lake_download___closed__4 = (const lean_object*)&l_Lake_download___closed__4_value;
static const lean_string_object l_Lake_download___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-L"};
static const lean_object* l_Lake_download___closed__5 = (const lean_object*)&l_Lake_download___closed__5_value;
static lean_once_cell_t l_Lake_download___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_download___closed__6;
static lean_once_cell_t l_Lake_download___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_download___closed__7;
static lean_once_cell_t l_Lake_download___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_download___closed__8;
static lean_once_cell_t l_Lake_download___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_download___closed__9;
LEAN_EXPORT lean_object* l_Lake_download(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_download___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_untar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "tar"};
static const lean_object* l_Lake_untar___closed__0 = (const lean_object*)&l_Lake_untar___closed__0_value;
static const lean_string_object l_Lake_untar___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-C"};
static const lean_object* l_Lake_untar___closed__1 = (const lean_object*)&l_Lake_untar___closed__1_value;
static const lean_string_object l_Lake_untar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "-xvv"};
static const lean_object* l_Lake_untar___closed__2 = (const lean_object*)&l_Lake_untar___closed__2_value;
static const lean_string_object l_Lake_untar___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "-xvvz"};
static const lean_object* l_Lake_untar___closed__3 = (const lean_object*)&l_Lake_untar___closed__3_value;
LEAN_EXPORT lean_object* l_Lake_untar(lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_untar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "--exclude="};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_tar___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_tar___closed__0 = (const lean_object*)&l_Lake_tar___closed__0_value;
static lean_once_cell_t l_Lake_tar___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_tar___closed__1;
static const lean_string_object l_Lake_tar___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "COPYFILE_DISABLE"};
static const lean_object* l_Lake_tar___closed__2 = (const lean_object*)&l_Lake_tar___closed__2_value;
static const lean_string_object l_Lake_tar___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lake_tar___closed__3 = (const lean_object*)&l_Lake_tar___closed__3_value;
static const lean_ctor_object l_Lake_tar___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lake_tar___closed__3_value)}};
static const lean_object* l_Lake_tar___closed__4 = (const lean_object*)&l_Lake_tar___closed__4_value;
static const lean_ctor_object l_Lake_tar___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_tar___closed__2_value),((lean_object*)&l_Lake_tar___closed__4_value)}};
static const lean_object* l_Lake_tar___closed__5 = (const lean_object*)&l_Lake_tar___closed__5_value;
static const lean_array_object l_Lake_tar___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lake_tar___closed__5_value)}};
static const lean_object* l_Lake_tar___closed__6 = (const lean_object*)&l_Lake_tar___closed__6_value;
static const lean_string_object l_Lake_tar___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "-cvv"};
static const lean_object* l_Lake_tar___closed__7 = (const lean_object*)&l_Lake_tar___closed__7_value;
static const lean_array_object l_Lake_tar___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lake_tar___closed__7_value)}};
static const lean_object* l_Lake_tar___closed__8 = (const lean_object*)&l_Lake_tar___closed__8_value;
static const lean_string_object l_Lake_tar___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-z"};
static const lean_object* l_Lake_tar___closed__9 = (const lean_object*)&l_Lake_tar___closed__9_value;
static lean_once_cell_t l_Lake_tar___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_tar___closed__10;
LEAN_EXPORT lean_object* l_Lake_tar(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_tar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_compileLeanIR(lean_object* v_setupFile_4_, lean_object* v_irFile_5_, lean_object* v_cFile_6_, lean_object* v_leanPath_7_, lean_object* v_leanir_8_, lean_object* v_a_9_){
_start:
{
lean_object* v___y_11_; uint8_t v___y_12_; 
lean_inc_ref(v_irFile_5_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_irFile_5_);
v___y_11_ = _res.v0;
v___y_12_ = _res.v1;
}
if (v___y_12_ == 0)
{
lean_object* v___y_13_; uint8_t v___y_14_; 
lean_dec(v___y_11_);
lean_inc_ref(v_cFile_6_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_cFile_6_);
v___y_13_ = _res.v0;
v___y_14_ = _res.v1;
}
if (v___y_14_ == 0)
{
lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; lean_object* v___x_28_; uint8_t v___x_29_; uint8_t v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
lean_dec(v___y_13_);
v___x_15_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_16_ = lean_unsigned_to_nat(3u);
v___x_17_ = lean_mk_empty_array_with_capacity(v___x_16_);
v___x_18_ = lean_array_push(v___x_17_, v_setupFile_4_);
v___x_19_ = lean_array_push(v___x_18_, v_irFile_5_);
v___x_20_ = lean_array_push(v___x_19_, v_cFile_6_);
v___x_21_ = lean_box(0);
v___x_22_ = ((lean_object*)(l_Lake_compileLeanIR___closed__1));
v___x_23_ = l_System_SearchPath_toString(v_leanPath_7_);
v___x_24_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_24_, 0, v___x_23_);
v___x_25_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_25_, 0, v___x_22_);
lean_ctor_set(v___x_25_, 1, v___x_24_);
v___x_26_ = lean_unsigned_to_nat(1u);
v___x_27_ = lean_mk_empty_array_with_capacity(v___x_26_);
v___x_28_ = lean_array_push(v___x_27_, v___x_25_);
v___x_29_ = 1;
v___x_30_ = 0;
v___x_31_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_31_, 0, v___x_15_);
lean_ctor_set(v___x_31_, 1, v_leanir_8_);
lean_ctor_set(v___x_31_, 2, v___x_20_);
lean_ctor_set(v___x_31_, 3, v___x_21_);
lean_ctor_set(v___x_31_, 4, v___x_28_);
lean_ctor_set_uint8(v___x_31_, sizeof(void*)*5, v___x_29_);
lean_ctor_set_uint8(v___x_31_, sizeof(void*)*5 + 1, v___x_30_);
v___x_32_ = l_Lake_proc(v___x_31_, v___x_30_, v___x_21_, v_a_9_);
return v___x_32_;
}
else
{
lean_object* v___x_33_; uint8_t v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v___x_38_; 
lean_dec_ref(v_leanir_8_);
lean_dec(v_leanPath_7_);
lean_dec_ref(v_cFile_6_);
lean_dec_ref(v_irFile_5_);
lean_dec_ref(v_setupFile_4_);
v___x_33_ = lean_io_error_to_string(v___y_13_);
v___x_34_ = 3;
v___x_35_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_35_, 0, v___x_33_);
lean_ctor_set_uint8(v___x_35_, sizeof(void*)*1, v___x_34_);
v___x_36_ = lean_array_get_size(v_a_9_);
v___x_37_ = lean_array_push(v_a_9_, v___x_35_);
v___x_38_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_38_, 0, v___x_36_);
lean_ctor_set(v___x_38_, 1, v___x_37_);
return v___x_38_;
}
}
else
{
lean_object* v___x_39_; uint8_t v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
lean_dec_ref(v_leanir_8_);
lean_dec(v_leanPath_7_);
lean_dec_ref(v_cFile_6_);
lean_dec_ref(v_irFile_5_);
lean_dec_ref(v_setupFile_4_);
v___x_39_ = lean_io_error_to_string(v___y_11_);
v___x_40_ = 3;
v___x_41_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_41_, 0, v___x_39_);
lean_ctor_set_uint8(v___x_41_, sizeof(void*)*1, v___x_40_);
v___x_42_ = lean_array_get_size(v_a_9_);
v___x_43_ = lean_array_push(v_a_9_, v___x_41_);
v___x_44_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_44_, 0, v___x_42_);
lean_ctor_set(v___x_44_, 1, v___x_43_);
return v___x_44_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanIR___boxed(lean_object* v_setupFile_45_, lean_object* v_irFile_46_, lean_object* v_cFile_47_, lean_object* v_leanPath_48_, lean_object* v_leanir_49_, lean_object* v_a_50_, lean_object* v_a_51_){
_start:
{
lean_object* v_res_52_; 
v_res_52_ = l_Lake_compileLeanIR(v_setupFile_45_, v_irFile_46_, v_cFile_47_, v_leanPath_48_, v_leanir_49_, v_a_50_);
return v_res_52_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg(){
_start:
{
lean_object* v___x_56_; 
v___x_56_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___closed__0));
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___boxed(lean_object* v___dummy_57_){
_start:
{
lean_object* v_res_58_; 
v_res_58_ = l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg();
return v_res_58_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0(void){
_start:
{
lean_object* v___x_59_; 
v___x_59_ = l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg();
return v___x_59_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1(lean_object* v_s_60_){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___boxed(lean_object* v_s_62_){
_start:
{
lean_object* v_res_63_; 
v_res_63_ = l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1(v_s_62_);
lean_dec_ref(v_s_62_);
return v_res_63_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(lean_object* v_opts_64_, lean_object* v_opt_65_){
_start:
{
lean_object* v_name_66_; lean_object* v_defValue_67_; lean_object* v_map_68_; lean_object* v___x_69_; 
v_name_66_ = lean_ctor_get(v_opt_65_, 0);
v_defValue_67_ = lean_ctor_get(v_opt_65_, 1);
v_map_68_ = lean_ctor_get(v_opts_64_, 0);
v___x_69_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_68_, v_name_66_);
if (!lean_is_scalar(v___x_69_))
{
lean_object* v_val_71_; 
v_val_71_ = lean_ctor_get(v___x_69_, 0);
lean_inc(v_val_71_);
lean_dec_ref_known(v___x_69_, 1);
if (lean_obj_tag(v_val_71_) == 1)
{
uint8_t v_v_72_; 
v_v_72_ = lean_ctor_get_uint8(v_val_71_, 0);
lean_dec_ref_known(v_val_71_, 0);
return v_v_72_;
}
else
{
uint8_t v___x_73_; 
lean_dec(v_val_71_);
v___x_73_ = lean_unbox(v_defValue_67_);
return v___x_73_;
}
}
else
{
uint8_t v___x_70_; 
v___x_70_ = lean_unbox(v_defValue_67_);
return v___x_70_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3___boxed(lean_object* v_opts_74_, lean_object* v_opt_75_){
_start:
{
uint8_t v_res_76_; lean_object* v_r_77_; 
v_res_76_ = l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(v_opts_74_, v_opt_75_);
lean_dec_ref(v_opt_75_);
lean_dec_ref(v_opts_74_);
v_r_77_ = lean_box(v_res_76_);
return v_r_77_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(lean_object* v_as_78_, size_t v_i_79_, size_t v_stop_80_){
_start:
{
uint8_t v___x_81_; 
v___x_81_ = lean_usize_dec_eq(v_i_79_, v_stop_80_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; uint8_t v_level_83_; 
v___x_82_ = lean_array_uget_borrowed(v_as_78_, v_i_79_);
v_level_83_ = lean_ctor_get_uint8(v___x_82_, sizeof(void*)*1);
if (v_level_83_ == 3)
{
uint8_t v___x_84_; 
v___x_84_ = 1;
return v___x_84_;
}
else
{
size_t v___x_85_; size_t v___x_86_; 
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_add(v_i_79_, v___x_85_);
v_i_79_ = v___x_86_;
goto _start;
}
}
else
{
uint8_t v___x_88_; 
v___x_88_ = 0;
return v___x_88_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0___boxed(lean_object* v_as_89_, lean_object* v_i_90_, lean_object* v_stop_91_){
_start:
{
size_t v_i_boxed_92_; size_t v_stop_boxed_93_; uint8_t v_res_94_; lean_object* v_r_95_; 
v_i_boxed_92_ = lean_unbox_usize(v_i_90_);
lean_dec(v_i_90_);
v_stop_boxed_93_ = lean_unbox_usize(v_stop_91_);
lean_dec(v_stop_91_);
v_res_94_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(v_as_89_, v_i_boxed_92_, v_stop_boxed_93_);
lean_dec_ref(v_as_89_);
v_r_95_ = lean_box(v_res_94_);
return v_r_95_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___lam__0(uint32_t v_exitCode_98_, lean_object* v___x_99_, lean_object* v_stderr_100_, lean_object* v_____r_101_, lean_object* v___y_102_){
_start:
{
uint32_t v___y_105_; lean_object* v___y_106_; uint32_t v___y_117_; uint8_t v___y_118_; lean_object* v___y_119_; lean_object* v___y_125_; uint8_t v___y_126_; lean_object* v___y_132_; lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_141_ = lean_string_utf8_byte_size(v_stderr_100_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_nat_dec_eq(v___x_141_, v___x_142_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; uint8_t v___x_149_; lean_object* v___x_150_; lean_object* v___x_151_; 
v___x_144_ = ((lean_object*)(l_Lake_compileLeanModule___lam__0___closed__1));
v___x_145_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_145_, 0, v_stderr_100_);
lean_ctor_set(v___x_145_, 1, v___x_142_);
lean_ctor_set(v___x_145_, 2, v___x_141_);
v___x_146_ = l_String_Slice_trimAscii(v___x_145_);
v___x_147_ = l_String_Slice_toString(v___x_146_);
lean_dec_ref(v___x_146_);
v___x_148_ = lean_string_append(v___x_144_, v___x_147_);
lean_dec_ref(v___x_147_);
v___x_149_ = 1;
v___x_150_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_150_, 0, v___x_148_);
lean_ctor_set_uint8(v___x_150_, sizeof(void*)*1, v___x_149_);
v___x_151_ = lean_array_push(v___y_102_, v___x_150_);
v___y_132_ = v___x_151_;
goto v___jp_131_;
}
else
{
lean_dec_ref(v_stderr_100_);
v___y_132_ = v___y_102_;
goto v___jp_131_;
}
v___jp_104_:
{
lean_object* v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; uint8_t v___x_111_; lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_107_ = ((lean_object*)(l_Lake_compileLeanModule___lam__0___closed__0));
v___x_108_ = lean_uint32_to_nat(v___y_105_);
v___x_109_ = l_Nat_reprFast(v___x_108_);
lean_dec(v___x_108_);
v___x_110_ = lean_string_append(v___x_107_, v___x_109_);
lean_dec_ref(v___x_109_);
v___x_111_ = 3;
v___x_112_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_112_, 0, v___x_110_);
lean_ctor_set_uint8(v___x_112_, sizeof(void*)*1, v___x_111_);
v___x_113_ = lean_array_get_size(v___y_106_);
v___x_114_ = lean_array_push(v___y_106_, v___x_112_);
v___x_115_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_115_, 0, v___x_113_);
lean_ctor_set(v___x_115_, 1, v___x_114_);
return v___x_115_;
}
v___jp_116_:
{
uint32_t v___x_120_; uint8_t v___x_121_; 
v___x_120_ = 0;
v___x_121_ = lean_uint32_dec_eq(v___y_117_, v___x_120_);
if (v___x_121_ == 0)
{
v___y_105_ = v___y_117_;
v___y_106_ = v___y_119_;
goto v___jp_104_;
}
else
{
if (v___y_118_ == 0)
{
lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_122_ = lean_box(0);
v___x_123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___y_119_);
return v___x_123_;
}
else
{
v___y_105_ = v___y_117_;
v___y_106_ = v___y_119_;
goto v___jp_104_;
}
}
}
v___jp_124_:
{
uint32_t v___x_127_; uint8_t v___x_128_; 
v___x_127_ = 1;
v___x_128_ = lean_uint32_dec_eq(v_exitCode_98_, v___x_127_);
if (v___x_128_ == 0)
{
v___y_117_ = v_exitCode_98_;
v___y_118_ = v___y_126_;
v___y_119_ = v___y_125_;
goto v___jp_116_;
}
else
{
if (v___y_126_ == 0)
{
v___y_117_ = v_exitCode_98_;
v___y_118_ = v___y_126_;
v___y_119_ = v___y_125_;
goto v___jp_116_;
}
else
{
lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_129_ = lean_array_get_size(v___y_125_);
v___x_130_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___y_125_);
return v___x_130_;
}
}
}
v___jp_131_:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; lean_object* v___x_136_; uint8_t v___x_137_; 
v___x_133_ = lean_array_get_size(v___y_132_);
v___x_134_ = l_Array_extract___redArg(v___y_132_, v___x_99_, v___x_133_);
v___x_135_ = lean_unsigned_to_nat(0u);
v___x_136_ = lean_array_get_size(v___x_134_);
v___x_137_ = lean_nat_dec_lt(v___x_135_, v___x_136_);
if (v___x_137_ == 0)
{
lean_dec_ref(v___x_134_);
v___y_125_ = v___y_132_;
v___y_126_ = v___x_137_;
goto v___jp_124_;
}
else
{
size_t v___x_138_; size_t v___x_139_; uint8_t v___x_140_; 
v___x_138_ = ((size_t)0ULL);
v___x_139_ = lean_usize_of_nat(v___x_136_);
v___x_140_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(v___x_134_, v___x_138_, v___x_139_);
lean_dec_ref(v___x_134_);
v___y_125_ = v___y_132_;
v___y_126_ = v___x_140_;
goto v___jp_124_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___lam__0___boxed(lean_object* v_exitCode_152_, lean_object* v___x_153_, lean_object* v_stderr_154_, lean_object* v_____r_155_, lean_object* v___y_156_, lean_object* v___y_157_){
_start:
{
uint32_t v_exitCode_boxed_158_; lean_object* v_res_159_; 
v_exitCode_boxed_158_ = lean_unbox_uint32(v_exitCode_152_);
lean_dec(v_exitCode_152_);
v_res_159_ = l_Lake_compileLeanModule___lam__0(v_exitCode_boxed_158_, v___x_153_, v_stderr_154_, v_____r_155_, v___y_156_);
return v_res_159_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(lean_object* v_a_160_, lean_object* v_b_161_, lean_object* v_relLeanFile_162_, lean_object* v_____r_163_, lean_object* v___y_164_){
_start:
{
lean_object* v_a_167_; lean_object* v_toBaseMessage_169_; uint8_t v_isSilent_170_; 
v_toBaseMessage_169_ = lean_ctor_get(v_a_160_, 0);
lean_inc_ref(v_toBaseMessage_169_);
v_isSilent_170_ = lean_ctor_get_uint8(v_toBaseMessage_169_, sizeof(void*)*5 + 2);
if (v_isSilent_170_ == 0)
{
lean_object* v_kind_171_; lean_object* v___x_173_; uint8_t v_isShared_174_; uint8_t v_isSharedCheck_195_; 
v_kind_171_ = lean_ctor_get(v_a_160_, 1);
v_isSharedCheck_195_ = !lean_is_exclusive(v_a_160_);
if (v_isSharedCheck_195_ == 0)
{
lean_object* v_unused_196_; 
v_unused_196_ = lean_ctor_get(v_a_160_, 0);
lean_dec(v_unused_196_);
v___x_173_ = v_a_160_;
v_isShared_174_ = v_isSharedCheck_195_;
goto v_resetjp_172_;
}
else
{
lean_inc(v_kind_171_);
lean_dec(v_a_160_);
v___x_173_ = lean_box(0);
v_isShared_174_ = v_isSharedCheck_195_;
goto v_resetjp_172_;
}
v_resetjp_172_:
{
lean_object* v_pos_175_; lean_object* v_endPos_176_; uint8_t v_keepFullRange_177_; uint8_t v_severity_178_; lean_object* v_caption_179_; lean_object* v_data_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_193_; 
v_pos_175_ = lean_ctor_get(v_toBaseMessage_169_, 1);
v_endPos_176_ = lean_ctor_get(v_toBaseMessage_169_, 2);
v_keepFullRange_177_ = lean_ctor_get_uint8(v_toBaseMessage_169_, sizeof(void*)*5);
v_severity_178_ = lean_ctor_get_uint8(v_toBaseMessage_169_, sizeof(void*)*5 + 1);
v_caption_179_ = lean_ctor_get(v_toBaseMessage_169_, 3);
v_data_180_ = lean_ctor_get(v_toBaseMessage_169_, 4);
v_isSharedCheck_193_ = !lean_is_exclusive(v_toBaseMessage_169_);
if (v_isSharedCheck_193_ == 0)
{
lean_object* v_unused_194_; 
v_unused_194_ = lean_ctor_get(v_toBaseMessage_169_, 0);
lean_dec(v_unused_194_);
v___x_182_ = v_toBaseMessage_169_;
v_isShared_183_ = v_isSharedCheck_193_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_data_180_);
lean_inc(v_caption_179_);
lean_inc(v_endPos_176_);
lean_inc(v_pos_175_);
lean_dec(v_toBaseMessage_169_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_193_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v___x_184_; lean_object* v___x_186_; 
v___x_184_ = l_Lake_mkRelPathString(v_relLeanFile_162_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 0, v___x_184_);
v___x_186_ = v___x_182_;
goto v_reusejp_185_;
}
else
{
lean_object* v_reuseFailAlloc_192_; 
v_reuseFailAlloc_192_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_192_, 0, v___x_184_);
lean_ctor_set(v_reuseFailAlloc_192_, 1, v_pos_175_);
lean_ctor_set(v_reuseFailAlloc_192_, 2, v_endPos_176_);
lean_ctor_set(v_reuseFailAlloc_192_, 3, v_caption_179_);
lean_ctor_set(v_reuseFailAlloc_192_, 4, v_data_180_);
lean_ctor_set_uint8(v_reuseFailAlloc_192_, sizeof(void*)*5, v_keepFullRange_177_);
lean_ctor_set_uint8(v_reuseFailAlloc_192_, sizeof(void*)*5 + 1, v_severity_178_);
lean_ctor_set_uint8(v_reuseFailAlloc_192_, sizeof(void*)*5 + 2, v_isSilent_170_);
v___x_186_ = v_reuseFailAlloc_192_;
goto v_reusejp_185_;
}
v_reusejp_185_:
{
lean_object* v___x_188_; 
if (v_isShared_174_ == 0)
{
lean_ctor_set(v___x_173_, 0, v___x_186_);
v___x_188_ = v___x_173_;
goto v_reusejp_187_;
}
else
{
lean_object* v_reuseFailAlloc_191_; 
v_reuseFailAlloc_191_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_191_, 0, v___x_186_);
lean_ctor_set(v_reuseFailAlloc_191_, 1, v_kind_171_);
v___x_188_ = v_reuseFailAlloc_191_;
goto v_reusejp_187_;
}
v_reusejp_187_:
{
lean_object* v___x_189_; lean_object* v___x_190_; 
v___x_189_ = l_Lake_LogEntry_ofSerialMessage(v___x_188_);
v___x_190_ = lean_array_push(v___y_164_, v___x_189_);
v_a_167_ = v___x_190_;
goto v___jp_166_;
}
}
}
}
}
else
{
lean_dec_ref(v_toBaseMessage_169_);
lean_dec_ref(v_relLeanFile_162_);
lean_dec_ref(v_a_160_);
v_a_167_ = v___y_164_;
goto v___jp_166_;
}
v___jp_166_:
{
lean_object* v___x_168_; 
v___x_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_168_, 0, v_b_161_);
lean_ctor_set(v___x_168_, 1, v_a_167_);
return v___x_168_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0___boxed(lean_object* v_a_197_, lean_object* v_b_198_, lean_object* v_relLeanFile_199_, lean_object* v_____r_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v_res_203_; 
v_res_203_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(v_a_197_, v_b_198_, v_relLeanFile_199_, v_____r_200_, v___y_201_);
return v_res_203_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(lean_object* v_relLeanFile_206_, lean_object* v___x_207_, lean_object* v___x_208_, lean_object* v___x_209_, lean_object* v_a_210_, lean_object* v_b_211_, lean_object* v___y_212_){
_start:
{
lean_object* v___y_215_; lean_object* v___y_216_; lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v_it_237_; lean_object* v_startInclusive_238_; lean_object* v_endExclusive_239_; 
if (!lean_is_scalar(v_a_210_))
{
lean_object* v_currPos_257_; lean_object* v_searcher_258_; lean_object* v___x_260_; uint8_t v_isShared_261_; uint8_t v_isSharedCheck_281_; 
v_currPos_257_ = lean_ctor_get(v_a_210_, 0);
v_searcher_258_ = lean_ctor_get(v_a_210_, 1);
v_isSharedCheck_281_ = !lean_is_exclusive(v_a_210_);
if (v_isSharedCheck_281_ == 0)
{
v___x_260_ = v_a_210_;
v_isShared_261_ = v_isSharedCheck_281_;
goto v_resetjp_259_;
}
else
{
lean_inc(v_searcher_258_);
lean_inc(v_currPos_257_);
lean_dec(v_a_210_);
v___x_260_ = lean_box(0);
v_isShared_261_ = v_isSharedCheck_281_;
goto v_resetjp_259_;
}
v_resetjp_259_:
{
uint8_t v_decide_262_; 
v_decide_262_ = lean_nat_dec_eq(v_searcher_258_, v___x_209_);
if (v_decide_262_ == 0)
{
uint32_t v___x_263_; uint32_t v___x_264_; uint8_t v___x_265_; 
v___x_263_ = 10;
v___x_264_ = lean_string_utf8_get_fast(v___x_207_, v_searcher_258_);
v___x_265_ = lean_uint32_dec_eq(v___x_264_, v___x_263_);
if (v___x_265_ == 0)
{
lean_object* v___x_266_; lean_object* v___x_268_; 
v___x_266_ = lean_string_utf8_next_fast(v___x_207_, v_searcher_258_);
lean_dec(v_searcher_258_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 1, v___x_266_);
v___x_268_ = v___x_260_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_currPos_257_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v___x_266_);
v___x_268_ = v_reuseFailAlloc_270_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
v_a_210_ = v___x_268_;
goto _start;
}
}
else
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v_slice_274_; lean_object* v_nextIt_276_; 
v___x_271_ = lean_string_utf8_next_fast(v___x_207_, v_searcher_258_);
v___x_272_ = lean_nat_sub(v___x_271_, v_searcher_258_);
v___x_273_ = lean_nat_add(v_searcher_258_, v___x_272_);
lean_dec(v___x_272_);
v_slice_274_ = l_String_Slice_subslice_x21(v___x_208_, v_currPos_257_, v_searcher_258_);
lean_inc(v___x_273_);
if (v_isShared_261_ == 0)
{
lean_ctor_set(v___x_260_, 1, v___x_273_);
lean_ctor_set(v___x_260_, 0, v___x_273_);
v_nextIt_276_ = v___x_260_;
goto v_reusejp_275_;
}
else
{
lean_object* v_reuseFailAlloc_279_; 
v_reuseFailAlloc_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_279_, 0, v___x_273_);
lean_ctor_set(v_reuseFailAlloc_279_, 1, v___x_273_);
v_nextIt_276_ = v_reuseFailAlloc_279_;
goto v_reusejp_275_;
}
v_reusejp_275_:
{
lean_object* v_startInclusive_277_; lean_object* v_endExclusive_278_; 
v_startInclusive_277_ = lean_ctor_get(v_slice_274_, 0);
lean_inc(v_startInclusive_277_);
v_endExclusive_278_ = lean_ctor_get(v_slice_274_, 1);
lean_inc(v_endExclusive_278_);
lean_dec_ref(v_slice_274_);
v_it_237_ = v_nextIt_276_;
v_startInclusive_238_ = v_startInclusive_277_;
v_endExclusive_239_ = v_endExclusive_278_;
goto v___jp_236_;
}
}
}
else
{
lean_object* v___x_280_; 
lean_del_object(v___x_260_);
lean_dec(v_searcher_258_);
v___x_280_ = lean_box(1);
lean_inc(v___x_209_);
v_it_237_ = v___x_280_;
v_startInclusive_238_ = v_currPos_257_;
v_endExclusive_239_ = v___x_209_;
goto v___jp_236_;
}
}
}
else
{
lean_object* v___x_282_; 
lean_dec(v___x_209_);
lean_dec_ref(v_relLeanFile_206_);
v___x_282_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_282_, 0, v_b_211_);
lean_ctor_set(v___x_282_, 1, v___y_212_);
return v___x_282_;
}
v___jp_214_:
{
lean_object* v___x_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v___x_217_ = lean_string_append(v_b_211_, v___y_215_);
lean_dec_ref(v___y_215_);
v___x_218_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__0));
v___x_219_ = lean_string_append(v___x_217_, v___x_218_);
v_a_210_ = v___y_216_;
v_b_211_ = v___x_219_;
goto _start;
}
v___jp_221_:
{
lean_object* v___x_224_; lean_object* v___x_225_; uint8_t v___x_226_; 
v___x_224_ = lean_string_utf8_byte_size(v_b_211_);
v___x_225_ = lean_unsigned_to_nat(0u);
v___x_226_ = lean_nat_dec_eq(v___x_224_, v___x_225_);
if (v___x_226_ == 0)
{
v___y_215_ = v___y_222_;
v___y_216_ = v___y_223_;
goto v___jp_214_;
}
else
{
lean_object* v___x_227_; uint8_t v___x_228_; 
v___x_227_ = lean_string_utf8_byte_size(v___y_222_);
v___x_228_ = lean_nat_dec_eq(v___x_227_, v___x_225_);
if (v___x_228_ == 0)
{
v___y_215_ = v___y_222_;
v___y_216_ = v___y_223_;
goto v___jp_214_;
}
else
{
lean_dec_ref(v___y_222_);
v_a_210_ = v___y_223_;
goto _start;
}
}
}
v___jp_230_:
{
if (lean_ptr_tag(v___y_232_) == 0)
{
lean_object* v_a_233_; lean_object* v_a_234_; 
v_a_233_ = lean_ctor_get(v___y_232_, 0);
lean_inc(v_a_233_);
v_a_234_ = lean_ctor_get(v___y_232_, 1);
lean_inc(v_a_234_);
lean_dec_ref_known(v___y_232_, 2);
v_a_210_ = v___y_231_;
v_b_211_ = v_a_233_;
v___y_212_ = v_a_234_;
goto _start;
}
else
{
lean_dec(v___y_231_);
lean_dec(v___x_209_);
lean_dec_ref(v_relLeanFile_206_);
return v___y_232_;
}
}
v___jp_236_:
{
lean_object* v___x_240_; lean_object* v___y_241_; uint8_t v___y_242_; 
v___x_240_ = lean_string_utf8_extract_fast(v___x_207_, v_startInclusive_238_, v_endExclusive_239_);
lean_dec(v_endExclusive_239_);
lean_dec(v_startInclusive_238_);
lean_inc_ref(v___x_240_);
{
struct lean_results_1 _res = l_Lean_Json_parse(v___x_240_);
v___y_241_ = _res.v0;
v___y_242_ = _res.v1;
}
if (v___y_242_ == 0)
{
lean_dec(v___y_241_);
v___y_222_ = v___x_240_;
v___y_223_ = v_it_237_;
goto v___jp_221_;
}
else
{
lean_object* v___y_243_; uint8_t v___y_244_; 
{
struct lean_results_1 _res = l_Lean_instFromJsonSerialMessage_fromJson(v___y_241_);
v___y_243_ = _res.v0;
v___y_244_ = _res.v1;
}
lean_dec(v___y_241_);
if (v___y_244_ == 1)
{
lean_object* v___x_245_; lean_object* v___x_246_; uint8_t v___x_247_; 
lean_dec_ref(v___x_240_);
v___x_245_ = lean_string_utf8_byte_size(v_b_211_);
v___x_246_ = lean_unsigned_to_nat(0u);
v___x_247_ = lean_nat_dec_eq(v___x_245_, v___x_246_);
if (v___x_247_ == 0)
{
lean_object* v___x_248_; lean_object* v___x_249_; uint8_t v___x_250_; lean_object* v___x_251_; lean_object* v___x_252_; lean_object* v___x_253_; lean_object* v___x_254_; 
v___x_248_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1));
v___x_249_ = lean_string_append(v___x_248_, v_b_211_);
v___x_250_ = 1;
v___x_251_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_251_, 0, v___x_249_);
lean_ctor_set_uint8(v___x_251_, sizeof(void*)*1, v___x_250_);
v___x_252_ = lean_box(0);
v___x_253_ = lean_array_push(v___y_212_, v___x_251_);
lean_inc_ref(v_relLeanFile_206_);
v___x_254_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(v___y_243_, v_b_211_, v_relLeanFile_206_, v___x_252_, v___x_253_);
v___y_231_ = v_it_237_;
v___y_232_ = v___x_254_;
goto v___jp_230_;
}
else
{
lean_object* v___x_255_; lean_object* v___x_256_; 
v___x_255_ = lean_box(0);
lean_inc_ref(v_relLeanFile_206_);
v___x_256_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(v___y_243_, v_b_211_, v_relLeanFile_206_, v___x_255_, v___y_212_);
v___y_231_ = v_it_237_;
v___y_232_ = v___x_256_;
goto v___jp_230_;
}
}
else
{
lean_dec(v___y_243_);
v___y_222_ = v___x_240_;
v___y_223_ = v_it_237_;
goto v___jp_221_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___boxed(lean_object* v_relLeanFile_283_, lean_object* v___x_284_, lean_object* v___x_285_, lean_object* v___x_286_, lean_object* v_a_287_, lean_object* v_b_288_, lean_object* v___y_289_, lean_object* v___y_290_){
_start:
{
lean_object* v_res_291_; 
v_res_291_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(v_relLeanFile_283_, v___x_284_, v___x_285_, v___x_286_, v_a_287_, v_b_288_, v___y_289_);
lean_dec_ref(v___x_285_);
lean_dec_ref(v___x_284_);
return v_res_291_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__1(void){
_start:
{
lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; 
v___x_293_ = ((lean_object*)(l_Lake_compileLeanModule___closed__0));
v___x_294_ = lean_unsigned_to_nat(2u);
v___x_295_ = lean_mk_empty_array_with_capacity(v___x_294_);
v___x_296_ = lean_array_push(v___x_295_, v___x_293_);
return v___x_296_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__7(void){
_start:
{
lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; lean_object* v___x_305_; 
v___x_302_ = ((lean_object*)(l_Lake_compileLeanModule___closed__6));
v___x_303_ = lean_unsigned_to_nat(2u);
v___x_304_ = lean_mk_empty_array_with_capacity(v___x_303_);
v___x_305_ = lean_array_push(v___x_304_, v___x_302_);
return v___x_305_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__9(void){
_start:
{
lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; lean_object* v___x_310_; 
v___x_307_ = ((lean_object*)(l_Lake_compileLeanModule___closed__8));
v___x_308_ = lean_unsigned_to_nat(2u);
v___x_309_ = lean_mk_empty_array_with_capacity(v___x_308_);
v___x_310_ = lean_array_push(v___x_309_, v___x_307_);
return v___x_310_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__11(void){
_start:
{
lean_object* v___x_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___x_315_; 
v___x_312_ = ((lean_object*)(l_Lake_compileLeanModule___closed__10));
v___x_313_ = lean_unsigned_to_nat(2u);
v___x_314_ = lean_mk_empty_array_with_capacity(v___x_313_);
v___x_315_ = lean_array_push(v___x_314_, v___x_312_);
return v___x_315_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__13(void){
_start:
{
lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; 
v___x_317_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_318_ = lean_unsigned_to_nat(2u);
v___x_319_ = lean_mk_empty_array_with_capacity(v___x_318_);
v___x_320_ = lean_array_push(v___x_319_, v___x_317_);
return v___x_320_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule(lean_object* v_leanFile_321_, lean_object* v_relLeanFile_322_, lean_object* v_setup_323_, lean_object* v_setupFile_324_, lean_object* v_arts_325_, lean_object* v_leanArgs_326_, lean_object* v_leanPath_327_, lean_object* v_lean_328_, lean_object* v_a_329_){
_start:
{
lean_object* v___y_332_; lean_object* v_a_333_; lean_object* v___y_336_; lean_object* v___y_337_; lean_object* v_args_340_; lean_object* v___y_341_; lean_object* v_olean_x3f_420_; lean_object* v_ilean_x3f_421_; lean_object* v_c_x3f_422_; lean_object* v_bc_x3f_423_; lean_object* v_args_425_; lean_object* v___y_426_; lean_object* v___y_440_; lean_object* v___y_441_; lean_object* v_args_455_; lean_object* v___y_456_; lean_object* v_args_463_; lean_object* v___y_464_; lean_object* v_args_477_; 
v_olean_x3f_420_ = lean_ctor_get(v_arts_325_, 1);
lean_inc(v_olean_x3f_420_);
v_ilean_x3f_421_ = lean_ctor_get(v_arts_325_, 4);
lean_inc(v_ilean_x3f_421_);
v_c_x3f_422_ = lean_ctor_get(v_arts_325_, 7);
lean_inc(v_c_x3f_422_);
v_bc_x3f_423_ = lean_ctor_get(v_arts_325_, 8);
lean_inc(v_bc_x3f_423_);
lean_dec_ref(v_arts_325_);
v_args_477_ = lean_array_push(v_leanArgs_326_, v_leanFile_321_);
if (lean_obj_tag(v_olean_x3f_420_) == 1)
{
lean_object* v_val_478_; lean_object* v___y_479_; uint8_t v___y_480_; 
v_val_478_ = lean_ctor_get(v_olean_x3f_420_, 0);
lean_inc_n(v_val_478_, 2);
lean_dec_ref_known(v_olean_x3f_420_, 1);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_val_478_);
v___y_479_ = _res.v0;
v___y_480_ = _res.v1;
}
if (v___y_480_ == 0)
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; 
lean_dec(v___y_479_);
v___x_481_ = lean_obj_once(&l_Lake_compileLeanModule___closed__13, &l_Lake_compileLeanModule___closed__13_once, _init_l_Lake_compileLeanModule___closed__13);
v___x_482_ = lean_array_push(v___x_481_, v_val_478_);
v___x_483_ = l_Array_append___redArg(v_args_477_, v___x_482_);
lean_dec_ref(v___x_482_);
v_args_463_ = v___x_483_;
v___y_464_ = v_a_329_;
goto v___jp_462_;
}
else
{
lean_object* v___x_484_; uint8_t v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; 
lean_dec(v_val_478_);
lean_dec_ref(v_args_477_);
lean_dec(v_bc_x3f_423_);
lean_dec(v_c_x3f_422_);
lean_dec(v_ilean_x3f_421_);
lean_dec_ref(v_lean_328_);
lean_dec(v_leanPath_327_);
lean_dec_ref(v_setupFile_324_);
lean_dec_ref(v_setup_323_);
lean_dec_ref(v_relLeanFile_322_);
v___x_484_ = lean_io_error_to_string(v___y_479_);
v___x_485_ = 3;
v___x_486_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_486_, 0, v___x_484_);
lean_ctor_set_uint8(v___x_486_, sizeof(void*)*1, v___x_485_);
v___x_487_ = lean_array_get_size(v_a_329_);
v___x_488_ = lean_array_push(v_a_329_, v___x_486_);
v___x_489_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_489_, 0, v___x_487_);
lean_ctor_set(v___x_489_, 1, v___x_488_);
return v___x_489_;
}
}
else
{
lean_dec(v_olean_x3f_420_);
v_args_463_ = v_args_477_;
v___y_464_ = v_a_329_;
goto v___jp_462_;
}
v___jp_331_:
{
lean_object* v___x_334_; 
v___x_334_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_334_, 0, v___y_332_);
lean_ctor_set(v___x_334_, 1, v_a_333_);
return v___x_334_;
}
v___jp_335_:
{
if (lean_ptr_tag(v___y_337_) == 0)
{
lean_dec(v___y_336_);
return v___y_337_;
}
else
{
lean_object* v_a_338_; 
v_a_338_ = lean_ctor_get(v___y_337_, 1);
lean_inc(v_a_338_);
lean_dec_ref_known(v___y_337_, 2);
v___y_332_ = v___y_336_;
v_a_333_ = v_a_338_;
goto v___jp_331_;
}
}
v___jp_339_:
{
lean_object* v___y_342_; uint8_t v___y_343_; 
lean_inc_ref(v_setupFile_324_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_setupFile_324_);
v___y_342_ = _res.v0;
v___y_343_ = _res.v1;
}
if (v___y_343_ == 0)
{
lean_object* v___x_344_; lean_object* v___x_345_; lean_object* v___y_346_; uint8_t v___y_347_; 
lean_dec(v___y_342_);
v___x_344_ = l_Lean_instToJsonModuleSetup_toJson(v_setup_323_);
v___x_345_ = l_Lean_Json_compress(v___x_344_);
{
struct lean_results_1 _res = l_IO_FS_writeFile(v_setupFile_324_, v___x_345_);
v___y_346_ = _res.v0;
v___y_347_ = _res.v1;
}
lean_dec_ref(v___x_345_);
if (v___y_347_ == 0)
{
lean_object* v___x_348_; lean_object* v___x_349_; lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; uint8_t v___x_362_; uint8_t v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; uint8_t v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___y_370_; uint8_t v___y_371_; 
lean_dec(v___y_346_);
v___x_348_ = lean_obj_once(&l_Lake_compileLeanModule___closed__1, &l_Lake_compileLeanModule___closed__1_once, _init_l_Lake_compileLeanModule___closed__1);
v___x_349_ = lean_array_push(v___x_348_, v_setupFile_324_);
v___x_350_ = l_Array_append___redArg(v_args_340_, v___x_349_);
lean_dec_ref(v___x_349_);
v___x_351_ = ((lean_object*)(l_Lake_compileLeanModule___closed__2));
v___x_352_ = lean_array_push(v___x_350_, v___x_351_);
v___x_353_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_354_ = lean_box(0);
v___x_355_ = ((lean_object*)(l_Lake_compileLeanIR___closed__1));
v___x_356_ = l_System_SearchPath_toString(v_leanPath_327_);
v___x_357_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_357_, 0, v___x_356_);
v___x_358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_358_, 0, v___x_355_);
lean_ctor_set(v___x_358_, 1, v___x_357_);
v___x_359_ = lean_unsigned_to_nat(1u);
v___x_360_ = lean_mk_empty_array_with_capacity(v___x_359_);
v___x_361_ = lean_array_push(v___x_360_, v___x_358_);
v___x_362_ = 1;
v___x_363_ = 0;
lean_inc_ref(v_lean_328_);
v___x_364_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_364_, 0, v___x_353_);
lean_ctor_set(v___x_364_, 1, v_lean_328_);
lean_ctor_set(v___x_364_, 2, v___x_352_);
lean_ctor_set(v___x_364_, 3, v___x_354_);
lean_ctor_set(v___x_364_, 4, v___x_361_);
lean_ctor_set_uint8(v___x_364_, sizeof(void*)*5, v___x_362_);
lean_ctor_set_uint8(v___x_364_, sizeof(void*)*5 + 1, v___x_363_);
v___x_365_ = lean_array_get_size(v___y_341_);
lean_inc_ref(v___x_364_);
v___x_366_ = l_Lake_mkCmdLog(v___x_364_);
v___x_367_ = 0;
v___x_368_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_368_, 0, v___x_366_);
lean_ctor_set_uint8(v___x_368_, sizeof(void*)*1, v___x_367_);
v___x_369_ = lean_array_push(v___y_341_, v___x_368_);
{
struct lean_results_1 _res = l_IO_Process_output(v___x_364_, v___x_354_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
uint32_t v_exitCode_372_; lean_object* v_stdout_373_; lean_object* v_stderr_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; uint8_t v___x_378_; 
lean_dec_ref(v_lean_328_);
v_exitCode_372_ = lean_ctor_get_uint32(v___y_370_, sizeof(void*)*2);
v_stdout_373_ = lean_ctor_get(v___y_370_, 0);
lean_inc_ref(v_stdout_373_);
v_stderr_374_ = lean_ctor_get(v___y_370_, 1);
lean_inc_ref(v_stderr_374_);
lean_dec(v___y_370_);
v___x_375_ = lean_array_get_size(v___x_369_);
v___x_376_ = lean_string_utf8_byte_size(v_stdout_373_);
v___x_377_ = lean_unsigned_to_nat(0u);
v___x_378_ = lean_nat_dec_eq(v___x_376_, v___x_377_);
if (v___x_378_ == 0)
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; 
lean_inc_ref(v_stdout_373_);
v___x_379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_379_, 0, v_stdout_373_);
lean_ctor_set(v___x_379_, 1, v___x_377_);
lean_ctor_set(v___x_379_, 2, v___x_376_);
v___x_380_ = ((lean_object*)(l_Lake_compileLeanModule___closed__3));
v___x_381_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0);
v___x_382_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(v_relLeanFile_322_, v_stdout_373_, v___x_379_, v___x_376_, v___x_381_, v___x_380_, v___x_369_);
lean_dec_ref_known(v___x_379_, 3);
lean_dec_ref(v_stdout_373_);
if (lean_ptr_tag(v___x_382_) == 0)
{
lean_object* v_a_383_; lean_object* v_a_384_; lean_object* v___x_385_; uint8_t v___x_386_; 
v_a_383_ = lean_ctor_get(v___x_382_, 0);
lean_inc(v_a_383_);
v_a_384_ = lean_ctor_get(v___x_382_, 1);
lean_inc(v_a_384_);
lean_dec_ref_known(v___x_382_, 2);
v___x_385_ = lean_string_utf8_byte_size(v_a_383_);
v___x_386_ = lean_nat_dec_eq(v___x_385_, v___x_377_);
if (v___x_386_ == 0)
{
lean_object* v___x_387_; lean_object* v___x_388_; uint8_t v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; 
v___x_387_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1));
v___x_388_ = lean_string_append(v___x_387_, v_a_383_);
lean_dec(v_a_383_);
v___x_389_ = 1;
v___x_390_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_390_, 0, v___x_388_);
lean_ctor_set_uint8(v___x_390_, sizeof(void*)*1, v___x_389_);
v___x_391_ = lean_box(0);
v___x_392_ = lean_array_push(v_a_384_, v___x_390_);
v___x_393_ = l_Lake_compileLeanModule___lam__0(v_exitCode_372_, v___x_375_, v_stderr_374_, v___x_391_, v___x_392_);
v___y_336_ = v___x_365_;
v___y_337_ = v___x_393_;
goto v___jp_335_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; 
lean_dec(v_a_383_);
v___x_394_ = lean_box(0);
v___x_395_ = l_Lake_compileLeanModule___lam__0(v_exitCode_372_, v___x_375_, v_stderr_374_, v___x_394_, v_a_384_);
v___y_336_ = v___x_365_;
v___y_337_ = v___x_395_;
goto v___jp_335_;
}
}
else
{
lean_object* v_a_396_; 
lean_dec_ref(v_stderr_374_);
v_a_396_ = lean_ctor_get(v___x_382_, 1);
lean_inc(v_a_396_);
lean_dec_ref_known(v___x_382_, 2);
v___y_332_ = v___x_365_;
v_a_333_ = v_a_396_;
goto v___jp_331_;
}
}
else
{
lean_object* v___x_397_; lean_object* v___x_398_; 
lean_dec_ref(v_stdout_373_);
lean_dec_ref(v_relLeanFile_322_);
v___x_397_ = lean_box(0);
v___x_398_ = l_Lake_compileLeanModule___lam__0(v_exitCode_372_, v___x_375_, v_stderr_374_, v___x_397_, v___x_369_);
v___y_336_ = v___x_365_;
v___y_337_ = v___x_398_;
goto v___jp_335_;
}
}
else
{
lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; uint8_t v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec_ref(v_relLeanFile_322_);
v___x_399_ = ((lean_object*)(l_Lake_compileLeanModule___closed__4));
v___x_400_ = lean_string_append(v___x_399_, v_lean_328_);
lean_dec_ref(v_lean_328_);
v___x_401_ = ((lean_object*)(l_Lake_compileLeanModule___closed__5));
v___x_402_ = lean_string_append(v___x_400_, v___x_401_);
v___x_403_ = lean_io_error_to_string(v___y_370_);
v___x_404_ = lean_string_append(v___x_402_, v___x_403_);
lean_dec_ref(v___x_403_);
v___x_405_ = 3;
v___x_406_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_406_, 0, v___x_404_);
lean_ctor_set_uint8(v___x_406_, sizeof(void*)*1, v___x_405_);
v___x_407_ = lean_array_push(v___x_369_, v___x_406_);
v___y_332_ = v___x_365_;
v_a_333_ = v___x_407_;
goto v___jp_331_;
}
}
else
{
lean_object* v___x_408_; uint8_t v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; 
lean_dec_ref(v_args_340_);
lean_dec_ref(v_lean_328_);
lean_dec(v_leanPath_327_);
lean_dec_ref(v_setupFile_324_);
lean_dec_ref(v_relLeanFile_322_);
v___x_408_ = lean_io_error_to_string(v___y_346_);
v___x_409_ = 3;
v___x_410_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_410_, 0, v___x_408_);
lean_ctor_set_uint8(v___x_410_, sizeof(void*)*1, v___x_409_);
v___x_411_ = lean_array_get_size(v___y_341_);
v___x_412_ = lean_array_push(v___y_341_, v___x_410_);
v___x_413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_413_, 0, v___x_411_);
lean_ctor_set(v___x_413_, 1, v___x_412_);
return v___x_413_;
}
}
else
{
lean_object* v___x_414_; uint8_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; 
lean_dec_ref(v_args_340_);
lean_dec_ref(v_lean_328_);
lean_dec(v_leanPath_327_);
lean_dec_ref(v_setupFile_324_);
lean_dec_ref(v_setup_323_);
lean_dec_ref(v_relLeanFile_322_);
v___x_414_ = lean_io_error_to_string(v___y_342_);
v___x_415_ = 3;
v___x_416_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*1, v___x_415_);
v___x_417_ = lean_array_get_size(v___y_341_);
v___x_418_ = lean_array_push(v___y_341_, v___x_416_);
v___x_419_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_419_, 0, v___x_417_);
lean_ctor_set(v___x_419_, 1, v___x_418_);
return v___x_419_;
}
}
v___jp_424_:
{
if (lean_obj_tag(v_bc_x3f_423_) == 1)
{
lean_object* v_val_427_; lean_object* v___y_428_; uint8_t v___y_429_; 
v_val_427_ = lean_ctor_get(v_bc_x3f_423_, 0);
lean_inc_n(v_val_427_, 2);
lean_dec_ref_known(v_bc_x3f_423_, 1);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_val_427_);
v___y_428_ = _res.v0;
v___y_429_ = _res.v1;
}
if (v___y_429_ == 0)
{
lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
lean_dec(v___y_428_);
v___x_430_ = lean_obj_once(&l_Lake_compileLeanModule___closed__7, &l_Lake_compileLeanModule___closed__7_once, _init_l_Lake_compileLeanModule___closed__7);
v___x_431_ = lean_array_push(v___x_430_, v_val_427_);
v___x_432_ = l_Array_append___redArg(v_args_425_, v___x_431_);
lean_dec_ref(v___x_431_);
v_args_340_ = v___x_432_;
v___y_341_ = v___y_426_;
goto v___jp_339_;
}
else
{
lean_object* v___x_433_; uint8_t v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
lean_dec(v_val_427_);
lean_dec_ref(v_args_425_);
lean_dec_ref(v_lean_328_);
lean_dec(v_leanPath_327_);
lean_dec_ref(v_setupFile_324_);
lean_dec_ref(v_setup_323_);
lean_dec_ref(v_relLeanFile_322_);
v___x_433_ = lean_io_error_to_string(v___y_428_);
v___x_434_ = 3;
v___x_435_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_435_, 0, v___x_433_);
lean_ctor_set_uint8(v___x_435_, sizeof(void*)*1, v___x_434_);
v___x_436_ = lean_array_get_size(v___y_426_);
v___x_437_ = lean_array_push(v___y_426_, v___x_435_);
v___x_438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_436_);
lean_ctor_set(v___x_438_, 1, v___x_437_);
return v___x_438_;
}
}
else
{
lean_dec(v_bc_x3f_423_);
v_args_340_ = v_args_425_;
v___y_341_ = v___y_426_;
goto v___jp_339_;
}
}
v___jp_439_:
{
if (lean_obj_tag(v_c_x3f_422_) == 1)
{
lean_object* v_val_442_; lean_object* v___y_443_; uint8_t v___y_444_; 
v_val_442_ = lean_ctor_get(v_c_x3f_422_, 0);
lean_inc_n(v_val_442_, 2);
lean_dec_ref_known(v_c_x3f_422_, 1);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_val_442_);
v___y_443_ = _res.v0;
v___y_444_ = _res.v1;
}
if (v___y_444_ == 0)
{
lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
lean_dec(v___y_443_);
v___x_445_ = lean_obj_once(&l_Lake_compileLeanModule___closed__9, &l_Lake_compileLeanModule___closed__9_once, _init_l_Lake_compileLeanModule___closed__9);
v___x_446_ = lean_array_push(v___x_445_, v_val_442_);
v___x_447_ = l_Array_append___redArg(v___y_440_, v___x_446_);
lean_dec_ref(v___x_446_);
v_args_425_ = v___x_447_;
v___y_426_ = v___y_441_;
goto v___jp_424_;
}
else
{
lean_object* v___x_448_; uint8_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec(v_val_442_);
lean_dec_ref(v___y_440_);
lean_dec(v_bc_x3f_423_);
lean_dec_ref(v_lean_328_);
lean_dec(v_leanPath_327_);
lean_dec_ref(v_setupFile_324_);
lean_dec_ref(v_setup_323_);
lean_dec_ref(v_relLeanFile_322_);
v___x_448_ = lean_io_error_to_string(v___y_443_);
v___x_449_ = 3;
v___x_450_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_450_, 0, v___x_448_);
lean_ctor_set_uint8(v___x_450_, sizeof(void*)*1, v___x_449_);
v___x_451_ = lean_array_get_size(v___y_441_);
v___x_452_ = lean_array_push(v___y_441_, v___x_450_);
v___x_453_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_453_, 0, v___x_451_);
lean_ctor_set(v___x_453_, 1, v___x_452_);
return v___x_453_;
}
}
else
{
lean_dec(v_c_x3f_422_);
v_args_425_ = v___y_440_;
v___y_426_ = v___y_441_;
goto v___jp_424_;
}
}
v___jp_454_:
{
uint8_t v_isModule_457_; 
v_isModule_457_ = lean_ctor_get_uint8(v_setup_323_, sizeof(void*)*7);
if (v_isModule_457_ == 0)
{
v___y_440_ = v_args_455_;
v___y_441_ = v___y_456_;
goto v___jp_439_;
}
else
{
lean_object* v_options_458_; lean_object* v_opts_459_; lean_object* v___x_460_; uint8_t v___x_461_; 
v_options_458_ = lean_ctor_get(v_setup_323_, 6);
lean_inc(v_options_458_);
v_opts_459_ = l_Lean_LeanOptions_toOptions(v_options_458_);
v___x_460_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_461_ = l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(v_opts_459_, v___x_460_);
lean_dec_ref(v_opts_459_);
if (v___x_461_ == 0)
{
v___y_440_ = v_args_455_;
v___y_441_ = v___y_456_;
goto v___jp_439_;
}
else
{
lean_dec(v_c_x3f_422_);
v_args_425_ = v_args_455_;
v___y_426_ = v___y_456_;
goto v___jp_424_;
}
}
}
v___jp_462_:
{
if (lean_obj_tag(v_ilean_x3f_421_) == 1)
{
lean_object* v_val_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
v_val_465_ = lean_ctor_get(v_ilean_x3f_421_, 0);
lean_inc_n(v_val_465_, 2);
lean_dec_ref_known(v_ilean_x3f_421_, 1);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_val_465_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; 
lean_dec(v___y_466_);
v___x_468_ = lean_obj_once(&l_Lake_compileLeanModule___closed__11, &l_Lake_compileLeanModule___closed__11_once, _init_l_Lake_compileLeanModule___closed__11);
v___x_469_ = lean_array_push(v___x_468_, v_val_465_);
v___x_470_ = l_Array_append___redArg(v_args_463_, v___x_469_);
lean_dec_ref(v___x_469_);
v_args_455_ = v___x_470_;
v___y_456_ = v___y_464_;
goto v___jp_454_;
}
else
{
lean_object* v___x_471_; uint8_t v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; 
lean_dec(v_val_465_);
lean_dec_ref(v_args_463_);
lean_dec(v_bc_x3f_423_);
lean_dec(v_c_x3f_422_);
lean_dec_ref(v_lean_328_);
lean_dec(v_leanPath_327_);
lean_dec_ref(v_setupFile_324_);
lean_dec_ref(v_setup_323_);
lean_dec_ref(v_relLeanFile_322_);
v___x_471_ = lean_io_error_to_string(v___y_466_);
v___x_472_ = 3;
v___x_473_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_473_, 0, v___x_471_);
lean_ctor_set_uint8(v___x_473_, sizeof(void*)*1, v___x_472_);
v___x_474_ = lean_array_get_size(v___y_464_);
v___x_475_ = lean_array_push(v___y_464_, v___x_473_);
v___x_476_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_476_, 0, v___x_474_);
lean_ctor_set(v___x_476_, 1, v___x_475_);
return v___x_476_;
}
}
else
{
lean_dec(v_ilean_x3f_421_);
v_args_455_ = v_args_463_;
v___y_456_ = v___y_464_;
goto v___jp_454_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___boxed(lean_object* v_leanFile_490_, lean_object* v_relLeanFile_491_, lean_object* v_setup_492_, lean_object* v_setupFile_493_, lean_object* v_arts_494_, lean_object* v_leanArgs_495_, lean_object* v_leanPath_496_, lean_object* v_lean_497_, lean_object* v_a_498_, lean_object* v_a_499_){
_start:
{
lean_object* v_res_500_; 
v_res_500_ = l_Lake_compileLeanModule(v_leanFile_490_, v_relLeanFile_491_, v_setup_492_, v_setupFile_493_, v_arts_494_, v_leanArgs_495_, v_leanPath_496_, v_lean_497_, v_a_498_);
return v_res_500_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2(lean_object* v_relLeanFile_501_, lean_object* v___x_502_, lean_object* v___x_503_, lean_object* v___x_504_, lean_object* v_inst_505_, lean_object* v_R_506_, lean_object* v_a_507_, lean_object* v_b_508_, lean_object* v_c_509_, lean_object* v___y_510_){
_start:
{
lean_object* v___x_512_; 
v___x_512_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(v_relLeanFile_501_, v___x_502_, v___x_503_, v___x_504_, v_a_507_, v_b_508_, v___y_510_);
return v___x_512_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___boxed(lean_object* v_relLeanFile_513_, lean_object* v___x_514_, lean_object* v___x_515_, lean_object* v___x_516_, lean_object* v_inst_517_, lean_object* v_R_518_, lean_object* v_a_519_, lean_object* v_b_520_, lean_object* v_c_521_, lean_object* v___y_522_, lean_object* v___y_523_){
_start:
{
lean_object* v_res_524_; 
v_res_524_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2(v_relLeanFile_513_, v___x_514_, v___x_515_, v___x_516_, v_inst_517_, v_R_518_, v_a_519_, v_b_520_, v_c_521_, v___y_522_);
lean_dec_ref(v___x_515_);
lean_dec_ref(v___x_514_);
return v_res_524_;
}
}
static lean_object* _init_l_Lake_compileO___closed__0(void){
_start:
{
lean_object* v___x_525_; lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; 
v___x_525_ = ((lean_object*)(l_Lake_compileLeanModule___closed__8));
v___x_526_ = lean_unsigned_to_nat(4u);
v___x_527_ = lean_mk_empty_array_with_capacity(v___x_526_);
v___x_528_ = lean_array_push(v___x_527_, v___x_525_);
return v___x_528_;
}
}
static lean_object* _init_l_Lake_compileO___closed__1(void){
_start:
{
lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; 
v___x_529_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_530_ = lean_obj_once(&l_Lake_compileO___closed__0, &l_Lake_compileO___closed__0_once, _init_l_Lake_compileO___closed__0);
v___x_531_ = lean_array_push(v___x_530_, v___x_529_);
return v___x_531_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileO(lean_object* v_oFile_534_, lean_object* v_srcFile_535_, lean_object* v_moreArgs_536_, lean_object* v_compiler_537_, lean_object* v_a_538_){
_start:
{
lean_object* v___y_540_; uint8_t v___y_541_; 
lean_inc_ref(v_oFile_534_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_oFile_534_);
v___y_540_ = _res.v0;
v___y_541_ = _res.v1;
}
if (v___y_541_ == 0)
{
lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; lean_object* v___x_547_; lean_object* v___x_548_; uint8_t v___x_549_; uint8_t v___x_550_; lean_object* v___x_551_; lean_object* v___x_552_; 
lean_dec(v___y_540_);
v___x_542_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_543_ = lean_obj_once(&l_Lake_compileO___closed__1, &l_Lake_compileO___closed__1_once, _init_l_Lake_compileO___closed__1);
v___x_544_ = lean_array_push(v___x_543_, v_oFile_534_);
v___x_545_ = lean_array_push(v___x_544_, v_srcFile_535_);
v___x_546_ = l_Array_append___redArg(v___x_545_, v_moreArgs_536_);
v___x_547_ = lean_box(0);
v___x_548_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_549_ = 1;
v___x_550_ = 0;
v___x_551_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_551_, 0, v___x_542_);
lean_ctor_set(v___x_551_, 1, v_compiler_537_);
lean_ctor_set(v___x_551_, 2, v___x_546_);
lean_ctor_set(v___x_551_, 3, v___x_547_);
lean_ctor_set(v___x_551_, 4, v___x_548_);
lean_ctor_set_uint8(v___x_551_, sizeof(void*)*5, v___x_549_);
lean_ctor_set_uint8(v___x_551_, sizeof(void*)*5 + 1, v___x_550_);
v___x_552_ = l_Lake_proc(v___x_551_, v___x_550_, v___x_547_, v_a_538_);
return v___x_552_;
}
else
{
lean_object* v___x_553_; uint8_t v___x_554_; lean_object* v___x_555_; lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; 
lean_dec_ref(v_compiler_537_);
lean_dec_ref(v_srcFile_535_);
lean_dec_ref(v_oFile_534_);
v___x_553_ = lean_io_error_to_string(v___y_540_);
v___x_554_ = 3;
v___x_555_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_555_, 0, v___x_553_);
lean_ctor_set_uint8(v___x_555_, sizeof(void*)*1, v___x_554_);
v___x_556_ = lean_array_get_size(v_a_538_);
v___x_557_ = lean_array_push(v_a_538_, v___x_555_);
v___x_558_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_558_, 0, v___x_556_);
lean_ctor_set(v___x_558_, 1, v___x_557_);
return v___x_558_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileO___boxed(lean_object* v_oFile_559_, lean_object* v_srcFile_560_, lean_object* v_moreArgs_561_, lean_object* v_compiler_562_, lean_object* v_a_563_, lean_object* v_a_564_){
_start:
{
lean_object* v_res_565_; 
v_res_565_ = l_Lake_compileO(v_oFile_559_, v_srcFile_560_, v_moreArgs_561_, v_compiler_562_, v_a_563_);
lean_dec_ref(v_moreArgs_561_);
return v_res_565_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(lean_object* v___x_566_, lean_object* v___y_567_, lean_object* v_a_568_, lean_object* v_b_569_){
_start:
{
uint8_t v_decide_570_; 
v_decide_570_ = lean_nat_dec_eq(v_a_568_, v___x_566_);
if (v_decide_570_ == 0)
{
uint32_t v___x_571_; lean_object* v___x_572_; uint32_t v___x_573_; uint8_t v___x_578_; 
v___x_571_ = lean_string_utf8_get_fast(v___y_567_, v_a_568_);
v___x_572_ = lean_string_utf8_next_fast(v___y_567_, v_a_568_);
lean_dec(v_a_568_);
v___x_573_ = 92;
v___x_578_ = lean_uint32_dec_eq(v___x_571_, v___x_573_);
if (v___x_578_ == 0)
{
uint32_t v___x_579_; uint8_t v___x_580_; 
v___x_579_ = 34;
v___x_580_ = lean_uint32_dec_eq(v___x_571_, v___x_579_);
if (v___x_580_ == 0)
{
lean_object* v___x_581_; 
v___x_581_ = lean_string_push(v_b_569_, v___x_571_);
v_a_568_ = v___x_572_;
v_b_569_ = v___x_581_;
goto _start;
}
else
{
goto v___jp_574_;
}
}
else
{
goto v___jp_574_;
}
v___jp_574_:
{
lean_object* v___x_575_; lean_object* v___x_576_; 
v___x_575_ = lean_string_push(v_b_569_, v___x_573_);
v___x_576_ = lean_string_push(v___x_575_, v___x_571_);
v_a_568_ = v___x_572_;
v_b_569_ = v___x_576_;
goto _start;
}
}
else
{
lean_dec(v_a_568_);
return v_b_569_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg___boxed(lean_object* v___x_583_, lean_object* v___y_584_, lean_object* v_a_585_, lean_object* v_b_586_){
_start:
{
lean_object* v_res_587_; 
v_res_587_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(v___x_583_, v___y_584_, v_a_585_, v_b_586_);
lean_dec_ref(v___y_584_);
lean_dec(v___x_583_);
return v_res_587_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(lean_object* v_a_590_, lean_object* v_as_591_, size_t v_i_592_, size_t v_stop_593_, lean_object* v_b_594_, lean_object* v___y_595_){
_start:
{
uint8_t v___x_597_; 
v___x_597_ = lean_usize_dec_eq(v_i_592_, v_stop_593_);
if (v___x_597_ == 0)
{
lean_object* v___x_598_; lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; 
v___x_598_ = lean_array_uget_borrowed(v_as_591_, v_i_592_);
v___x_599_ = ((lean_object*)(l_Lake_compileLeanModule___closed__3));
v___x_600_ = lean_string_utf8_byte_size(v___x_598_);
v___x_601_ = lean_unsigned_to_nat(0u);
v___x_602_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(v___x_600_, v___x_598_, v___x_601_, v___x_599_);
v___x_603_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__0));
v___x_604_ = lean_string_append(v___x_603_, v___x_602_);
lean_dec_ref(v___x_602_);
v___x_605_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__1));
v___x_606_ = lean_string_append(v___x_604_, v___x_605_);
v___x_607_ = lean_io_prim_handle_put_str(v_a_590_, v___x_606_);
lean_dec_ref(v___x_606_);
if (lean_ptr_tag(v___x_607_) == 0)
{
lean_object* v_a_608_; size_t v___x_609_; size_t v___x_610_; 
v_a_608_ = lean_ctor_get(v___x_607_, 0);
lean_inc(v_a_608_);
lean_dec_ref_known(v___x_607_, 1);
v___x_609_ = ((size_t)1ULL);
v___x_610_ = lean_usize_add(v_i_592_, v___x_609_);
v_i_592_ = v___x_610_;
v_b_594_ = v_a_608_;
goto _start;
}
else
{
lean_object* v_a_612_; lean_object* v___x_613_; uint8_t v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; 
v_a_612_ = lean_ctor_get(v___x_607_, 0);
lean_inc(v_a_612_);
lean_dec_ref_known(v___x_607_, 1);
v___x_613_ = lean_io_error_to_string(v_a_612_);
v___x_614_ = 3;
v___x_615_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_615_, 0, v___x_613_);
lean_ctor_set_uint8(v___x_615_, sizeof(void*)*1, v___x_614_);
v___x_616_ = lean_array_get_size(v___y_595_);
v___x_617_ = lean_array_push(v___y_595_, v___x_615_);
v___x_618_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_618_, 0, v___x_616_);
lean_ctor_set(v___x_618_, 1, v___x_617_);
return v___x_618_;
}
}
else
{
lean_object* v___x_619_; 
v___x_619_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_619_, 0, v_b_594_);
lean_ctor_set(v___x_619_, 1, v___y_595_);
return v___x_619_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___boxed(lean_object* v_a_620_, lean_object* v_as_621_, lean_object* v_i_622_, lean_object* v_stop_623_, lean_object* v_b_624_, lean_object* v___y_625_, lean_object* v___y_626_){
_start:
{
size_t v_i_boxed_627_; size_t v_stop_boxed_628_; lean_object* v_res_629_; 
v_i_boxed_627_ = lean_unbox_usize(v_i_622_);
lean_dec(v_i_622_);
v_stop_boxed_628_ = lean_unbox_usize(v_stop_623_);
lean_dec(v_stop_623_);
v_res_629_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(v_a_620_, v_as_621_, v_i_boxed_627_, v_stop_boxed_628_, v_b_624_, v___y_625_);
lean_dec_ref(v_as_621_);
lean_dec(v_a_620_);
return v_res_629_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkArgs(lean_object* v_basePath_632_, lean_object* v_args_633_, lean_object* v_a_634_){
_start:
{
lean_object* v___x_636_; lean_object* v_rspFile_637_; lean_object* v_a_639_; uint8_t v___x_646_; lean_object* v___x_647_; 
v___x_636_ = ((lean_object*)(l_Lake_mkArgs___closed__0));
v_rspFile_637_ = l_System_FilePath_addExtension(v_basePath_632_, v___x_636_);
v___x_646_ = 1;
v___x_647_ = lean_io_prim_handle_mk(v_rspFile_637_, v___x_646_);
if (lean_ptr_tag(v___x_647_) == 0)
{
lean_object* v_a_648_; lean_object* v___x_649_; lean_object* v___x_650_; uint8_t v___x_651_; 
v_a_648_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_a_648_);
lean_dec_ref_known(v___x_647_, 1);
v___x_649_ = lean_unsigned_to_nat(0u);
v___x_650_ = lean_array_get_size(v_args_633_);
v___x_651_ = lean_nat_dec_lt(v___x_649_, v___x_650_);
if (v___x_651_ == 0)
{
lean_dec(v_a_648_);
v_a_639_ = v_a_634_;
goto v___jp_638_;
}
else
{
lean_object* v___x_652_; size_t v___x_653_; size_t v___x_654_; lean_object* v___x_655_; 
v___x_652_ = lean_box(0);
v___x_653_ = ((size_t)0ULL);
v___x_654_ = lean_usize_of_nat(v___x_650_);
v___x_655_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(v_a_648_, v_args_633_, v___x_653_, v___x_654_, v___x_652_, v_a_634_);
lean_dec(v_a_648_);
if (lean_ptr_tag(v___x_655_) == 0)
{
lean_object* v_a_656_; 
v_a_656_ = lean_ctor_get(v___x_655_, 1);
lean_inc(v_a_656_);
lean_dec_ref_known(v___x_655_, 2);
v_a_639_ = v_a_656_;
goto v___jp_638_;
}
else
{
lean_object* v_a_657_; lean_object* v_a_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_665_; 
lean_dec_ref(v_rspFile_637_);
v_a_657_ = lean_ctor_get(v___x_655_, 0);
v_a_658_ = lean_ctor_get(v___x_655_, 1);
v_isSharedCheck_665_ = !lean_is_exclusive(v___x_655_);
if (v_isSharedCheck_665_ == 0)
{
v___x_660_ = v___x_655_;
v_isShared_661_ = v_isSharedCheck_665_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_a_658_);
lean_inc(v_a_657_);
lean_dec(v___x_655_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_665_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_663_; 
if (v_isShared_661_ == 0)
{
v___x_663_ = v___x_660_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v_a_657_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v_a_658_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
return v___x_663_;
}
}
}
}
}
else
{
lean_object* v_a_666_; lean_object* v___x_667_; uint8_t v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; 
lean_dec_ref(v_rspFile_637_);
v_a_666_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_a_666_);
lean_dec_ref_known(v___x_647_, 1);
v___x_667_ = lean_io_error_to_string(v_a_666_);
v___x_668_ = 3;
v___x_669_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_669_, 0, v___x_667_);
lean_ctor_set_uint8(v___x_669_, sizeof(void*)*1, v___x_668_);
v___x_670_ = lean_array_get_size(v_a_634_);
v___x_671_ = lean_array_push(v_a_634_, v___x_669_);
v___x_672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_672_, 0, v___x_670_);
lean_ctor_set(v___x_672_, 1, v___x_671_);
return v___x_672_;
}
v___jp_638_:
{
lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; 
v___x_640_ = ((lean_object*)(l_Lake_mkArgs___closed__1));
v___x_641_ = lean_string_append(v___x_640_, v_rspFile_637_);
lean_dec_ref(v_rspFile_637_);
v___x_642_ = lean_unsigned_to_nat(1u);
v___x_643_ = lean_mk_empty_array_with_capacity(v___x_642_);
v___x_644_ = lean_array_push(v___x_643_, v___x_641_);
v___x_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_645_, 0, v___x_644_);
lean_ctor_set(v___x_645_, 1, v_a_639_);
return v___x_645_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mkArgs___boxed(lean_object* v_basePath_673_, lean_object* v_args_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v_res_677_; 
v_res_677_ = l_Lake_mkArgs(v_basePath_673_, v_args_674_, v_a_675_);
lean_dec_ref(v_args_674_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0(lean_object* v___x_678_, lean_object* v___x_679_, lean_object* v___y_680_, lean_object* v_inst_681_, lean_object* v_R_682_, lean_object* v_a_683_, lean_object* v_b_684_, lean_object* v_c_685_){
_start:
{
lean_object* v___x_686_; 
v___x_686_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(v___x_679_, v___y_680_, v_a_683_, v_b_684_);
return v___x_686_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___boxed(lean_object* v___x_687_, lean_object* v___x_688_, lean_object* v___y_689_, lean_object* v_inst_690_, lean_object* v_R_691_, lean_object* v_a_692_, lean_object* v_b_693_, lean_object* v_c_694_){
_start:
{
lean_object* v_res_695_; 
v_res_695_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0(v___x_687_, v___x_688_, v___y_689_, v_inst_690_, v_R_691_, v_a_692_, v_b_693_, v_c_694_);
lean_dec_ref(v___y_689_);
lean_dec(v___x_688_);
lean_dec_ref(v___x_687_);
return v_res_695_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(size_t v_sz_696_, size_t v_i_697_, lean_object* v_bs_698_){
_start:
{
uint8_t v___x_699_; 
v___x_699_ = lean_usize_dec_lt(v_i_697_, v_sz_696_);
if (v___x_699_ == 0)
{
return v_bs_698_;
}
else
{
lean_object* v_v_700_; lean_object* v___x_701_; lean_object* v_bs_x27_702_; size_t v___x_703_; size_t v___x_704_; lean_object* v___x_705_; 
v_v_700_ = lean_array_uget(v_bs_698_, v_i_697_);
v___x_701_ = lean_unsigned_to_nat(0u);
v_bs_x27_702_ = lean_array_uset(v_bs_698_, v_i_697_, v___x_701_);
v___x_703_ = ((size_t)1ULL);
v___x_704_ = lean_usize_add(v_i_697_, v___x_703_);
v___x_705_ = lean_array_uset(v_bs_x27_702_, v_i_697_, v_v_700_);
v_i_697_ = v___x_704_;
v_bs_698_ = v___x_705_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0___boxed(lean_object* v_sz_707_, lean_object* v_i_708_, lean_object* v_bs_709_){
_start:
{
size_t v_sz_boxed_710_; size_t v_i_boxed_711_; lean_object* v_res_712_; 
v_sz_boxed_710_ = lean_unbox_usize(v_sz_707_);
lean_dec(v_sz_707_);
v_i_boxed_711_ = lean_unbox_usize(v_i_708_);
lean_dec(v_i_708_);
v_res_712_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(v_sz_boxed_710_, v_i_boxed_711_, v_bs_709_);
return v_res_712_;
}
}
static lean_object* _init_l_Lake_compileStaticLib___closed__3(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; 
v___x_719_ = ((lean_object*)(l_Lake_compileStaticLib___closed__2));
v___x_720_ = ((lean_object*)(l_Lake_compileStaticLib___closed__1));
v___x_721_ = lean_array_push(v___x_720_, v___x_719_);
return v___x_721_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileStaticLib(lean_object* v_libFile_722_, lean_object* v_oFiles_723_, lean_object* v_ar_724_, uint8_t v_thin_725_, lean_object* v_a_726_){
_start:
{
lean_object* v___y_728_; uint8_t v___y_729_; 
lean_inc_ref(v_libFile_722_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_libFile_722_);
v___y_728_ = _res.v0;
v___y_729_ = _res.v1;
}
if (v___y_729_ == 0)
{
lean_object* v___y_730_; uint8_t v___y_731_; 
lean_dec(v___y_728_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_libFile_722_);
v___y_730_ = _res.v0;
v___y_731_ = _res.v1;
}
if (v___y_731_ == 0)
{
lean_object* v___x_732_; uint8_t v___x_733_; lean_object* v___y_735_; 
lean_dec(v___y_730_);
v___x_732_ = ((lean_object*)(l_Lake_compileStaticLib___closed__1));
v___x_733_ = 1;
if (v_thin_725_ == 0)
{
v___y_735_ = v___x_732_;
goto v___jp_734_;
}
else
{
lean_object* v___x_759_; 
v___x_759_ = lean_obj_once(&l_Lake_compileStaticLib___closed__3, &l_Lake_compileStaticLib___closed__3_once, _init_l_Lake_compileStaticLib___closed__3);
v___y_735_ = v___x_759_;
goto v___jp_734_;
}
v___jp_734_:
{
size_t v_sz_736_; size_t v___x_737_; lean_object* v___x_738_; lean_object* v___x_739_; 
v_sz_736_ = lean_array_size(v_oFiles_723_);
v___x_737_ = ((size_t)0ULL);
v___x_738_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(v_sz_736_, v___x_737_, v_oFiles_723_);
lean_inc_ref(v_libFile_722_);
v___x_739_ = l_Lake_mkArgs(v_libFile_722_, v___x_738_, v_a_726_);
lean_dec_ref(v___x_738_);
if (lean_ptr_tag(v___x_739_) == 0)
{
lean_object* v_a_740_; lean_object* v_a_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; uint8_t v___x_747_; lean_object* v___x_748_; lean_object* v___x_749_; 
v_a_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_a_740_);
v_a_741_ = lean_ctor_get(v___x_739_, 1);
lean_inc(v_a_741_);
lean_dec_ref_known(v___x_739_, 2);
lean_inc_ref(v___y_735_);
v___x_742_ = lean_array_push(v___y_735_, v_libFile_722_);
v___x_743_ = l_Array_append___redArg(v___x_742_, v_a_740_);
lean_dec(v_a_740_);
v___x_744_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_745_ = lean_box(0);
v___x_746_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_747_ = 0;
v___x_748_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_748_, 0, v___x_744_);
lean_ctor_set(v___x_748_, 1, v_ar_724_);
lean_ctor_set(v___x_748_, 2, v___x_743_);
lean_ctor_set(v___x_748_, 3, v___x_745_);
lean_ctor_set(v___x_748_, 4, v___x_746_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*5, v___x_733_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*5 + 1, v___x_747_);
v___x_749_ = l_Lake_proc(v___x_748_, v___x_747_, v___x_745_, v_a_741_);
return v___x_749_;
}
else
{
lean_object* v_a_750_; lean_object* v_a_751_; lean_object* v___x_753_; uint8_t v_isShared_754_; uint8_t v_isSharedCheck_758_; 
lean_dec_ref(v_ar_724_);
lean_dec_ref(v_libFile_722_);
v_a_750_ = lean_ctor_get(v___x_739_, 0);
v_a_751_ = lean_ctor_get(v___x_739_, 1);
v_isSharedCheck_758_ = !lean_is_exclusive(v___x_739_);
if (v_isSharedCheck_758_ == 0)
{
v___x_753_ = v___x_739_;
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
else
{
lean_inc(v_a_751_);
lean_inc(v_a_750_);
lean_dec(v___x_739_);
v___x_753_ = lean_box(0);
v_isShared_754_ = v_isSharedCheck_758_;
goto v_resetjp_752_;
}
v_resetjp_752_:
{
lean_object* v___x_756_; 
if (v_isShared_754_ == 0)
{
v___x_756_ = v___x_753_;
goto v_reusejp_755_;
}
else
{
lean_object* v_reuseFailAlloc_757_; 
v_reuseFailAlloc_757_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_757_, 0, v_a_750_);
lean_ctor_set(v_reuseFailAlloc_757_, 1, v_a_751_);
v___x_756_ = v_reuseFailAlloc_757_;
goto v_reusejp_755_;
}
v_reusejp_755_:
{
return v___x_756_;
}
}
}
}
}
else
{
lean_object* v___x_760_; uint8_t v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; lean_object* v___x_764_; lean_object* v___x_765_; 
lean_dec_ref(v_ar_724_);
lean_dec_ref(v_oFiles_723_);
lean_dec_ref(v_libFile_722_);
v___x_760_ = lean_io_error_to_string(v___y_730_);
v___x_761_ = 3;
v___x_762_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_762_, 0, v___x_760_);
lean_ctor_set_uint8(v___x_762_, sizeof(void*)*1, v___x_761_);
v___x_763_ = lean_array_get_size(v_a_726_);
v___x_764_ = lean_array_push(v_a_726_, v___x_762_);
v___x_765_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_765_, 0, v___x_763_);
lean_ctor_set(v___x_765_, 1, v___x_764_);
return v___x_765_;
}
}
else
{
lean_object* v___x_766_; uint8_t v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
lean_dec_ref(v_ar_724_);
lean_dec_ref(v_oFiles_723_);
lean_dec_ref(v_libFile_722_);
v___x_766_ = lean_io_error_to_string(v___y_728_);
v___x_767_ = 3;
v___x_768_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_768_, 0, v___x_766_);
lean_ctor_set_uint8(v___x_768_, sizeof(void*)*1, v___x_767_);
v___x_769_ = lean_array_get_size(v_a_726_);
v___x_770_ = lean_array_push(v_a_726_, v___x_768_);
v___x_771_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_771_, 0, v___x_769_);
lean_ctor_set(v___x_771_, 1, v___x_770_);
return v___x_771_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileStaticLib___boxed(lean_object* v_libFile_772_, lean_object* v_oFiles_773_, lean_object* v_ar_774_, lean_object* v_thin_775_, lean_object* v_a_776_, lean_object* v_a_777_){
_start:
{
uint8_t v_thin_boxed_778_; lean_object* v_res_779_; 
v_thin_boxed_778_ = lean_unbox(v_thin_775_);
v_res_779_ = l_Lake_compileStaticLib(v_libFile_772_, v_oFiles_773_, v_ar_774_, v_thin_boxed_778_, v_a_776_);
return v_res_779_;
}
}
static lean_object* _init_l_Lake_compileSharedLib___closed__1(void){
_start:
{
lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; 
v___x_781_ = ((lean_object*)(l_Lake_compileSharedLib___closed__0));
v___x_782_ = lean_unsigned_to_nat(3u);
v___x_783_ = lean_mk_empty_array_with_capacity(v___x_782_);
v___x_784_ = lean_array_push(v___x_783_, v___x_781_);
return v___x_784_;
}
}
static lean_object* _init_l_Lake_compileSharedLib___closed__2(void){
_start:
{
lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; 
v___x_785_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_786_ = lean_obj_once(&l_Lake_compileSharedLib___closed__1, &l_Lake_compileSharedLib___closed__1_once, _init_l_Lake_compileSharedLib___closed__1);
v___x_787_ = lean_array_push(v___x_786_, v___x_785_);
return v___x_787_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileSharedLib(lean_object* v_libFile_789_, lean_object* v_linkArgs_790_, lean_object* v_linker_791_, lean_object* v_macosxDeploymentTarget_x3f_792_, lean_object* v_a_793_){
_start:
{
lean_object* v___y_795_; uint8_t v___y_796_; 
lean_inc_ref(v_libFile_789_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_libFile_789_);
v___y_795_ = _res.v0;
v___y_796_ = _res.v1;
}
if (v___y_796_ == 0)
{
lean_object* v___x_797_; 
lean_dec(v___y_795_);
lean_inc_ref(v_libFile_789_);
v___x_797_ = l_Lake_mkArgs(v_libFile_789_, v_linkArgs_790_, v_a_793_);
if (lean_ptr_tag(v___x_797_) == 0)
{
lean_object* v_a_798_; lean_object* v_a_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___y_806_; 
v_a_798_ = lean_ctor_get(v___x_797_, 0);
lean_inc(v_a_798_);
v_a_799_ = lean_ctor_get(v___x_797_, 1);
lean_inc(v_a_799_);
lean_dec_ref_known(v___x_797_, 2);
v___x_800_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_801_ = lean_obj_once(&l_Lake_compileSharedLib___closed__2, &l_Lake_compileSharedLib___closed__2_once, _init_l_Lake_compileSharedLib___closed__2);
v___x_802_ = lean_array_push(v___x_801_, v_libFile_789_);
v___x_803_ = l_Array_append___redArg(v___x_802_, v_a_798_);
lean_dec(v_a_798_);
v___x_804_ = lean_box(0);
if (!lean_is_scalar(v_macosxDeploymentTarget_x3f_792_))
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; 
v___x_812_ = ((lean_object*)(l_Lake_compileSharedLib___closed__3));
v___x_813_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_813_, 0, v___x_812_);
lean_ctor_set(v___x_813_, 1, v_macosxDeploymentTarget_x3f_792_);
v___x_814_ = lean_unsigned_to_nat(1u);
v___x_815_ = lean_mk_empty_array_with_capacity(v___x_814_);
v___x_816_ = lean_array_push(v___x_815_, v___x_813_);
v___y_806_ = v___x_816_;
goto v___jp_805_;
}
else
{
lean_object* v___x_811_; 
v___x_811_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___y_806_ = v___x_811_;
goto v___jp_805_;
}
v___jp_805_:
{
uint8_t v___x_807_; uint8_t v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; 
v___x_807_ = 1;
v___x_808_ = 0;
v___x_809_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_809_, 0, v___x_800_);
lean_ctor_set(v___x_809_, 1, v_linker_791_);
lean_ctor_set(v___x_809_, 2, v___x_803_);
lean_ctor_set(v___x_809_, 3, v___x_804_);
lean_ctor_set(v___x_809_, 4, v___y_806_);
lean_ctor_set_uint8(v___x_809_, sizeof(void*)*5, v___x_807_);
lean_ctor_set_uint8(v___x_809_, sizeof(void*)*5 + 1, v___x_808_);
v___x_810_ = l_Lake_proc(v___x_809_, v___x_808_, v___x_804_, v_a_799_);
return v___x_810_;
}
}
else
{
lean_object* v_a_817_; lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_825_; 
lean_dec(v_macosxDeploymentTarget_x3f_792_);
lean_dec_ref(v_linker_791_);
lean_dec_ref(v_libFile_789_);
v_a_817_ = lean_ctor_get(v___x_797_, 0);
v_a_818_ = lean_ctor_get(v___x_797_, 1);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_797_);
if (v_isSharedCheck_825_ == 0)
{
v___x_820_ = v___x_797_;
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_inc(v_a_817_);
lean_dec(v___x_797_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___x_823_; 
if (v_isShared_821_ == 0)
{
v___x_823_ = v___x_820_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_a_817_);
lean_ctor_set(v_reuseFailAlloc_824_, 1, v_a_818_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
}
else
{
lean_object* v___x_826_; uint8_t v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
lean_dec(v_macosxDeploymentTarget_x3f_792_);
lean_dec_ref(v_linker_791_);
lean_dec_ref(v_libFile_789_);
v___x_826_ = lean_io_error_to_string(v___y_795_);
v___x_827_ = 3;
v___x_828_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_828_, 0, v___x_826_);
lean_ctor_set_uint8(v___x_828_, sizeof(void*)*1, v___x_827_);
v___x_829_ = lean_array_get_size(v_a_793_);
v___x_830_ = lean_array_push(v_a_793_, v___x_828_);
v___x_831_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_831_, 0, v___x_829_);
lean_ctor_set(v___x_831_, 1, v___x_830_);
return v___x_831_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileSharedLib___boxed(lean_object* v_libFile_832_, lean_object* v_linkArgs_833_, lean_object* v_linker_834_, lean_object* v_macosxDeploymentTarget_x3f_835_, lean_object* v_a_836_, lean_object* v_a_837_){
_start:
{
lean_object* v_res_838_; 
v_res_838_ = l_Lake_compileSharedLib(v_libFile_832_, v_linkArgs_833_, v_linker_834_, v_macosxDeploymentTarget_x3f_835_, v_a_836_);
lean_dec_ref(v_linkArgs_833_);
return v_res_838_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileExe(lean_object* v_binFile_839_, lean_object* v_linkArgs_840_, lean_object* v_linker_841_, lean_object* v_macosxDeploymentTarget_x3f_842_, lean_object* v_a_843_){
_start:
{
lean_object* v___y_845_; uint8_t v___y_846_; 
lean_inc_ref(v_binFile_839_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_binFile_839_);
v___y_845_ = _res.v0;
v___y_846_ = _res.v1;
}
if (v___y_846_ == 0)
{
lean_object* v___x_847_; 
lean_dec(v___y_845_);
lean_inc_ref(v_binFile_839_);
v___x_847_ = l_Lake_mkArgs(v_binFile_839_, v_linkArgs_840_, v_a_843_);
if (lean_ptr_tag(v___x_847_) == 0)
{
lean_object* v_a_848_; lean_object* v_a_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; lean_object* v___x_856_; lean_object* v___y_858_; 
v_a_848_ = lean_ctor_get(v___x_847_, 0);
lean_inc(v_a_848_);
v_a_849_ = lean_ctor_get(v___x_847_, 1);
lean_inc(v_a_849_);
lean_dec_ref_known(v___x_847_, 2);
v___x_850_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_851_ = lean_unsigned_to_nat(2u);
v___x_852_ = lean_mk_empty_array_with_capacity(v___x_851_);
lean_dec_ref(v___x_852_);
v___x_853_ = lean_obj_once(&l_Lake_compileLeanModule___closed__13, &l_Lake_compileLeanModule___closed__13_once, _init_l_Lake_compileLeanModule___closed__13);
v___x_854_ = lean_array_push(v___x_853_, v_binFile_839_);
v___x_855_ = l_Array_append___redArg(v___x_854_, v_a_848_);
lean_dec(v_a_848_);
v___x_856_ = lean_box(0);
if (!lean_is_scalar(v_macosxDeploymentTarget_x3f_842_))
{
lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v___x_864_ = ((lean_object*)(l_Lake_compileSharedLib___closed__3));
v___x_865_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_865_, 0, v___x_864_);
lean_ctor_set(v___x_865_, 1, v_macosxDeploymentTarget_x3f_842_);
v___x_866_ = lean_unsigned_to_nat(1u);
v___x_867_ = lean_mk_empty_array_with_capacity(v___x_866_);
v___x_868_ = lean_array_push(v___x_867_, v___x_865_);
v___y_858_ = v___x_868_;
goto v___jp_857_;
}
else
{
lean_object* v___x_863_; 
v___x_863_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___y_858_ = v___x_863_;
goto v___jp_857_;
}
v___jp_857_:
{
uint8_t v___x_859_; uint8_t v___x_860_; lean_object* v___x_861_; lean_object* v___x_862_; 
v___x_859_ = 1;
v___x_860_ = 0;
v___x_861_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_861_, 0, v___x_850_);
lean_ctor_set(v___x_861_, 1, v_linker_841_);
lean_ctor_set(v___x_861_, 2, v___x_855_);
lean_ctor_set(v___x_861_, 3, v___x_856_);
lean_ctor_set(v___x_861_, 4, v___y_858_);
lean_ctor_set_uint8(v___x_861_, sizeof(void*)*5, v___x_859_);
lean_ctor_set_uint8(v___x_861_, sizeof(void*)*5 + 1, v___x_860_);
v___x_862_ = l_Lake_proc(v___x_861_, v___x_860_, v___x_856_, v_a_849_);
return v___x_862_;
}
}
else
{
lean_object* v_a_869_; lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_877_; 
lean_dec(v_macosxDeploymentTarget_x3f_842_);
lean_dec_ref(v_linker_841_);
lean_dec_ref(v_binFile_839_);
v_a_869_ = lean_ctor_get(v___x_847_, 0);
v_a_870_ = lean_ctor_get(v___x_847_, 1);
v_isSharedCheck_877_ = !lean_is_exclusive(v___x_847_);
if (v_isSharedCheck_877_ == 0)
{
v___x_872_ = v___x_847_;
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_inc(v_a_869_);
lean_dec(v___x_847_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_a_869_);
lean_ctor_set(v_reuseFailAlloc_876_, 1, v_a_870_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
}
else
{
lean_object* v___x_878_; uint8_t v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
lean_dec(v_macosxDeploymentTarget_x3f_842_);
lean_dec_ref(v_linker_841_);
lean_dec_ref(v_binFile_839_);
v___x_878_ = lean_io_error_to_string(v___y_845_);
v___x_879_ = 3;
v___x_880_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_880_, 0, v___x_878_);
lean_ctor_set_uint8(v___x_880_, sizeof(void*)*1, v___x_879_);
v___x_881_ = lean_array_get_size(v_a_843_);
v___x_882_ = lean_array_push(v_a_843_, v___x_880_);
v___x_883_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_883_, 0, v___x_881_);
lean_ctor_set(v___x_883_, 1, v___x_882_);
return v___x_883_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileExe___boxed(lean_object* v_binFile_884_, lean_object* v_linkArgs_885_, lean_object* v_linker_886_, lean_object* v_macosxDeploymentTarget_x3f_887_, lean_object* v_a_888_, lean_object* v_a_889_){
_start:
{
lean_object* v_res_890_; 
v_res_890_ = l_Lake_compileExe(v_binFile_884_, v_linkArgs_885_, v_linker_886_, v_macosxDeploymentTarget_x3f_887_, v_a_888_);
lean_dec_ref(v_linkArgs_885_);
return v_res_890_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1(void){
_start:
{
lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_892_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__0));
v___x_893_ = lean_unsigned_to_nat(2u);
v___x_894_ = lean_mk_empty_array_with_capacity(v___x_893_);
v___x_895_ = lean_array_push(v___x_894_, v___x_892_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(lean_object* v_as_896_, size_t v_i_897_, size_t v_stop_898_, lean_object* v_b_899_){
_start:
{
uint8_t v___x_900_; 
v___x_900_ = lean_usize_dec_eq(v_i_897_, v_stop_898_);
if (v___x_900_ == 0)
{
lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; size_t v___x_905_; size_t v___x_906_; 
v___x_901_ = lean_array_uget_borrowed(v_as_896_, v_i_897_);
v___x_902_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1);
lean_inc(v___x_901_);
v___x_903_ = lean_array_push(v___x_902_, v___x_901_);
v___x_904_ = l_Array_append___redArg(v_b_899_, v___x_903_);
lean_dec_ref(v___x_903_);
v___x_905_ = ((size_t)1ULL);
v___x_906_ = lean_usize_add(v_i_897_, v___x_905_);
v_i_897_ = v___x_906_;
v_b_899_ = v___x_904_;
goto _start;
}
else
{
return v_b_899_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___boxed(lean_object* v_as_908_, lean_object* v_i_909_, lean_object* v_stop_910_, lean_object* v_b_911_){
_start:
{
size_t v_i_boxed_912_; size_t v_stop_boxed_913_; lean_object* v_res_914_; 
v_i_boxed_912_ = lean_unbox_usize(v_i_909_);
lean_dec(v_i_909_);
v_stop_boxed_913_ = lean_unbox_usize(v_stop_910_);
lean_dec(v_stop_910_);
v_res_914_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(v_as_908_, v_i_boxed_912_, v_stop_boxed_913_, v_b_911_);
lean_dec_ref(v_as_908_);
return v_res_914_;
}
}
static lean_object* _init_l_Lake_download___closed__6(void){
_start:
{
lean_object* v___x_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_921_ = ((lean_object*)(l_Lake_download___closed__2));
v___x_922_ = lean_unsigned_to_nat(7u);
v___x_923_ = lean_mk_empty_array_with_capacity(v___x_922_);
v___x_924_ = lean_array_push(v___x_923_, v___x_921_);
return v___x_924_;
}
}
static lean_object* _init_l_Lake_download___closed__7(void){
_start:
{
lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; 
v___x_925_ = ((lean_object*)(l_Lake_download___closed__3));
v___x_926_ = lean_obj_once(&l_Lake_download___closed__6, &l_Lake_download___closed__6_once, _init_l_Lake_download___closed__6);
v___x_927_ = lean_array_push(v___x_926_, v___x_925_);
return v___x_927_;
}
}
static lean_object* _init_l_Lake_download___closed__8(void){
_start:
{
lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v___x_928_ = ((lean_object*)(l_Lake_download___closed__4));
v___x_929_ = lean_obj_once(&l_Lake_download___closed__7, &l_Lake_download___closed__7_once, _init_l_Lake_download___closed__7);
v___x_930_ = lean_array_push(v___x_929_, v___x_928_);
return v___x_930_;
}
}
static lean_object* _init_l_Lake_download___closed__9(void){
_start:
{
lean_object* v___x_931_; lean_object* v___x_932_; lean_object* v___x_933_; 
v___x_931_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_932_ = lean_obj_once(&l_Lake_download___closed__8, &l_Lake_download___closed__8_once, _init_l_Lake_download___closed__8);
v___x_933_ = lean_array_push(v___x_932_, v___x_931_);
return v___x_933_;
}
}
LEAN_EXPORT lean_object* l_Lake_download(lean_object* v_url_934_, lean_object* v_file_935_, lean_object* v_headers_936_, lean_object* v_a_937_){
_start:
{
lean_object* v___y_940_; lean_object* v_val_941_; lean_object* v___y_949_; uint8_t v___y_950_; 
lean_inc_ref(v_file_935_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_file_935_);
v___y_949_ = _res.v0;
v___y_950_ = _res.v1;
}
if (v___y_950_ == 0)
{
lean_object* v___y_951_; uint8_t v___y_952_; 
lean_dec(v___y_949_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_file_935_);
v___y_951_ = _res.v0;
v___y_952_ = _res.v1;
}
if (v___y_952_ == 0)
{
lean_object* v___y_954_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; uint8_t v___x_966_; 
lean_dec(v___y_951_);
v___x_959_ = ((lean_object*)(l_Lake_download___closed__5));
v___x_960_ = lean_obj_once(&l_Lake_download___closed__9, &l_Lake_download___closed__9_once, _init_l_Lake_download___closed__9);
v___x_961_ = lean_array_push(v___x_960_, v_file_935_);
v___x_962_ = lean_array_push(v___x_961_, v___x_959_);
v___x_963_ = lean_array_push(v___x_962_, v_url_934_);
v___x_964_ = lean_unsigned_to_nat(0u);
v___x_965_ = lean_array_get_size(v_headers_936_);
v___x_966_ = lean_nat_dec_lt(v___x_964_, v___x_965_);
if (v___x_966_ == 0)
{
v___y_954_ = v___x_963_;
goto v___jp_953_;
}
else
{
size_t v___x_967_; size_t v___x_968_; lean_object* v___x_969_; 
v___x_967_ = ((size_t)0ULL);
v___x_968_ = lean_usize_of_nat(v___x_965_);
v___x_969_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(v_headers_936_, v___x_967_, v___x_968_, v___x_963_);
v___y_954_ = v___x_969_;
goto v___jp_953_;
}
v___jp_953_:
{
lean_object* v___x_955_; lean_object* v___x_956_; 
v___x_955_ = ((lean_object*)(l_Lake_download___closed__0));
v___x_956_ = lean_io_getenv(v___x_955_);
if (!lean_is_scalar(v___x_956_))
{
lean_object* v_val_958_; 
v_val_958_ = lean_ctor_get(v___x_956_, 0);
lean_inc(v_val_958_);
lean_dec_ref_known(v___x_956_, 1);
v___y_940_ = v___y_954_;
v_val_941_ = v_val_958_;
goto v___jp_939_;
}
else
{
lean_object* v___x_957_; 
v___x_957_ = ((lean_object*)(l_Lake_download___closed__1));
v___y_940_ = v___y_954_;
v_val_941_ = v___x_957_;
goto v___jp_939_;
}
}
}
else
{
lean_object* v___x_970_; uint8_t v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
lean_dec_ref(v_file_935_);
lean_dec_ref(v_url_934_);
v___x_970_ = lean_io_error_to_string(v___y_951_);
v___x_971_ = 3;
v___x_972_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_972_, 0, v___x_970_);
lean_ctor_set_uint8(v___x_972_, sizeof(void*)*1, v___x_971_);
v___x_973_ = lean_array_get_size(v_a_937_);
v___x_974_ = lean_array_push(v_a_937_, v___x_972_);
v___x_975_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_975_, 0, v___x_973_);
lean_ctor_set(v___x_975_, 1, v___x_974_);
return v___x_975_;
}
}
else
{
lean_object* v___x_976_; uint8_t v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; 
lean_dec_ref(v_file_935_);
lean_dec_ref(v_url_934_);
v___x_976_ = lean_io_error_to_string(v___y_949_);
v___x_977_ = 3;
v___x_978_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_978_, 0, v___x_976_);
lean_ctor_set_uint8(v___x_978_, sizeof(void*)*1, v___x_977_);
v___x_979_ = lean_array_get_size(v_a_937_);
v___x_980_ = lean_array_push(v_a_937_, v___x_978_);
v___x_981_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_981_, 0, v___x_979_);
lean_ctor_set(v___x_981_, 1, v___x_980_);
return v___x_981_;
}
v___jp_939_:
{
lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; uint8_t v___x_945_; uint8_t v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_942_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_943_ = lean_box(0);
v___x_944_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_945_ = 1;
v___x_946_ = 0;
v___x_947_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_947_, 0, v___x_942_);
lean_ctor_set(v___x_947_, 1, v_val_941_);
lean_ctor_set(v___x_947_, 2, v___y_940_);
lean_ctor_set(v___x_947_, 3, v___x_943_);
lean_ctor_set(v___x_947_, 4, v___x_944_);
lean_ctor_set_uint8(v___x_947_, sizeof(void*)*5, v___x_945_);
lean_ctor_set_uint8(v___x_947_, sizeof(void*)*5 + 1, v___x_946_);
v___x_948_ = l_Lake_proc(v___x_947_, v___x_945_, v___x_943_, v_a_937_);
return v___x_948_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_download___boxed(lean_object* v_url_982_, lean_object* v_file_983_, lean_object* v_headers_984_, lean_object* v_a_985_, lean_object* v_a_986_){
_start:
{
lean_object* v_res_987_; 
v_res_987_ = l_Lake_download(v_url_982_, v_file_983_, v_headers_984_, v_a_985_);
lean_dec_ref(v_headers_984_);
return v_res_987_;
}
}
LEAN_EXPORT lean_object* l_Lake_untar(lean_object* v_file_992_, lean_object* v_dir_993_, uint8_t v_gzip_994_, lean_object* v_a_995_){
_start:
{
lean_object* v_opts_998_; lean_object* v___y_999_; lean_object* v___y_1017_; uint8_t v___y_1018_; 
lean_inc_ref(v_dir_993_);
{
struct lean_results_1 _res = l_IO_FS_createDirAll(v_dir_993_);
v___y_1017_ = _res.v0;
v___y_1018_ = _res.v1;
}
if (v___y_1018_ == 0)
{
lean_dec(v___y_1017_);
if (v_gzip_994_ == 0)
{
lean_object* v___x_1019_; 
v___x_1019_ = ((lean_object*)(l_Lake_untar___closed__2));
v_opts_998_ = v___x_1019_;
v___y_999_ = v_a_995_;
goto v___jp_997_;
}
else
{
lean_object* v___x_1020_; 
v___x_1020_ = ((lean_object*)(l_Lake_untar___closed__3));
v_opts_998_ = v___x_1020_;
v___y_999_ = v_a_995_;
goto v___jp_997_;
}
}
else
{
lean_object* v___x_1021_; uint8_t v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; 
lean_dec_ref(v_dir_993_);
lean_dec_ref(v_file_992_);
v___x_1021_ = lean_io_error_to_string(v___y_1017_);
v___x_1022_ = 3;
v___x_1023_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1023_, 0, v___x_1021_);
lean_ctor_set_uint8(v___x_1023_, sizeof(void*)*1, v___x_1022_);
v___x_1024_ = lean_array_get_size(v_a_995_);
v___x_1025_ = lean_array_push(v_a_995_, v___x_1023_);
v___x_1026_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
return v___x_1026_;
}
v___jp_997_:
{
lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; uint8_t v___x_1013_; uint8_t v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; 
v___x_1000_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_1001_ = ((lean_object*)(l_Lake_untar___closed__0));
v___x_1002_ = ((lean_object*)(l_Lake_download___closed__4));
v___x_1003_ = ((lean_object*)(l_Lake_untar___closed__1));
v___x_1004_ = lean_unsigned_to_nat(5u);
v___x_1005_ = lean_mk_empty_array_with_capacity(v___x_1004_);
lean_inc_ref(v_opts_998_);
v___x_1006_ = lean_array_push(v___x_1005_, v_opts_998_);
v___x_1007_ = lean_array_push(v___x_1006_, v___x_1002_);
v___x_1008_ = lean_array_push(v___x_1007_, v_file_992_);
v___x_1009_ = lean_array_push(v___x_1008_, v___x_1003_);
v___x_1010_ = lean_array_push(v___x_1009_, v_dir_993_);
v___x_1011_ = lean_box(0);
v___x_1012_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_1013_ = 1;
v___x_1014_ = 0;
v___x_1015_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1015_, 0, v___x_1000_);
lean_ctor_set(v___x_1015_, 1, v___x_1001_);
lean_ctor_set(v___x_1015_, 2, v___x_1010_);
lean_ctor_set(v___x_1015_, 3, v___x_1011_);
lean_ctor_set(v___x_1015_, 4, v___x_1012_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*5, v___x_1013_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*5 + 1, v___x_1014_);
v___x_1016_ = l_Lake_proc(v___x_1015_, v___x_1013_, v___x_1011_, v___y_999_);
return v___x_1016_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_untar___boxed(lean_object* v_file_1027_, lean_object* v_dir_1028_, lean_object* v_gzip_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_){
_start:
{
uint8_t v_gzip_boxed_1032_; lean_object* v_res_1033_; 
v_gzip_boxed_1032_ = lean_unbox(v_gzip_1029_);
v_res_1033_ = l_Lake_untar(v_file_1027_, v_dir_1028_, v_gzip_boxed_1032_, v_a_1030_);
return v_res_1033_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(lean_object* v_as_1035_, size_t v_sz_1036_, size_t v_i_1037_, lean_object* v_b_1038_, lean_object* v___y_1039_){
_start:
{
uint8_t v___x_1041_; 
v___x_1041_ = lean_usize_dec_lt(v_i_1037_, v_sz_1036_);
if (v___x_1041_ == 0)
{
lean_object* v___x_1042_; 
v___x_1042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1042_, 0, v_b_1038_);
lean_ctor_set(v___x_1042_, 1, v___y_1039_);
return v___x_1042_;
}
else
{
lean_object* v_a_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; lean_object* v___x_1046_; size_t v___x_1047_; size_t v___x_1048_; 
v_a_1043_ = lean_array_uget_borrowed(v_as_1035_, v_i_1037_);
v___x_1044_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___closed__0));
v___x_1045_ = lean_string_append(v___x_1044_, v_a_1043_);
v___x_1046_ = lean_array_push(v_b_1038_, v___x_1045_);
v___x_1047_ = ((size_t)1ULL);
v___x_1048_ = lean_usize_add(v_i_1037_, v___x_1047_);
v_i_1037_ = v___x_1048_;
v_b_1038_ = v___x_1046_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___boxed(lean_object* v_as_1050_, lean_object* v_sz_1051_, lean_object* v_i_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_){
_start:
{
size_t v_sz_boxed_1056_; size_t v_i_boxed_1057_; lean_object* v_res_1058_; 
v_sz_boxed_1056_ = lean_unbox_usize(v_sz_1051_);
lean_dec(v_sz_1051_);
v_i_boxed_1057_ = lean_unbox_usize(v_i_1052_);
lean_dec(v_i_1052_);
v_res_1058_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(v_as_1050_, v_sz_boxed_1056_, v_i_boxed_1057_, v_b_1053_, v___y_1054_);
lean_dec_ref(v_as_1050_);
return v_res_1058_;
}
}
static lean_object* _init_l_Lake_tar___closed__1(void){
_start:
{
lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1060_ = ((lean_object*)(l_Lake_download___closed__4));
v___x_1061_ = lean_unsigned_to_nat(5u);
v___x_1062_ = lean_mk_empty_array_with_capacity(v___x_1061_);
v___x_1063_ = lean_array_push(v___x_1062_, v___x_1060_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lake_tar___closed__10(void){
_start:
{
lean_object* v___x_1081_; lean_object* v___x_1082_; lean_object* v___x_1083_; 
v___x_1081_ = ((lean_object*)(l_Lake_tar___closed__9));
v___x_1082_ = ((lean_object*)(l_Lake_tar___closed__8));
v___x_1083_ = lean_array_push(v___x_1082_, v___x_1081_);
return v___x_1083_;
}
}
LEAN_EXPORT lean_object* l_Lake_tar(lean_object* v_dir_1084_, lean_object* v_file_1085_, uint8_t v_gzip_1086_, lean_object* v_excludePaths_1087_, lean_object* v_a_1088_){
_start:
{
lean_object* v___y_1091_; lean_object* v___y_1092_; lean_object* v___y_1093_; lean_object* v___y_1094_; lean_object* v___y_1095_; uint8_t v___y_1096_; lean_object* v___y_1097_; lean_object* v_args_1103_; lean_object* v___y_1104_; lean_object* v___y_1134_; uint8_t v___y_1135_; 
lean_inc_ref(v_file_1085_);
{
struct lean_results_1 _res = l_Lake_createParentDirs(v_file_1085_);
v___y_1134_ = _res.v0;
v___y_1135_ = _res.v1;
}
if (v___y_1135_ == 0)
{
lean_object* v___x_1136_; 
lean_dec(v___y_1134_);
v___x_1136_ = ((lean_object*)(l_Lake_tar___closed__8));
if (v_gzip_1086_ == 0)
{
v_args_1103_ = v___x_1136_;
v___y_1104_ = v_a_1088_;
goto v___jp_1102_;
}
else
{
lean_object* v___x_1137_; 
v___x_1137_ = lean_obj_once(&l_Lake_tar___closed__10, &l_Lake_tar___closed__10_once, _init_l_Lake_tar___closed__10);
v_args_1103_ = v___x_1137_;
v___y_1104_ = v_a_1088_;
goto v___jp_1102_;
}
}
else
{
lean_object* v___x_1138_; uint8_t v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; 
lean_dec_ref(v_file_1085_);
lean_dec_ref(v_dir_1084_);
v___x_1138_ = lean_io_error_to_string(v___y_1134_);
v___x_1139_ = 3;
v___x_1140_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1140_, 0, v___x_1138_);
lean_ctor_set_uint8(v___x_1140_, sizeof(void*)*1, v___x_1139_);
v___x_1141_ = lean_array_get_size(v_a_1088_);
v___x_1142_ = lean_array_push(v_a_1088_, v___x_1140_);
v___x_1143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1143_, 0, v___x_1141_);
lean_ctor_set(v___x_1143_, 1, v___x_1142_);
return v___x_1143_;
}
v___jp_1090_:
{
uint8_t v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; 
v___x_1098_ = 0;
lean_inc_ref(v___y_1097_);
lean_inc(v___y_1094_);
lean_inc_ref(v___y_1093_);
lean_inc_ref(v___y_1092_);
v___x_1099_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1099_, 0, v___y_1092_);
lean_ctor_set(v___x_1099_, 1, v___y_1093_);
lean_ctor_set(v___x_1099_, 2, v___y_1091_);
lean_ctor_set(v___x_1099_, 3, v___y_1094_);
lean_ctor_set(v___x_1099_, 4, v___y_1097_);
lean_ctor_set_uint8(v___x_1099_, sizeof(void*)*5, v___y_1096_);
lean_ctor_set_uint8(v___x_1099_, sizeof(void*)*5 + 1, v___x_1098_);
v___x_1100_ = lean_box(0);
v___x_1101_ = l_Lake_proc(v___x_1099_, v___y_1096_, v___x_1100_, v___y_1095_);
return v___x_1101_;
}
v___jp_1102_:
{
size_t v_sz_1105_; size_t v___x_1106_; lean_object* v___x_1107_; 
v_sz_1105_ = lean_array_size(v_excludePaths_1087_);
v___x_1106_ = ((size_t)0ULL);
lean_inc_ref(v_args_1103_);
v___x_1107_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(v_excludePaths_1087_, v_sz_1105_, v___x_1106_, v_args_1103_, v___y_1104_);
if (lean_ptr_tag(v___x_1107_) == 0)
{
lean_object* v_a_1108_; lean_object* v_a_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; lean_object* v___x_1120_; uint8_t v___x_1121_; uint8_t v___x_1122_; 
v_a_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_a_1108_);
v_a_1109_ = lean_ctor_get(v___x_1107_, 1);
lean_inc(v_a_1109_);
lean_dec_ref_known(v___x_1107_, 2);
v___x_1110_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_1111_ = ((lean_object*)(l_Lake_untar___closed__0));
v___x_1112_ = ((lean_object*)(l_Lake_untar___closed__1));
v___x_1113_ = ((lean_object*)(l_Lake_tar___closed__0));
v___x_1114_ = lean_obj_once(&l_Lake_tar___closed__1, &l_Lake_tar___closed__1_once, _init_l_Lake_tar___closed__1);
v___x_1115_ = lean_array_push(v___x_1114_, v_file_1085_);
v___x_1116_ = lean_array_push(v___x_1115_, v___x_1112_);
v___x_1117_ = lean_array_push(v___x_1116_, v_dir_1084_);
v___x_1118_ = lean_array_push(v___x_1117_, v___x_1113_);
v___x_1119_ = l_Array_append___redArg(v_a_1108_, v___x_1118_);
lean_dec_ref(v___x_1118_);
v___x_1120_ = lean_box(0);
v___x_1121_ = l_System_Platform_isOSX;
v___x_1122_ = 1;
if (v___x_1121_ == 0)
{
lean_object* v___x_1123_; 
v___x_1123_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___y_1091_ = v___x_1119_;
v___y_1092_ = v___x_1110_;
v___y_1093_ = v___x_1111_;
v___y_1094_ = v___x_1120_;
v___y_1095_ = v_a_1109_;
v___y_1096_ = v___x_1122_;
v___y_1097_ = v___x_1123_;
goto v___jp_1090_;
}
else
{
lean_object* v___x_1124_; 
v___x_1124_ = ((lean_object*)(l_Lake_tar___closed__6));
v___y_1091_ = v___x_1119_;
v___y_1092_ = v___x_1110_;
v___y_1093_ = v___x_1111_;
v___y_1094_ = v___x_1120_;
v___y_1095_ = v_a_1109_;
v___y_1096_ = v___x_1122_;
v___y_1097_ = v___x_1124_;
goto v___jp_1090_;
}
}
else
{
lean_object* v_a_1125_; lean_object* v_a_1126_; lean_object* v___x_1128_; uint8_t v_isShared_1129_; uint8_t v_isSharedCheck_1133_; 
lean_dec_ref(v_file_1085_);
lean_dec_ref(v_dir_1084_);
v_a_1125_ = lean_ctor_get(v___x_1107_, 0);
v_a_1126_ = lean_ctor_get(v___x_1107_, 1);
v_isSharedCheck_1133_ = !lean_is_exclusive(v___x_1107_);
if (v_isSharedCheck_1133_ == 0)
{
v___x_1128_ = v___x_1107_;
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
else
{
lean_inc(v_a_1126_);
lean_inc(v_a_1125_);
lean_dec(v___x_1107_);
v___x_1128_ = lean_box(0);
v_isShared_1129_ = v_isSharedCheck_1133_;
goto v_resetjp_1127_;
}
v_resetjp_1127_:
{
lean_object* v___x_1131_; 
if (v_isShared_1129_ == 0)
{
v___x_1131_ = v___x_1128_;
goto v_reusejp_1130_;
}
else
{
lean_object* v_reuseFailAlloc_1132_; 
v_reuseFailAlloc_1132_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1132_, 0, v_a_1125_);
lean_ctor_set(v_reuseFailAlloc_1132_, 1, v_a_1126_);
v___x_1131_ = v_reuseFailAlloc_1132_;
goto v_reusejp_1130_;
}
v_reusejp_1130_:
{
return v___x_1131_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_tar___boxed(lean_object* v_dir_1144_, lean_object* v_file_1145_, lean_object* v_gzip_1146_, lean_object* v_excludePaths_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_){
_start:
{
uint8_t v_gzip_boxed_1150_; lean_object* v_res_1151_; 
v_gzip_boxed_1150_ = lean_unbox(v_gzip_1146_);
v_res_1151_ = l_Lake_tar(v_dir_1144_, v_file_1145_, v_gzip_boxed_1150_, v_excludePaths_1147_, v_a_1148_);
lean_dec_ref(v_excludePaths_1147_);
return v_res_1151_;
}
}
lean_object* runtime_initialize_Lake_Util_Log(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Proc(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_FilePath(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_IO(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Url(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_System_Platform(uint8_t builtin);
lean_object* runtime_initialize_Lean_CoreM(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Actions(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Url(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Actions(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Util_Log(uint8_t builtin);
lean_object* initialize_Lake_Util_Proc(uint8_t builtin);
lean_object* initialize_Lake_Util_FilePath(uint8_t builtin);
lean_object* initialize_Lake_Util_IO(uint8_t builtin);
lean_object* initialize_Lake_Util_Url(uint8_t builtin);
lean_object* initialize_Init_Data_String_Search(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_System_Platform(uint8_t builtin);
lean_object* initialize_Lean_CoreM(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Actions(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Util_Log(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_FilePath(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Url(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Search(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_System_Platform(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_CoreM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Actions(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Actions(builtin);
}
#ifdef __cplusplus
}
#endif
