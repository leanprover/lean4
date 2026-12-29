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
lean_object* l_Lean_Json_parse(lean_object*);
lean_object* l_Lean_instFromJsonSerialMessage_fromJson(lean_object*);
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
lean_object* l_Lake_createParentDirs(lean_object*);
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
lean_object* l_IO_FS_writeFile(lean_object*, lean_object*);
lean_object* l_System_SearchPath_toString(lean_object*);
lean_object* l_Lake_mkCmdLog(lean_object*);
lean_object* l_IO_Process_output(lean_object*, lean_object*);
lean_object* lean_uint32_to_nat(uint32_t);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lake_removeFileIfExists(lean_object*);
lean_object* lean_io_getenv(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_IO_FS_createDirAll(lean_object*);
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
lean_object* v___x_11_; 
lean_inc_ref(v_irFile_5_);
v___x_11_ = l_Lake_createParentDirs(v_irFile_5_);
if (lean_ptr_tag(v___x_11_) == 0)
{
lean_object* v___x_12_; 
lean_dec_ref_known(v___x_11_, 1);
lean_inc_ref(v_cFile_6_);
v___x_12_ = l_Lake_createParentDirs(v_cFile_6_);
if (lean_ptr_tag(v___x_12_) == 0)
{
lean_object* v___x_14_; uint8_t v_isShared_15_; uint8_t v_isSharedCheck_36_; 
v_isSharedCheck_36_ = !lean_is_exclusive(v___x_12_);
if (v_isSharedCheck_36_ == 0)
{
lean_object* v_unused_37_; 
v_unused_37_ = lean_ctor_get(v___x_12_, 0);
lean_dec(v_unused_37_);
v___x_14_ = v___x_12_;
v_isShared_15_ = v_isSharedCheck_36_;
goto v_resetjp_13_;
}
else
{
lean_dec(v___x_12_);
v___x_14_ = lean_box(0);
v_isShared_15_ = v_isSharedCheck_36_;
goto v_resetjp_13_;
}
v_resetjp_13_:
{
lean_object* v___x_16_; lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; lean_object* v___x_26_; 
v___x_16_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_17_ = lean_unsigned_to_nat(3u);
v___x_18_ = lean_mk_empty_array_with_capacity(v___x_17_);
v___x_19_ = lean_array_push(v___x_18_, v_setupFile_4_);
v___x_20_ = lean_array_push(v___x_19_, v_irFile_5_);
v___x_21_ = lean_array_push(v___x_20_, v_cFile_6_);
v___x_22_ = lean_box(0);
v___x_23_ = ((lean_object*)(l_Lake_compileLeanIR___closed__1));
v___x_24_ = l_System_SearchPath_toString(v_leanPath_7_);
if (v_isShared_15_ == 0)
{
lean_ctor_set_tag(v___x_14_, 1);
lean_ctor_set(v___x_14_, 0, v___x_24_);
v___x_26_ = v___x_14_;
goto v_reusejp_25_;
}
else
{
lean_object* v_reuseFailAlloc_35_; 
v_reuseFailAlloc_35_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_35_, 0, v___x_24_);
v___x_26_ = v_reuseFailAlloc_35_;
goto v_reusejp_25_;
}
v_reusejp_25_:
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; uint8_t v___x_31_; uint8_t v___x_32_; lean_object* v___x_33_; lean_object* v___x_34_; 
v___x_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_23_);
lean_ctor_set(v___x_27_, 1, v___x_26_);
v___x_28_ = lean_unsigned_to_nat(1u);
v___x_29_ = lean_mk_empty_array_with_capacity(v___x_28_);
v___x_30_ = lean_array_push(v___x_29_, v___x_27_);
v___x_31_ = 1;
v___x_32_ = 0;
v___x_33_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_33_, 0, v___x_16_);
lean_ctor_set(v___x_33_, 1, v_leanir_8_);
lean_ctor_set(v___x_33_, 2, v___x_21_);
lean_ctor_set(v___x_33_, 3, v___x_22_);
lean_ctor_set(v___x_33_, 4, v___x_30_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*5, v___x_31_);
lean_ctor_set_uint8(v___x_33_, sizeof(void*)*5 + 1, v___x_32_);
v___x_34_ = l_Lake_proc(v___x_33_, v___x_32_, v___x_22_, v_a_9_);
return v___x_34_;
}
}
}
else
{
lean_object* v_a_38_; lean_object* v___x_39_; uint8_t v___x_40_; lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
lean_dec_ref(v_leanir_8_);
lean_dec(v_leanPath_7_);
lean_dec_ref(v_cFile_6_);
lean_dec_ref(v_irFile_5_);
lean_dec_ref(v_setupFile_4_);
v_a_38_ = lean_ctor_get(v___x_12_, 0);
lean_inc(v_a_38_);
lean_dec_ref_known(v___x_12_, 1);
v___x_39_ = lean_io_error_to_string(v_a_38_);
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
else
{
lean_object* v_a_45_; lean_object* v___x_46_; uint8_t v___x_47_; lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
lean_dec_ref(v_leanir_8_);
lean_dec(v_leanPath_7_);
lean_dec_ref(v_cFile_6_);
lean_dec_ref(v_irFile_5_);
lean_dec_ref(v_setupFile_4_);
v_a_45_ = lean_ctor_get(v___x_11_, 0);
lean_inc(v_a_45_);
lean_dec_ref_known(v___x_11_, 1);
v___x_46_ = lean_io_error_to_string(v_a_45_);
v___x_47_ = 3;
v___x_48_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_48_, 0, v___x_46_);
lean_ctor_set_uint8(v___x_48_, sizeof(void*)*1, v___x_47_);
v___x_49_ = lean_array_get_size(v_a_9_);
v___x_50_ = lean_array_push(v_a_9_, v___x_48_);
v___x_51_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_51_, 0, v___x_49_);
lean_ctor_set(v___x_51_, 1, v___x_50_);
return v___x_51_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanIR___boxed(lean_object* v_setupFile_52_, lean_object* v_irFile_53_, lean_object* v_cFile_54_, lean_object* v_leanPath_55_, lean_object* v_leanir_56_, lean_object* v_a_57_, lean_object* v_a_58_){
_start:
{
lean_object* v_res_59_; 
v_res_59_ = l_Lake_compileLeanIR(v_setupFile_52_, v_irFile_53_, v_cFile_54_, v_leanPath_55_, v_leanir_56_, v_a_57_);
return v_res_59_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg(){
_start:
{
lean_object* v___x_63_; 
v___x_63_ = ((lean_object*)(l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___closed__0));
return v___x_63_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg___boxed(lean_object* v___dummy_64_){
_start:
{
lean_object* v_res_65_; 
v_res_65_ = l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg();
return v_res_65_;
}
}
static lean_object* _init_l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0(void){
_start:
{
lean_object* v___x_66_; 
v___x_66_ = l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___redArg();
return v___x_66_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1(lean_object* v_s_67_){
_start:
{
lean_object* v___x_68_; 
v___x_68_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___boxed(lean_object* v_s_69_){
_start:
{
lean_object* v_res_70_; 
v_res_70_ = l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1(v_s_69_);
lean_dec_ref(v_s_69_);
return v_res_70_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(lean_object* v_opts_71_, lean_object* v_opt_72_){
_start:
{
lean_object* v_name_73_; lean_object* v_defValue_74_; lean_object* v_map_75_; lean_object* v___x_76_; 
v_name_73_ = lean_ctor_get(v_opt_72_, 0);
v_defValue_74_ = lean_ctor_get(v_opt_72_, 1);
v_map_75_ = lean_ctor_get(v_opts_71_, 0);
v___x_76_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_75_, v_name_73_);
if (!lean_is_scalar(v___x_76_))
{
lean_object* v_val_78_; 
v_val_78_ = lean_ctor_get(v___x_76_, 0);
lean_inc(v_val_78_);
lean_dec_ref_known(v___x_76_, 1);
if (lean_obj_tag(v_val_78_) == 1)
{
uint8_t v_v_79_; 
v_v_79_ = lean_ctor_get_uint8(v_val_78_, 0);
lean_dec_ref_known(v_val_78_, 0);
return v_v_79_;
}
else
{
uint8_t v___x_80_; 
lean_dec(v_val_78_);
v___x_80_ = lean_unbox(v_defValue_74_);
return v___x_80_;
}
}
else
{
uint8_t v___x_77_; 
v___x_77_ = lean_unbox(v_defValue_74_);
return v___x_77_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3___boxed(lean_object* v_opts_81_, lean_object* v_opt_82_){
_start:
{
uint8_t v_res_83_; lean_object* v_r_84_; 
v_res_83_ = l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(v_opts_81_, v_opt_82_);
lean_dec_ref(v_opt_82_);
lean_dec_ref(v_opts_81_);
v_r_84_ = lean_box(v_res_83_);
return v_r_84_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(lean_object* v_as_85_, size_t v_i_86_, size_t v_stop_87_){
_start:
{
uint8_t v___x_88_; 
v___x_88_ = lean_usize_dec_eq(v_i_86_, v_stop_87_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; uint8_t v_level_90_; 
v___x_89_ = lean_array_uget_borrowed(v_as_85_, v_i_86_);
v_level_90_ = lean_ctor_get_uint8(v___x_89_, sizeof(void*)*1);
if (v_level_90_ == 3)
{
uint8_t v___x_91_; 
v___x_91_ = 1;
return v___x_91_;
}
else
{
size_t v___x_92_; size_t v___x_93_; 
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_add(v_i_86_, v___x_92_);
v_i_86_ = v___x_93_;
goto _start;
}
}
else
{
uint8_t v___x_95_; 
v___x_95_ = 0;
return v___x_95_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0___boxed(lean_object* v_as_96_, lean_object* v_i_97_, lean_object* v_stop_98_){
_start:
{
size_t v_i_boxed_99_; size_t v_stop_boxed_100_; uint8_t v_res_101_; lean_object* v_r_102_; 
v_i_boxed_99_ = lean_unbox_usize(v_i_97_);
lean_dec(v_i_97_);
v_stop_boxed_100_ = lean_unbox_usize(v_stop_98_);
lean_dec(v_stop_98_);
v_res_101_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(v_as_96_, v_i_boxed_99_, v_stop_boxed_100_);
lean_dec_ref(v_as_96_);
v_r_102_ = lean_box(v_res_101_);
return v_r_102_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___lam__0(uint32_t v_exitCode_105_, lean_object* v___x_106_, lean_object* v_stderr_107_, lean_object* v_____r_108_, lean_object* v___y_109_){
_start:
{
uint32_t v___y_112_; lean_object* v___y_113_; uint32_t v___y_124_; uint8_t v___y_125_; lean_object* v___y_126_; lean_object* v___y_132_; uint8_t v___y_133_; lean_object* v___y_139_; lean_object* v___x_148_; lean_object* v___x_149_; uint8_t v___x_150_; 
v___x_148_ = lean_string_utf8_byte_size(v_stderr_107_);
v___x_149_ = lean_unsigned_to_nat(0u);
v___x_150_ = lean_nat_dec_eq(v___x_148_, v___x_149_);
if (v___x_150_ == 0)
{
lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; uint8_t v___x_156_; lean_object* v___x_157_; lean_object* v___x_158_; 
v___x_151_ = ((lean_object*)(l_Lake_compileLeanModule___lam__0___closed__1));
v___x_152_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_152_, 0, v_stderr_107_);
lean_ctor_set(v___x_152_, 1, v___x_149_);
lean_ctor_set(v___x_152_, 2, v___x_148_);
v___x_153_ = l_String_Slice_trimAscii(v___x_152_);
v___x_154_ = l_String_Slice_toString(v___x_153_);
lean_dec_ref(v___x_153_);
v___x_155_ = lean_string_append(v___x_151_, v___x_154_);
lean_dec_ref(v___x_154_);
v___x_156_ = 1;
v___x_157_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_157_, 0, v___x_155_);
lean_ctor_set_uint8(v___x_157_, sizeof(void*)*1, v___x_156_);
v___x_158_ = lean_array_push(v___y_109_, v___x_157_);
v___y_139_ = v___x_158_;
goto v___jp_138_;
}
else
{
lean_dec_ref(v_stderr_107_);
v___y_139_ = v___y_109_;
goto v___jp_138_;
}
v___jp_111_:
{
lean_object* v___x_114_; lean_object* v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; uint8_t v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_114_ = ((lean_object*)(l_Lake_compileLeanModule___lam__0___closed__0));
v___x_115_ = lean_uint32_to_nat(v___y_112_);
v___x_116_ = l_Nat_reprFast(v___x_115_);
lean_dec(v___x_115_);
v___x_117_ = lean_string_append(v___x_114_, v___x_116_);
lean_dec_ref(v___x_116_);
v___x_118_ = 3;
v___x_119_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_119_, 0, v___x_117_);
lean_ctor_set_uint8(v___x_119_, sizeof(void*)*1, v___x_118_);
v___x_120_ = lean_array_get_size(v___y_113_);
v___x_121_ = lean_array_push(v___y_113_, v___x_119_);
v___x_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_120_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
return v___x_122_;
}
v___jp_123_:
{
uint32_t v___x_127_; uint8_t v___x_128_; 
v___x_127_ = 0;
v___x_128_ = lean_uint32_dec_eq(v___y_124_, v___x_127_);
if (v___x_128_ == 0)
{
v___y_112_ = v___y_124_;
v___y_113_ = v___y_126_;
goto v___jp_111_;
}
else
{
if (v___y_125_ == 0)
{
lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_129_ = lean_box(0);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___y_126_);
return v___x_130_;
}
else
{
v___y_112_ = v___y_124_;
v___y_113_ = v___y_126_;
goto v___jp_111_;
}
}
}
v___jp_131_:
{
uint32_t v___x_134_; uint8_t v___x_135_; 
v___x_134_ = 1;
v___x_135_ = lean_uint32_dec_eq(v_exitCode_105_, v___x_134_);
if (v___x_135_ == 0)
{
v___y_124_ = v_exitCode_105_;
v___y_125_ = v___y_133_;
v___y_126_ = v___y_132_;
goto v___jp_123_;
}
else
{
if (v___y_133_ == 0)
{
v___y_124_ = v_exitCode_105_;
v___y_125_ = v___y_133_;
v___y_126_ = v___y_132_;
goto v___jp_123_;
}
else
{
lean_object* v___x_136_; lean_object* v___x_137_; 
v___x_136_ = lean_array_get_size(v___y_132_);
v___x_137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_137_, 0, v___x_136_);
lean_ctor_set(v___x_137_, 1, v___y_132_);
return v___x_137_;
}
}
}
v___jp_138_:
{
lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; 
v___x_140_ = lean_array_get_size(v___y_139_);
v___x_141_ = l_Array_extract___redArg(v___y_139_, v___x_106_, v___x_140_);
v___x_142_ = lean_unsigned_to_nat(0u);
v___x_143_ = lean_array_get_size(v___x_141_);
v___x_144_ = lean_nat_dec_lt(v___x_142_, v___x_143_);
if (v___x_144_ == 0)
{
lean_dec_ref(v___x_141_);
v___y_132_ = v___y_139_;
v___y_133_ = v___x_144_;
goto v___jp_131_;
}
else
{
size_t v___x_145_; size_t v___x_146_; uint8_t v___x_147_; 
v___x_145_ = ((size_t)0ULL);
v___x_146_ = lean_usize_of_nat(v___x_143_);
v___x_147_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00Lake_compileLeanModule_spec__0(v___x_141_, v___x_145_, v___x_146_);
lean_dec_ref(v___x_141_);
v___y_132_ = v___y_139_;
v___y_133_ = v___x_147_;
goto v___jp_131_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___lam__0___boxed(lean_object* v_exitCode_159_, lean_object* v___x_160_, lean_object* v_stderr_161_, lean_object* v_____r_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
uint32_t v_exitCode_boxed_165_; lean_object* v_res_166_; 
v_exitCode_boxed_165_ = lean_unbox_uint32(v_exitCode_159_);
lean_dec(v_exitCode_159_);
v_res_166_ = l_Lake_compileLeanModule___lam__0(v_exitCode_boxed_165_, v___x_160_, v_stderr_161_, v_____r_162_, v___y_163_);
return v_res_166_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(lean_object* v_a_167_, lean_object* v_b_168_, lean_object* v_relLeanFile_169_, lean_object* v_____r_170_, lean_object* v___y_171_){
_start:
{
lean_object* v_a_174_; lean_object* v_toBaseMessage_176_; uint8_t v_isSilent_177_; 
v_toBaseMessage_176_ = lean_ctor_get(v_a_167_, 0);
lean_inc_ref(v_toBaseMessage_176_);
v_isSilent_177_ = lean_ctor_get_uint8(v_toBaseMessage_176_, sizeof(void*)*5 + 2);
if (v_isSilent_177_ == 0)
{
lean_object* v_kind_178_; lean_object* v___x_180_; uint8_t v_isShared_181_; uint8_t v_isSharedCheck_202_; 
v_kind_178_ = lean_ctor_get(v_a_167_, 1);
v_isSharedCheck_202_ = !lean_is_exclusive(v_a_167_);
if (v_isSharedCheck_202_ == 0)
{
lean_object* v_unused_203_; 
v_unused_203_ = lean_ctor_get(v_a_167_, 0);
lean_dec(v_unused_203_);
v___x_180_ = v_a_167_;
v_isShared_181_ = v_isSharedCheck_202_;
goto v_resetjp_179_;
}
else
{
lean_inc(v_kind_178_);
lean_dec(v_a_167_);
v___x_180_ = lean_box(0);
v_isShared_181_ = v_isSharedCheck_202_;
goto v_resetjp_179_;
}
v_resetjp_179_:
{
lean_object* v_pos_182_; lean_object* v_endPos_183_; uint8_t v_keepFullRange_184_; uint8_t v_severity_185_; lean_object* v_caption_186_; lean_object* v_data_187_; lean_object* v___x_189_; uint8_t v_isShared_190_; uint8_t v_isSharedCheck_200_; 
v_pos_182_ = lean_ctor_get(v_toBaseMessage_176_, 1);
v_endPos_183_ = lean_ctor_get(v_toBaseMessage_176_, 2);
v_keepFullRange_184_ = lean_ctor_get_uint8(v_toBaseMessage_176_, sizeof(void*)*5);
v_severity_185_ = lean_ctor_get_uint8(v_toBaseMessage_176_, sizeof(void*)*5 + 1);
v_caption_186_ = lean_ctor_get(v_toBaseMessage_176_, 3);
v_data_187_ = lean_ctor_get(v_toBaseMessage_176_, 4);
v_isSharedCheck_200_ = !lean_is_exclusive(v_toBaseMessage_176_);
if (v_isSharedCheck_200_ == 0)
{
lean_object* v_unused_201_; 
v_unused_201_ = lean_ctor_get(v_toBaseMessage_176_, 0);
lean_dec(v_unused_201_);
v___x_189_ = v_toBaseMessage_176_;
v_isShared_190_ = v_isSharedCheck_200_;
goto v_resetjp_188_;
}
else
{
lean_inc(v_data_187_);
lean_inc(v_caption_186_);
lean_inc(v_endPos_183_);
lean_inc(v_pos_182_);
lean_dec(v_toBaseMessage_176_);
v___x_189_ = lean_box(0);
v_isShared_190_ = v_isSharedCheck_200_;
goto v_resetjp_188_;
}
v_resetjp_188_:
{
lean_object* v___x_191_; lean_object* v___x_193_; 
v___x_191_ = l_Lake_mkRelPathString(v_relLeanFile_169_);
if (v_isShared_190_ == 0)
{
lean_ctor_set(v___x_189_, 0, v___x_191_);
v___x_193_ = v___x_189_;
goto v_reusejp_192_;
}
else
{
lean_object* v_reuseFailAlloc_199_; 
v_reuseFailAlloc_199_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v_reuseFailAlloc_199_, 0, v___x_191_);
lean_ctor_set(v_reuseFailAlloc_199_, 1, v_pos_182_);
lean_ctor_set(v_reuseFailAlloc_199_, 2, v_endPos_183_);
lean_ctor_set(v_reuseFailAlloc_199_, 3, v_caption_186_);
lean_ctor_set(v_reuseFailAlloc_199_, 4, v_data_187_);
lean_ctor_set_uint8(v_reuseFailAlloc_199_, sizeof(void*)*5, v_keepFullRange_184_);
lean_ctor_set_uint8(v_reuseFailAlloc_199_, sizeof(void*)*5 + 1, v_severity_185_);
lean_ctor_set_uint8(v_reuseFailAlloc_199_, sizeof(void*)*5 + 2, v_isSilent_177_);
v___x_193_ = v_reuseFailAlloc_199_;
goto v_reusejp_192_;
}
v_reusejp_192_:
{
lean_object* v___x_195_; 
if (v_isShared_181_ == 0)
{
lean_ctor_set(v___x_180_, 0, v___x_193_);
v___x_195_ = v___x_180_;
goto v_reusejp_194_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v___x_193_);
lean_ctor_set(v_reuseFailAlloc_198_, 1, v_kind_178_);
v___x_195_ = v_reuseFailAlloc_198_;
goto v_reusejp_194_;
}
v_reusejp_194_:
{
lean_object* v___x_196_; lean_object* v___x_197_; 
v___x_196_ = l_Lake_LogEntry_ofSerialMessage(v___x_195_);
v___x_197_ = lean_array_push(v___y_171_, v___x_196_);
v_a_174_ = v___x_197_;
goto v___jp_173_;
}
}
}
}
}
else
{
lean_dec_ref(v_toBaseMessage_176_);
lean_dec_ref(v_relLeanFile_169_);
lean_dec_ref(v_a_167_);
v_a_174_ = v___y_171_;
goto v___jp_173_;
}
v___jp_173_:
{
lean_object* v___x_175_; 
v___x_175_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_175_, 0, v_b_168_);
lean_ctor_set(v___x_175_, 1, v_a_174_);
return v___x_175_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0___boxed(lean_object* v_a_204_, lean_object* v_b_205_, lean_object* v_relLeanFile_206_, lean_object* v_____r_207_, lean_object* v___y_208_, lean_object* v___y_209_){
_start:
{
lean_object* v_res_210_; 
v_res_210_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(v_a_204_, v_b_205_, v_relLeanFile_206_, v_____r_207_, v___y_208_);
return v_res_210_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(lean_object* v_relLeanFile_213_, lean_object* v___x_214_, lean_object* v___x_215_, lean_object* v___x_216_, lean_object* v_a_217_, lean_object* v_b_218_, lean_object* v___y_219_){
_start:
{
lean_object* v___y_222_; lean_object* v___y_223_; lean_object* v___y_229_; lean_object* v___y_230_; lean_object* v___y_238_; lean_object* v___y_239_; lean_object* v_it_244_; lean_object* v_startInclusive_245_; lean_object* v_endExclusive_246_; 
if (!lean_is_scalar(v_a_217_))
{
lean_object* v_currPos_264_; lean_object* v_searcher_265_; lean_object* v___x_267_; uint8_t v_isShared_268_; uint8_t v_isSharedCheck_288_; 
v_currPos_264_ = lean_ctor_get(v_a_217_, 0);
v_searcher_265_ = lean_ctor_get(v_a_217_, 1);
v_isSharedCheck_288_ = !lean_is_exclusive(v_a_217_);
if (v_isSharedCheck_288_ == 0)
{
v___x_267_ = v_a_217_;
v_isShared_268_ = v_isSharedCheck_288_;
goto v_resetjp_266_;
}
else
{
lean_inc(v_searcher_265_);
lean_inc(v_currPos_264_);
lean_dec(v_a_217_);
v___x_267_ = lean_box(0);
v_isShared_268_ = v_isSharedCheck_288_;
goto v_resetjp_266_;
}
v_resetjp_266_:
{
uint8_t v_decide_269_; 
v_decide_269_ = lean_nat_dec_eq(v_searcher_265_, v___x_216_);
if (v_decide_269_ == 0)
{
uint32_t v___x_270_; uint32_t v___x_271_; uint8_t v___x_272_; 
v___x_270_ = 10;
v___x_271_ = lean_string_utf8_get_fast(v___x_214_, v_searcher_265_);
v___x_272_ = lean_uint32_dec_eq(v___x_271_, v___x_270_);
if (v___x_272_ == 0)
{
lean_object* v___x_273_; lean_object* v___x_275_; 
v___x_273_ = lean_string_utf8_next_fast(v___x_214_, v_searcher_265_);
lean_dec(v_searcher_265_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 1, v___x_273_);
v___x_275_ = v___x_267_;
goto v_reusejp_274_;
}
else
{
lean_object* v_reuseFailAlloc_277_; 
v_reuseFailAlloc_277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_277_, 0, v_currPos_264_);
lean_ctor_set(v_reuseFailAlloc_277_, 1, v___x_273_);
v___x_275_ = v_reuseFailAlloc_277_;
goto v_reusejp_274_;
}
v_reusejp_274_:
{
v_a_217_ = v___x_275_;
goto _start;
}
}
else
{
lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v_slice_281_; lean_object* v_nextIt_283_; 
v___x_278_ = lean_string_utf8_next_fast(v___x_214_, v_searcher_265_);
v___x_279_ = lean_nat_sub(v___x_278_, v_searcher_265_);
v___x_280_ = lean_nat_add(v_searcher_265_, v___x_279_);
lean_dec(v___x_279_);
v_slice_281_ = l_String_Slice_subslice_x21(v___x_215_, v_currPos_264_, v_searcher_265_);
lean_inc(v___x_280_);
if (v_isShared_268_ == 0)
{
lean_ctor_set(v___x_267_, 1, v___x_280_);
lean_ctor_set(v___x_267_, 0, v___x_280_);
v_nextIt_283_ = v___x_267_;
goto v_reusejp_282_;
}
else
{
lean_object* v_reuseFailAlloc_286_; 
v_reuseFailAlloc_286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_286_, 0, v___x_280_);
lean_ctor_set(v_reuseFailAlloc_286_, 1, v___x_280_);
v_nextIt_283_ = v_reuseFailAlloc_286_;
goto v_reusejp_282_;
}
v_reusejp_282_:
{
lean_object* v_startInclusive_284_; lean_object* v_endExclusive_285_; 
v_startInclusive_284_ = lean_ctor_get(v_slice_281_, 0);
lean_inc(v_startInclusive_284_);
v_endExclusive_285_ = lean_ctor_get(v_slice_281_, 1);
lean_inc(v_endExclusive_285_);
lean_dec_ref(v_slice_281_);
v_it_244_ = v_nextIt_283_;
v_startInclusive_245_ = v_startInclusive_284_;
v_endExclusive_246_ = v_endExclusive_285_;
goto v___jp_243_;
}
}
}
else
{
lean_object* v___x_287_; 
lean_del_object(v___x_267_);
lean_dec(v_searcher_265_);
v___x_287_ = lean_box(1);
lean_inc(v___x_216_);
v_it_244_ = v___x_287_;
v_startInclusive_245_ = v_currPos_264_;
v_endExclusive_246_ = v___x_216_;
goto v___jp_243_;
}
}
}
else
{
lean_object* v___x_289_; 
lean_dec(v___x_216_);
lean_dec_ref(v_relLeanFile_213_);
v___x_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_289_, 0, v_b_218_);
lean_ctor_set(v___x_289_, 1, v___y_219_);
return v___x_289_;
}
v___jp_221_:
{
lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_224_ = lean_string_append(v_b_218_, v___y_222_);
lean_dec_ref(v___y_222_);
v___x_225_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__0));
v___x_226_ = lean_string_append(v___x_224_, v___x_225_);
v_a_217_ = v___y_223_;
v_b_218_ = v___x_226_;
goto _start;
}
v___jp_228_:
{
lean_object* v___x_231_; lean_object* v___x_232_; uint8_t v___x_233_; 
v___x_231_ = lean_string_utf8_byte_size(v_b_218_);
v___x_232_ = lean_unsigned_to_nat(0u);
v___x_233_ = lean_nat_dec_eq(v___x_231_, v___x_232_);
if (v___x_233_ == 0)
{
v___y_222_ = v___y_229_;
v___y_223_ = v___y_230_;
goto v___jp_221_;
}
else
{
lean_object* v___x_234_; uint8_t v___x_235_; 
v___x_234_ = lean_string_utf8_byte_size(v___y_229_);
v___x_235_ = lean_nat_dec_eq(v___x_234_, v___x_232_);
if (v___x_235_ == 0)
{
v___y_222_ = v___y_229_;
v___y_223_ = v___y_230_;
goto v___jp_221_;
}
else
{
lean_dec_ref(v___y_229_);
v_a_217_ = v___y_230_;
goto _start;
}
}
}
v___jp_237_:
{
if (lean_ptr_tag(v___y_239_) == 0)
{
lean_object* v_a_240_; lean_object* v_a_241_; 
v_a_240_ = lean_ctor_get(v___y_239_, 0);
lean_inc(v_a_240_);
v_a_241_ = lean_ctor_get(v___y_239_, 1);
lean_inc(v_a_241_);
lean_dec_ref_known(v___y_239_, 2);
v_a_217_ = v___y_238_;
v_b_218_ = v_a_240_;
v___y_219_ = v_a_241_;
goto _start;
}
else
{
lean_dec(v___y_238_);
lean_dec(v___x_216_);
lean_dec_ref(v_relLeanFile_213_);
return v___y_239_;
}
}
v___jp_243_:
{
lean_object* v___x_247_; lean_object* v___x_248_; 
v___x_247_ = lean_string_utf8_extract_fast(v___x_214_, v_startInclusive_245_, v_endExclusive_246_);
lean_dec(v_endExclusive_246_);
lean_dec(v_startInclusive_245_);
lean_inc_ref(v___x_247_);
v___x_248_ = l_Lean_Json_parse(v___x_247_);
if (lean_ptr_tag(v___x_248_) == 0)
{
lean_dec_ref_known(v___x_248_, 1);
v___y_229_ = v___x_247_;
v___y_230_ = v_it_244_;
goto v___jp_228_;
}
else
{
lean_object* v_a_249_; lean_object* v___x_250_; 
v_a_249_ = lean_ctor_get(v___x_248_, 0);
lean_inc(v_a_249_);
lean_dec_ref_known(v___x_248_, 1);
v___x_250_ = l_Lean_instFromJsonSerialMessage_fromJson(v_a_249_);
if (lean_ptr_tag(v___x_250_) == 1)
{
lean_object* v_a_251_; lean_object* v___x_252_; lean_object* v___x_253_; uint8_t v___x_254_; 
lean_dec_ref(v___x_247_);
v_a_251_ = lean_ctor_get(v___x_250_, 0);
lean_inc(v_a_251_);
lean_dec_ref_known(v___x_250_, 1);
v___x_252_ = lean_string_utf8_byte_size(v_b_218_);
v___x_253_ = lean_unsigned_to_nat(0u);
v___x_254_ = lean_nat_dec_eq(v___x_252_, v___x_253_);
if (v___x_254_ == 0)
{
lean_object* v___x_255_; lean_object* v___x_256_; uint8_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_255_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1));
v___x_256_ = lean_string_append(v___x_255_, v_b_218_);
v___x_257_ = 1;
v___x_258_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_258_, 0, v___x_256_);
lean_ctor_set_uint8(v___x_258_, sizeof(void*)*1, v___x_257_);
v___x_259_ = lean_box(0);
v___x_260_ = lean_array_push(v___y_219_, v___x_258_);
lean_inc_ref(v_relLeanFile_213_);
v___x_261_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(v_a_251_, v_b_218_, v_relLeanFile_213_, v___x_259_, v___x_260_);
v___y_238_ = v_it_244_;
v___y_239_ = v___x_261_;
goto v___jp_237_;
}
else
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = lean_box(0);
lean_inc_ref(v_relLeanFile_213_);
v___x_263_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___lam__0(v_a_251_, v_b_218_, v_relLeanFile_213_, v___x_262_, v___y_219_);
v___y_238_ = v_it_244_;
v___y_239_ = v___x_263_;
goto v___jp_237_;
}
}
else
{
lean_dec_ref(v___x_250_);
v___y_229_ = v___x_247_;
v___y_230_ = v_it_244_;
goto v___jp_228_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___boxed(lean_object* v_relLeanFile_290_, lean_object* v___x_291_, lean_object* v___x_292_, lean_object* v___x_293_, lean_object* v_a_294_, lean_object* v_b_295_, lean_object* v___y_296_, lean_object* v___y_297_){
_start:
{
lean_object* v_res_298_; 
v_res_298_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(v_relLeanFile_290_, v___x_291_, v___x_292_, v___x_293_, v_a_294_, v_b_295_, v___y_296_);
lean_dec_ref(v___x_292_);
lean_dec_ref(v___x_291_);
return v_res_298_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__1(void){
_start:
{
lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_300_ = ((lean_object*)(l_Lake_compileLeanModule___closed__0));
v___x_301_ = lean_unsigned_to_nat(2u);
v___x_302_ = lean_mk_empty_array_with_capacity(v___x_301_);
v___x_303_ = lean_array_push(v___x_302_, v___x_300_);
return v___x_303_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__7(void){
_start:
{
lean_object* v___x_309_; lean_object* v___x_310_; lean_object* v___x_311_; lean_object* v___x_312_; 
v___x_309_ = ((lean_object*)(l_Lake_compileLeanModule___closed__6));
v___x_310_ = lean_unsigned_to_nat(2u);
v___x_311_ = lean_mk_empty_array_with_capacity(v___x_310_);
v___x_312_ = lean_array_push(v___x_311_, v___x_309_);
return v___x_312_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__9(void){
_start:
{
lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; 
v___x_314_ = ((lean_object*)(l_Lake_compileLeanModule___closed__8));
v___x_315_ = lean_unsigned_to_nat(2u);
v___x_316_ = lean_mk_empty_array_with_capacity(v___x_315_);
v___x_317_ = lean_array_push(v___x_316_, v___x_314_);
return v___x_317_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__11(void){
_start:
{
lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v___x_319_ = ((lean_object*)(l_Lake_compileLeanModule___closed__10));
v___x_320_ = lean_unsigned_to_nat(2u);
v___x_321_ = lean_mk_empty_array_with_capacity(v___x_320_);
v___x_322_ = lean_array_push(v___x_321_, v___x_319_);
return v___x_322_;
}
}
static lean_object* _init_l_Lake_compileLeanModule___closed__13(void){
_start:
{
lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; 
v___x_324_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_325_ = lean_unsigned_to_nat(2u);
v___x_326_ = lean_mk_empty_array_with_capacity(v___x_325_);
v___x_327_ = lean_array_push(v___x_326_, v___x_324_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule(lean_object* v_leanFile_328_, lean_object* v_relLeanFile_329_, lean_object* v_setup_330_, lean_object* v_setupFile_331_, lean_object* v_arts_332_, lean_object* v_leanArgs_333_, lean_object* v_leanPath_334_, lean_object* v_lean_335_, lean_object* v_a_336_){
_start:
{
lean_object* v___y_339_; lean_object* v_a_340_; lean_object* v___y_343_; lean_object* v___y_344_; lean_object* v_args_347_; lean_object* v___y_348_; lean_object* v_olean_x3f_435_; lean_object* v_ilean_x3f_436_; lean_object* v_c_x3f_437_; lean_object* v_bc_x3f_438_; lean_object* v_args_440_; lean_object* v___y_441_; lean_object* v___y_455_; lean_object* v___y_456_; lean_object* v_args_470_; lean_object* v___y_471_; lean_object* v_args_478_; lean_object* v___y_479_; lean_object* v_args_492_; 
v_olean_x3f_435_ = lean_ctor_get(v_arts_332_, 1);
lean_inc(v_olean_x3f_435_);
v_ilean_x3f_436_ = lean_ctor_get(v_arts_332_, 4);
lean_inc(v_ilean_x3f_436_);
v_c_x3f_437_ = lean_ctor_get(v_arts_332_, 7);
lean_inc(v_c_x3f_437_);
v_bc_x3f_438_ = lean_ctor_get(v_arts_332_, 8);
lean_inc(v_bc_x3f_438_);
lean_dec_ref(v_arts_332_);
v_args_492_ = lean_array_push(v_leanArgs_333_, v_leanFile_328_);
if (lean_obj_tag(v_olean_x3f_435_) == 1)
{
lean_object* v_val_493_; lean_object* v___x_494_; 
v_val_493_ = lean_ctor_get(v_olean_x3f_435_, 0);
lean_inc_n(v_val_493_, 2);
lean_dec_ref_known(v_olean_x3f_435_, 1);
v___x_494_ = l_Lake_createParentDirs(v_val_493_);
if (lean_ptr_tag(v___x_494_) == 0)
{
lean_object* v___x_495_; lean_object* v___x_496_; lean_object* v___x_497_; 
lean_dec_ref_known(v___x_494_, 1);
v___x_495_ = lean_obj_once(&l_Lake_compileLeanModule___closed__13, &l_Lake_compileLeanModule___closed__13_once, _init_l_Lake_compileLeanModule___closed__13);
v___x_496_ = lean_array_push(v___x_495_, v_val_493_);
v___x_497_ = l_Array_append___redArg(v_args_492_, v___x_496_);
lean_dec_ref(v___x_496_);
v_args_478_ = v___x_497_;
v___y_479_ = v_a_336_;
goto v___jp_477_;
}
else
{
lean_object* v_a_498_; lean_object* v___x_499_; uint8_t v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
lean_dec(v_val_493_);
lean_dec_ref(v_args_492_);
lean_dec(v_bc_x3f_438_);
lean_dec(v_c_x3f_437_);
lean_dec(v_ilean_x3f_436_);
lean_dec_ref(v_lean_335_);
lean_dec(v_leanPath_334_);
lean_dec_ref(v_setupFile_331_);
lean_dec_ref(v_setup_330_);
lean_dec_ref(v_relLeanFile_329_);
v_a_498_ = lean_ctor_get(v___x_494_, 0);
lean_inc(v_a_498_);
lean_dec_ref_known(v___x_494_, 1);
v___x_499_ = lean_io_error_to_string(v_a_498_);
v___x_500_ = 3;
v___x_501_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_501_, 0, v___x_499_);
lean_ctor_set_uint8(v___x_501_, sizeof(void*)*1, v___x_500_);
v___x_502_ = lean_array_get_size(v_a_336_);
v___x_503_ = lean_array_push(v_a_336_, v___x_501_);
v___x_504_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_504_, 0, v___x_502_);
lean_ctor_set(v___x_504_, 1, v___x_503_);
return v___x_504_;
}
}
else
{
lean_dec(v_olean_x3f_435_);
v_args_478_ = v_args_492_;
v___y_479_ = v_a_336_;
goto v___jp_477_;
}
v___jp_338_:
{
lean_object* v___x_341_; 
v___x_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_341_, 0, v___y_339_);
lean_ctor_set(v___x_341_, 1, v_a_340_);
return v___x_341_;
}
v___jp_342_:
{
if (lean_ptr_tag(v___y_344_) == 0)
{
lean_dec(v___y_343_);
return v___y_344_;
}
else
{
lean_object* v_a_345_; 
v_a_345_ = lean_ctor_get(v___y_344_, 1);
lean_inc(v_a_345_);
lean_dec_ref_known(v___y_344_, 2);
v___y_339_ = v___y_343_;
v_a_340_ = v_a_345_;
goto v___jp_338_;
}
}
v___jp_346_:
{
lean_object* v___x_349_; 
lean_inc_ref(v_setupFile_331_);
v___x_349_ = l_Lake_createParentDirs(v_setupFile_331_);
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
lean_dec_ref_known(v___x_349_, 1);
v___x_350_ = l_Lean_instToJsonModuleSetup_toJson(v_setup_330_);
v___x_351_ = l_Lean_Json_compress(v___x_350_);
v___x_352_ = l_IO_FS_writeFile(v_setupFile_331_, v___x_351_);
lean_dec_ref(v___x_351_);
if (lean_ptr_tag(v___x_352_) == 0)
{
lean_object* v___x_354_; uint8_t v_isShared_355_; uint8_t v_isSharedCheck_419_; 
v_isSharedCheck_419_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_419_ == 0)
{
lean_object* v_unused_420_; 
v_unused_420_ = lean_ctor_get(v___x_352_, 0);
lean_dec(v_unused_420_);
v___x_354_ = v___x_352_;
v_isShared_355_ = v_isSharedCheck_419_;
goto v_resetjp_353_;
}
else
{
lean_dec(v___x_352_);
v___x_354_ = lean_box(0);
v_isShared_355_ = v_isSharedCheck_419_;
goto v_resetjp_353_;
}
v_resetjp_353_:
{
lean_object* v___x_356_; lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_366_; 
v___x_356_ = lean_obj_once(&l_Lake_compileLeanModule___closed__1, &l_Lake_compileLeanModule___closed__1_once, _init_l_Lake_compileLeanModule___closed__1);
v___x_357_ = lean_array_push(v___x_356_, v_setupFile_331_);
v___x_358_ = l_Array_append___redArg(v_args_347_, v___x_357_);
lean_dec_ref(v___x_357_);
v___x_359_ = ((lean_object*)(l_Lake_compileLeanModule___closed__2));
v___x_360_ = lean_array_push(v___x_358_, v___x_359_);
v___x_361_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_362_ = lean_box(0);
v___x_363_ = ((lean_object*)(l_Lake_compileLeanIR___closed__1));
v___x_364_ = l_System_SearchPath_toString(v_leanPath_334_);
if (v_isShared_355_ == 0)
{
lean_ctor_set_tag(v___x_354_, 1);
lean_ctor_set(v___x_354_, 0, v___x_364_);
v___x_366_ = v___x_354_;
goto v_reusejp_365_;
}
else
{
lean_object* v_reuseFailAlloc_418_; 
v_reuseFailAlloc_418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_418_, 0, v___x_364_);
v___x_366_ = v_reuseFailAlloc_418_;
goto v_reusejp_365_;
}
v_reusejp_365_:
{
lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; lean_object* v___x_370_; uint8_t v___x_371_; uint8_t v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_367_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_367_, 0, v___x_363_);
lean_ctor_set(v___x_367_, 1, v___x_366_);
v___x_368_ = lean_unsigned_to_nat(1u);
v___x_369_ = lean_mk_empty_array_with_capacity(v___x_368_);
v___x_370_ = lean_array_push(v___x_369_, v___x_367_);
v___x_371_ = 1;
v___x_372_ = 0;
lean_inc_ref(v_lean_335_);
v___x_373_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_373_, 0, v___x_361_);
lean_ctor_set(v___x_373_, 1, v_lean_335_);
lean_ctor_set(v___x_373_, 2, v___x_360_);
lean_ctor_set(v___x_373_, 3, v___x_362_);
lean_ctor_set(v___x_373_, 4, v___x_370_);
lean_ctor_set_uint8(v___x_373_, sizeof(void*)*5, v___x_371_);
lean_ctor_set_uint8(v___x_373_, sizeof(void*)*5 + 1, v___x_372_);
v___x_374_ = lean_array_get_size(v___y_348_);
lean_inc_ref(v___x_373_);
v___x_375_ = l_Lake_mkCmdLog(v___x_373_);
v___x_376_ = 0;
v___x_377_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_377_, 0, v___x_375_);
lean_ctor_set_uint8(v___x_377_, sizeof(void*)*1, v___x_376_);
v___x_378_ = lean_array_push(v___y_348_, v___x_377_);
v___x_379_ = l_IO_Process_output(v___x_373_, v___x_362_);
if (lean_ptr_tag(v___x_379_) == 0)
{
lean_object* v_a_380_; uint32_t v_exitCode_381_; lean_object* v_stdout_382_; lean_object* v_stderr_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; uint8_t v___x_387_; 
lean_dec_ref(v_lean_335_);
v_a_380_ = lean_ctor_get(v___x_379_, 0);
lean_inc(v_a_380_);
lean_dec_ref_known(v___x_379_, 1);
v_exitCode_381_ = lean_ctor_get_uint32(v_a_380_, sizeof(void*)*2);
v_stdout_382_ = lean_ctor_get(v_a_380_, 0);
lean_inc_ref(v_stdout_382_);
v_stderr_383_ = lean_ctor_get(v_a_380_, 1);
lean_inc_ref(v_stderr_383_);
lean_dec(v_a_380_);
v___x_384_ = lean_array_get_size(v___x_378_);
v___x_385_ = lean_string_utf8_byte_size(v_stdout_382_);
v___x_386_ = lean_unsigned_to_nat(0u);
v___x_387_ = lean_nat_dec_eq(v___x_385_, v___x_386_);
if (v___x_387_ == 0)
{
lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; 
lean_inc_ref(v_stdout_382_);
v___x_388_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_388_, 0, v_stdout_382_);
lean_ctor_set(v___x_388_, 1, v___x_386_);
lean_ctor_set(v___x_388_, 2, v___x_385_);
v___x_389_ = ((lean_object*)(l_Lake_compileLeanModule___closed__3));
v___x_390_ = lean_obj_once(&l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0, &l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0_once, _init_l_String_Slice_splitToSubslice___at___00Lake_compileLeanModule_spec__1___closed__0);
v___x_391_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(v_relLeanFile_329_, v_stdout_382_, v___x_388_, v___x_385_, v___x_390_, v___x_389_, v___x_378_);
lean_dec_ref_known(v___x_388_, 3);
lean_dec_ref(v_stdout_382_);
if (lean_ptr_tag(v___x_391_) == 0)
{
lean_object* v_a_392_; lean_object* v_a_393_; lean_object* v___x_394_; uint8_t v___x_395_; 
v_a_392_ = lean_ctor_get(v___x_391_, 0);
lean_inc(v_a_392_);
v_a_393_ = lean_ctor_get(v___x_391_, 1);
lean_inc(v_a_393_);
lean_dec_ref_known(v___x_391_, 2);
v___x_394_ = lean_string_utf8_byte_size(v_a_392_);
v___x_395_ = lean_nat_dec_eq(v___x_394_, v___x_386_);
if (v___x_395_ == 0)
{
lean_object* v___x_396_; lean_object* v___x_397_; uint8_t v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; 
v___x_396_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg___closed__1));
v___x_397_ = lean_string_append(v___x_396_, v_a_392_);
lean_dec(v_a_392_);
v___x_398_ = 1;
v___x_399_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_399_, 0, v___x_397_);
lean_ctor_set_uint8(v___x_399_, sizeof(void*)*1, v___x_398_);
v___x_400_ = lean_box(0);
v___x_401_ = lean_array_push(v_a_393_, v___x_399_);
v___x_402_ = l_Lake_compileLeanModule___lam__0(v_exitCode_381_, v___x_384_, v_stderr_383_, v___x_400_, v___x_401_);
v___y_343_ = v___x_374_;
v___y_344_ = v___x_402_;
goto v___jp_342_;
}
else
{
lean_object* v___x_403_; lean_object* v___x_404_; 
lean_dec(v_a_392_);
v___x_403_ = lean_box(0);
v___x_404_ = l_Lake_compileLeanModule___lam__0(v_exitCode_381_, v___x_384_, v_stderr_383_, v___x_403_, v_a_393_);
v___y_343_ = v___x_374_;
v___y_344_ = v___x_404_;
goto v___jp_342_;
}
}
else
{
lean_object* v_a_405_; 
lean_dec_ref(v_stderr_383_);
v_a_405_ = lean_ctor_get(v___x_391_, 1);
lean_inc(v_a_405_);
lean_dec_ref_known(v___x_391_, 2);
v___y_339_ = v___x_374_;
v_a_340_ = v_a_405_;
goto v___jp_338_;
}
}
else
{
lean_object* v___x_406_; lean_object* v___x_407_; 
lean_dec_ref(v_stdout_382_);
lean_dec_ref(v_relLeanFile_329_);
v___x_406_ = lean_box(0);
v___x_407_ = l_Lake_compileLeanModule___lam__0(v_exitCode_381_, v___x_384_, v_stderr_383_, v___x_406_, v___x_378_);
v___y_343_ = v___x_374_;
v___y_344_ = v___x_407_;
goto v___jp_342_;
}
}
else
{
lean_object* v_a_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; uint8_t v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; 
lean_dec_ref(v_relLeanFile_329_);
v_a_408_ = lean_ctor_get(v___x_379_, 0);
lean_inc(v_a_408_);
lean_dec_ref_known(v___x_379_, 1);
v___x_409_ = ((lean_object*)(l_Lake_compileLeanModule___closed__4));
v___x_410_ = lean_string_append(v___x_409_, v_lean_335_);
lean_dec_ref(v_lean_335_);
v___x_411_ = ((lean_object*)(l_Lake_compileLeanModule___closed__5));
v___x_412_ = lean_string_append(v___x_410_, v___x_411_);
v___x_413_ = lean_io_error_to_string(v_a_408_);
v___x_414_ = lean_string_append(v___x_412_, v___x_413_);
lean_dec_ref(v___x_413_);
v___x_415_ = 3;
v___x_416_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_416_, 0, v___x_414_);
lean_ctor_set_uint8(v___x_416_, sizeof(void*)*1, v___x_415_);
v___x_417_ = lean_array_push(v___x_378_, v___x_416_);
v___y_339_ = v___x_374_;
v_a_340_ = v___x_417_;
goto v___jp_338_;
}
}
}
}
else
{
lean_object* v_a_421_; lean_object* v___x_422_; uint8_t v___x_423_; lean_object* v___x_424_; lean_object* v___x_425_; lean_object* v___x_426_; lean_object* v___x_427_; 
lean_dec_ref(v_args_347_);
lean_dec_ref(v_lean_335_);
lean_dec(v_leanPath_334_);
lean_dec_ref(v_setupFile_331_);
lean_dec_ref(v_relLeanFile_329_);
v_a_421_ = lean_ctor_get(v___x_352_, 0);
lean_inc(v_a_421_);
lean_dec_ref_known(v___x_352_, 1);
v___x_422_ = lean_io_error_to_string(v_a_421_);
v___x_423_ = 3;
v___x_424_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_424_, 0, v___x_422_);
lean_ctor_set_uint8(v___x_424_, sizeof(void*)*1, v___x_423_);
v___x_425_ = lean_array_get_size(v___y_348_);
v___x_426_ = lean_array_push(v___y_348_, v___x_424_);
v___x_427_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_427_, 0, v___x_425_);
lean_ctor_set(v___x_427_, 1, v___x_426_);
return v___x_427_;
}
}
else
{
lean_object* v_a_428_; lean_object* v___x_429_; uint8_t v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; 
lean_dec_ref(v_args_347_);
lean_dec_ref(v_lean_335_);
lean_dec(v_leanPath_334_);
lean_dec_ref(v_setupFile_331_);
lean_dec_ref(v_setup_330_);
lean_dec_ref(v_relLeanFile_329_);
v_a_428_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_428_);
lean_dec_ref_known(v___x_349_, 1);
v___x_429_ = lean_io_error_to_string(v_a_428_);
v___x_430_ = 3;
v___x_431_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_431_, 0, v___x_429_);
lean_ctor_set_uint8(v___x_431_, sizeof(void*)*1, v___x_430_);
v___x_432_ = lean_array_get_size(v___y_348_);
v___x_433_ = lean_array_push(v___y_348_, v___x_431_);
v___x_434_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_434_, 0, v___x_432_);
lean_ctor_set(v___x_434_, 1, v___x_433_);
return v___x_434_;
}
}
v___jp_439_:
{
if (lean_obj_tag(v_bc_x3f_438_) == 1)
{
lean_object* v_val_442_; lean_object* v___x_443_; 
v_val_442_ = lean_ctor_get(v_bc_x3f_438_, 0);
lean_inc_n(v_val_442_, 2);
lean_dec_ref_known(v_bc_x3f_438_, 1);
v___x_443_ = l_Lake_createParentDirs(v_val_442_);
if (lean_ptr_tag(v___x_443_) == 0)
{
lean_object* v___x_444_; lean_object* v___x_445_; lean_object* v___x_446_; 
lean_dec_ref_known(v___x_443_, 1);
v___x_444_ = lean_obj_once(&l_Lake_compileLeanModule___closed__7, &l_Lake_compileLeanModule___closed__7_once, _init_l_Lake_compileLeanModule___closed__7);
v___x_445_ = lean_array_push(v___x_444_, v_val_442_);
v___x_446_ = l_Array_append___redArg(v_args_440_, v___x_445_);
lean_dec_ref(v___x_445_);
v_args_347_ = v___x_446_;
v___y_348_ = v___y_441_;
goto v___jp_346_;
}
else
{
lean_object* v_a_447_; lean_object* v___x_448_; uint8_t v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; 
lean_dec(v_val_442_);
lean_dec_ref(v_args_440_);
lean_dec_ref(v_lean_335_);
lean_dec(v_leanPath_334_);
lean_dec_ref(v_setupFile_331_);
lean_dec_ref(v_setup_330_);
lean_dec_ref(v_relLeanFile_329_);
v_a_447_ = lean_ctor_get(v___x_443_, 0);
lean_inc(v_a_447_);
lean_dec_ref_known(v___x_443_, 1);
v___x_448_ = lean_io_error_to_string(v_a_447_);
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
lean_dec(v_bc_x3f_438_);
v_args_347_ = v_args_440_;
v___y_348_ = v___y_441_;
goto v___jp_346_;
}
}
v___jp_454_:
{
if (lean_obj_tag(v_c_x3f_437_) == 1)
{
lean_object* v_val_457_; lean_object* v___x_458_; 
v_val_457_ = lean_ctor_get(v_c_x3f_437_, 0);
lean_inc_n(v_val_457_, 2);
lean_dec_ref_known(v_c_x3f_437_, 1);
v___x_458_ = l_Lake_createParentDirs(v_val_457_);
if (lean_ptr_tag(v___x_458_) == 0)
{
lean_object* v___x_459_; lean_object* v___x_460_; lean_object* v___x_461_; 
lean_dec_ref_known(v___x_458_, 1);
v___x_459_ = lean_obj_once(&l_Lake_compileLeanModule___closed__9, &l_Lake_compileLeanModule___closed__9_once, _init_l_Lake_compileLeanModule___closed__9);
v___x_460_ = lean_array_push(v___x_459_, v_val_457_);
v___x_461_ = l_Array_append___redArg(v___y_455_, v___x_460_);
lean_dec_ref(v___x_460_);
v_args_440_ = v___x_461_;
v___y_441_ = v___y_456_;
goto v___jp_439_;
}
else
{
lean_object* v_a_462_; lean_object* v___x_463_; uint8_t v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; 
lean_dec(v_val_457_);
lean_dec_ref(v___y_455_);
lean_dec(v_bc_x3f_438_);
lean_dec_ref(v_lean_335_);
lean_dec(v_leanPath_334_);
lean_dec_ref(v_setupFile_331_);
lean_dec_ref(v_setup_330_);
lean_dec_ref(v_relLeanFile_329_);
v_a_462_ = lean_ctor_get(v___x_458_, 0);
lean_inc(v_a_462_);
lean_dec_ref_known(v___x_458_, 1);
v___x_463_ = lean_io_error_to_string(v_a_462_);
v___x_464_ = 3;
v___x_465_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_465_, 0, v___x_463_);
lean_ctor_set_uint8(v___x_465_, sizeof(void*)*1, v___x_464_);
v___x_466_ = lean_array_get_size(v___y_456_);
v___x_467_ = lean_array_push(v___y_456_, v___x_465_);
v___x_468_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_468_, 0, v___x_466_);
lean_ctor_set(v___x_468_, 1, v___x_467_);
return v___x_468_;
}
}
else
{
lean_dec(v_c_x3f_437_);
v_args_440_ = v___y_455_;
v___y_441_ = v___y_456_;
goto v___jp_439_;
}
}
v___jp_469_:
{
uint8_t v_isModule_472_; 
v_isModule_472_ = lean_ctor_get_uint8(v_setup_330_, sizeof(void*)*7);
if (v_isModule_472_ == 0)
{
v___y_455_ = v_args_470_;
v___y_456_ = v___y_471_;
goto v___jp_454_;
}
else
{
lean_object* v_options_473_; lean_object* v_opts_474_; lean_object* v___x_475_; uint8_t v___x_476_; 
v_options_473_ = lean_ctor_get(v_setup_330_, 6);
lean_inc(v_options_473_);
v_opts_474_ = l_Lean_LeanOptions_toOptions(v_options_473_);
v___x_475_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_476_ = l_Lean_Option_get___at___00Lake_compileLeanModule_spec__3(v_opts_474_, v___x_475_);
lean_dec_ref(v_opts_474_);
if (v___x_476_ == 0)
{
v___y_455_ = v_args_470_;
v___y_456_ = v___y_471_;
goto v___jp_454_;
}
else
{
lean_dec(v_c_x3f_437_);
v_args_440_ = v_args_470_;
v___y_441_ = v___y_471_;
goto v___jp_439_;
}
}
}
v___jp_477_:
{
if (lean_obj_tag(v_ilean_x3f_436_) == 1)
{
lean_object* v_val_480_; lean_object* v___x_481_; 
v_val_480_ = lean_ctor_get(v_ilean_x3f_436_, 0);
lean_inc_n(v_val_480_, 2);
lean_dec_ref_known(v_ilean_x3f_436_, 1);
v___x_481_ = l_Lake_createParentDirs(v_val_480_);
if (lean_ptr_tag(v___x_481_) == 0)
{
lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; 
lean_dec_ref_known(v___x_481_, 1);
v___x_482_ = lean_obj_once(&l_Lake_compileLeanModule___closed__11, &l_Lake_compileLeanModule___closed__11_once, _init_l_Lake_compileLeanModule___closed__11);
v___x_483_ = lean_array_push(v___x_482_, v_val_480_);
v___x_484_ = l_Array_append___redArg(v_args_478_, v___x_483_);
lean_dec_ref(v___x_483_);
v_args_470_ = v___x_484_;
v___y_471_ = v___y_479_;
goto v___jp_469_;
}
else
{
lean_object* v_a_485_; lean_object* v___x_486_; uint8_t v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; 
lean_dec(v_val_480_);
lean_dec_ref(v_args_478_);
lean_dec(v_bc_x3f_438_);
lean_dec(v_c_x3f_437_);
lean_dec_ref(v_lean_335_);
lean_dec(v_leanPath_334_);
lean_dec_ref(v_setupFile_331_);
lean_dec_ref(v_setup_330_);
lean_dec_ref(v_relLeanFile_329_);
v_a_485_ = lean_ctor_get(v___x_481_, 0);
lean_inc(v_a_485_);
lean_dec_ref_known(v___x_481_, 1);
v___x_486_ = lean_io_error_to_string(v_a_485_);
v___x_487_ = 3;
v___x_488_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_488_, 0, v___x_486_);
lean_ctor_set_uint8(v___x_488_, sizeof(void*)*1, v___x_487_);
v___x_489_ = lean_array_get_size(v___y_479_);
v___x_490_ = lean_array_push(v___y_479_, v___x_488_);
v___x_491_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_491_, 0, v___x_489_);
lean_ctor_set(v___x_491_, 1, v___x_490_);
return v___x_491_;
}
}
else
{
lean_dec(v_ilean_x3f_436_);
v_args_470_ = v_args_478_;
v___y_471_ = v___y_479_;
goto v___jp_469_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileLeanModule___boxed(lean_object* v_leanFile_505_, lean_object* v_relLeanFile_506_, lean_object* v_setup_507_, lean_object* v_setupFile_508_, lean_object* v_arts_509_, lean_object* v_leanArgs_510_, lean_object* v_leanPath_511_, lean_object* v_lean_512_, lean_object* v_a_513_, lean_object* v_a_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l_Lake_compileLeanModule(v_leanFile_505_, v_relLeanFile_506_, v_setup_507_, v_setupFile_508_, v_arts_509_, v_leanArgs_510_, v_leanPath_511_, v_lean_512_, v_a_513_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2(lean_object* v_relLeanFile_516_, lean_object* v___x_517_, lean_object* v___x_518_, lean_object* v___x_519_, lean_object* v_inst_520_, lean_object* v_R_521_, lean_object* v_a_522_, lean_object* v_b_523_, lean_object* v_c_524_, lean_object* v___y_525_){
_start:
{
lean_object* v___x_527_; 
v___x_527_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___redArg(v_relLeanFile_516_, v___x_517_, v___x_518_, v___x_519_, v_a_522_, v_b_523_, v___y_525_);
return v___x_527_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2___boxed(lean_object* v_relLeanFile_528_, lean_object* v___x_529_, lean_object* v___x_530_, lean_object* v___x_531_, lean_object* v_inst_532_, lean_object* v_R_533_, lean_object* v_a_534_, lean_object* v_b_535_, lean_object* v_c_536_, lean_object* v___y_537_, lean_object* v___y_538_){
_start:
{
lean_object* v_res_539_; 
v_res_539_ = l_WellFounded_opaqueFix_u2083___at___00Lake_compileLeanModule_spec__2(v_relLeanFile_528_, v___x_529_, v___x_530_, v___x_531_, v_inst_532_, v_R_533_, v_a_534_, v_b_535_, v_c_536_, v___y_537_);
lean_dec_ref(v___x_530_);
lean_dec_ref(v___x_529_);
return v_res_539_;
}
}
static lean_object* _init_l_Lake_compileO___closed__0(void){
_start:
{
lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_540_ = ((lean_object*)(l_Lake_compileLeanModule___closed__8));
v___x_541_ = lean_unsigned_to_nat(4u);
v___x_542_ = lean_mk_empty_array_with_capacity(v___x_541_);
v___x_543_ = lean_array_push(v___x_542_, v___x_540_);
return v___x_543_;
}
}
static lean_object* _init_l_Lake_compileO___closed__1(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_544_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_545_ = lean_obj_once(&l_Lake_compileO___closed__0, &l_Lake_compileO___closed__0_once, _init_l_Lake_compileO___closed__0);
v___x_546_ = lean_array_push(v___x_545_, v___x_544_);
return v___x_546_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileO(lean_object* v_oFile_549_, lean_object* v_srcFile_550_, lean_object* v_moreArgs_551_, lean_object* v_compiler_552_, lean_object* v_a_553_){
_start:
{
lean_object* v___x_555_; 
lean_inc_ref(v_oFile_549_);
v___x_555_ = l_Lake_createParentDirs(v_oFile_549_);
if (lean_ptr_tag(v___x_555_) == 0)
{
lean_object* v___x_556_; lean_object* v___x_557_; lean_object* v___x_558_; lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; uint8_t v___x_563_; uint8_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; 
lean_dec_ref_known(v___x_555_, 1);
v___x_556_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_557_ = lean_obj_once(&l_Lake_compileO___closed__1, &l_Lake_compileO___closed__1_once, _init_l_Lake_compileO___closed__1);
v___x_558_ = lean_array_push(v___x_557_, v_oFile_549_);
v___x_559_ = lean_array_push(v___x_558_, v_srcFile_550_);
v___x_560_ = l_Array_append___redArg(v___x_559_, v_moreArgs_551_);
v___x_561_ = lean_box(0);
v___x_562_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_563_ = 1;
v___x_564_ = 0;
v___x_565_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_565_, 0, v___x_556_);
lean_ctor_set(v___x_565_, 1, v_compiler_552_);
lean_ctor_set(v___x_565_, 2, v___x_560_);
lean_ctor_set(v___x_565_, 3, v___x_561_);
lean_ctor_set(v___x_565_, 4, v___x_562_);
lean_ctor_set_uint8(v___x_565_, sizeof(void*)*5, v___x_563_);
lean_ctor_set_uint8(v___x_565_, sizeof(void*)*5 + 1, v___x_564_);
v___x_566_ = l_Lake_proc(v___x_565_, v___x_564_, v___x_561_, v_a_553_);
return v___x_566_;
}
else
{
lean_object* v_a_567_; lean_object* v___x_568_; uint8_t v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; 
lean_dec_ref(v_compiler_552_);
lean_dec_ref(v_srcFile_550_);
lean_dec_ref(v_oFile_549_);
v_a_567_ = lean_ctor_get(v___x_555_, 0);
lean_inc(v_a_567_);
lean_dec_ref_known(v___x_555_, 1);
v___x_568_ = lean_io_error_to_string(v_a_567_);
v___x_569_ = 3;
v___x_570_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_570_, 0, v___x_568_);
lean_ctor_set_uint8(v___x_570_, sizeof(void*)*1, v___x_569_);
v___x_571_ = lean_array_get_size(v_a_553_);
v___x_572_ = lean_array_push(v_a_553_, v___x_570_);
v___x_573_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_573_, 0, v___x_571_);
lean_ctor_set(v___x_573_, 1, v___x_572_);
return v___x_573_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileO___boxed(lean_object* v_oFile_574_, lean_object* v_srcFile_575_, lean_object* v_moreArgs_576_, lean_object* v_compiler_577_, lean_object* v_a_578_, lean_object* v_a_579_){
_start:
{
lean_object* v_res_580_; 
v_res_580_ = l_Lake_compileO(v_oFile_574_, v_srcFile_575_, v_moreArgs_576_, v_compiler_577_, v_a_578_);
lean_dec_ref(v_moreArgs_576_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(lean_object* v___x_581_, lean_object* v___y_582_, lean_object* v_a_583_, lean_object* v_b_584_){
_start:
{
uint8_t v_decide_585_; 
v_decide_585_ = lean_nat_dec_eq(v_a_583_, v___x_581_);
if (v_decide_585_ == 0)
{
uint32_t v___x_586_; lean_object* v___x_587_; uint32_t v___x_588_; uint8_t v___x_593_; 
v___x_586_ = lean_string_utf8_get_fast(v___y_582_, v_a_583_);
v___x_587_ = lean_string_utf8_next_fast(v___y_582_, v_a_583_);
lean_dec(v_a_583_);
v___x_588_ = 92;
v___x_593_ = lean_uint32_dec_eq(v___x_586_, v___x_588_);
if (v___x_593_ == 0)
{
uint32_t v___x_594_; uint8_t v___x_595_; 
v___x_594_ = 34;
v___x_595_ = lean_uint32_dec_eq(v___x_586_, v___x_594_);
if (v___x_595_ == 0)
{
lean_object* v___x_596_; 
v___x_596_ = lean_string_push(v_b_584_, v___x_586_);
v_a_583_ = v___x_587_;
v_b_584_ = v___x_596_;
goto _start;
}
else
{
goto v___jp_589_;
}
}
else
{
goto v___jp_589_;
}
v___jp_589_:
{
lean_object* v___x_590_; lean_object* v___x_591_; 
v___x_590_ = lean_string_push(v_b_584_, v___x_588_);
v___x_591_ = lean_string_push(v___x_590_, v___x_586_);
v_a_583_ = v___x_587_;
v_b_584_ = v___x_591_;
goto _start;
}
}
else
{
lean_dec(v_a_583_);
return v_b_584_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg___boxed(lean_object* v___x_598_, lean_object* v___y_599_, lean_object* v_a_600_, lean_object* v_b_601_){
_start:
{
lean_object* v_res_602_; 
v_res_602_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(v___x_598_, v___y_599_, v_a_600_, v_b_601_);
lean_dec_ref(v___y_599_);
lean_dec(v___x_598_);
return v_res_602_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(lean_object* v_a_605_, lean_object* v_as_606_, size_t v_i_607_, size_t v_stop_608_, lean_object* v_b_609_, lean_object* v___y_610_){
_start:
{
uint8_t v___x_612_; 
v___x_612_ = lean_usize_dec_eq(v_i_607_, v_stop_608_);
if (v___x_612_ == 0)
{
lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; 
v___x_613_ = lean_array_uget_borrowed(v_as_606_, v_i_607_);
v___x_614_ = ((lean_object*)(l_Lake_compileLeanModule___closed__3));
v___x_615_ = lean_string_utf8_byte_size(v___x_613_);
v___x_616_ = lean_unsigned_to_nat(0u);
v___x_617_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(v___x_615_, v___x_613_, v___x_616_, v___x_614_);
v___x_618_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__0));
v___x_619_ = lean_string_append(v___x_618_, v___x_617_);
lean_dec_ref(v___x_617_);
v___x_620_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___closed__1));
v___x_621_ = lean_string_append(v___x_619_, v___x_620_);
v___x_622_ = lean_io_prim_handle_put_str(v_a_605_, v___x_621_);
lean_dec_ref(v___x_621_);
if (lean_ptr_tag(v___x_622_) == 0)
{
lean_object* v_a_623_; size_t v___x_624_; size_t v___x_625_; 
v_a_623_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_a_623_);
lean_dec_ref_known(v___x_622_, 1);
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_add(v_i_607_, v___x_624_);
v_i_607_ = v___x_625_;
v_b_609_ = v_a_623_;
goto _start;
}
else
{
lean_object* v_a_627_; lean_object* v___x_628_; uint8_t v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; 
v_a_627_ = lean_ctor_get(v___x_622_, 0);
lean_inc(v_a_627_);
lean_dec_ref_known(v___x_622_, 1);
v___x_628_ = lean_io_error_to_string(v_a_627_);
v___x_629_ = 3;
v___x_630_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_630_, 0, v___x_628_);
lean_ctor_set_uint8(v___x_630_, sizeof(void*)*1, v___x_629_);
v___x_631_ = lean_array_get_size(v___y_610_);
v___x_632_ = lean_array_push(v___y_610_, v___x_630_);
v___x_633_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_633_, 0, v___x_631_);
lean_ctor_set(v___x_633_, 1, v___x_632_);
return v___x_633_;
}
}
else
{
lean_object* v___x_634_; 
v___x_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_634_, 0, v_b_609_);
lean_ctor_set(v___x_634_, 1, v___y_610_);
return v___x_634_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1___boxed(lean_object* v_a_635_, lean_object* v_as_636_, lean_object* v_i_637_, lean_object* v_stop_638_, lean_object* v_b_639_, lean_object* v___y_640_, lean_object* v___y_641_){
_start:
{
size_t v_i_boxed_642_; size_t v_stop_boxed_643_; lean_object* v_res_644_; 
v_i_boxed_642_ = lean_unbox_usize(v_i_637_);
lean_dec(v_i_637_);
v_stop_boxed_643_ = lean_unbox_usize(v_stop_638_);
lean_dec(v_stop_638_);
v_res_644_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(v_a_635_, v_as_636_, v_i_boxed_642_, v_stop_boxed_643_, v_b_639_, v___y_640_);
lean_dec_ref(v_as_636_);
lean_dec(v_a_635_);
return v_res_644_;
}
}
LEAN_EXPORT lean_object* l_Lake_mkArgs(lean_object* v_basePath_647_, lean_object* v_args_648_, lean_object* v_a_649_){
_start:
{
lean_object* v___x_651_; lean_object* v_rspFile_652_; lean_object* v_a_654_; uint8_t v___x_661_; lean_object* v___x_662_; 
v___x_651_ = ((lean_object*)(l_Lake_mkArgs___closed__0));
v_rspFile_652_ = l_System_FilePath_addExtension(v_basePath_647_, v___x_651_);
v___x_661_ = 1;
v___x_662_ = lean_io_prim_handle_mk(v_rspFile_652_, v___x_661_);
if (lean_ptr_tag(v___x_662_) == 0)
{
lean_object* v_a_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v___x_666_; 
v_a_663_ = lean_ctor_get(v___x_662_, 0);
lean_inc(v_a_663_);
lean_dec_ref_known(v___x_662_, 1);
v___x_664_ = lean_unsigned_to_nat(0u);
v___x_665_ = lean_array_get_size(v_args_648_);
v___x_666_ = lean_nat_dec_lt(v___x_664_, v___x_665_);
if (v___x_666_ == 0)
{
lean_dec(v_a_663_);
v_a_654_ = v_a_649_;
goto v___jp_653_;
}
else
{
lean_object* v___x_667_; size_t v___x_668_; size_t v___x_669_; lean_object* v___x_670_; 
v___x_667_ = lean_box(0);
v___x_668_ = ((size_t)0ULL);
v___x_669_ = lean_usize_of_nat(v___x_665_);
v___x_670_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_mkArgs_spec__1(v_a_663_, v_args_648_, v___x_668_, v___x_669_, v___x_667_, v_a_649_);
lean_dec(v_a_663_);
if (lean_ptr_tag(v___x_670_) == 0)
{
lean_object* v_a_671_; 
v_a_671_ = lean_ctor_get(v___x_670_, 1);
lean_inc(v_a_671_);
lean_dec_ref_known(v___x_670_, 2);
v_a_654_ = v_a_671_;
goto v___jp_653_;
}
else
{
lean_object* v_a_672_; lean_object* v_a_673_; lean_object* v___x_675_; uint8_t v_isShared_676_; uint8_t v_isSharedCheck_680_; 
lean_dec_ref(v_rspFile_652_);
v_a_672_ = lean_ctor_get(v___x_670_, 0);
v_a_673_ = lean_ctor_get(v___x_670_, 1);
v_isSharedCheck_680_ = !lean_is_exclusive(v___x_670_);
if (v_isSharedCheck_680_ == 0)
{
v___x_675_ = v___x_670_;
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
else
{
lean_inc(v_a_673_);
lean_inc(v_a_672_);
lean_dec(v___x_670_);
v___x_675_ = lean_box(0);
v_isShared_676_ = v_isSharedCheck_680_;
goto v_resetjp_674_;
}
v_resetjp_674_:
{
lean_object* v___x_678_; 
if (v_isShared_676_ == 0)
{
v___x_678_ = v___x_675_;
goto v_reusejp_677_;
}
else
{
lean_object* v_reuseFailAlloc_679_; 
v_reuseFailAlloc_679_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_679_, 0, v_a_672_);
lean_ctor_set(v_reuseFailAlloc_679_, 1, v_a_673_);
v___x_678_ = v_reuseFailAlloc_679_;
goto v_reusejp_677_;
}
v_reusejp_677_:
{
return v___x_678_;
}
}
}
}
}
else
{
lean_object* v_a_681_; lean_object* v___x_682_; uint8_t v___x_683_; lean_object* v___x_684_; lean_object* v___x_685_; lean_object* v___x_686_; lean_object* v___x_687_; 
lean_dec_ref(v_rspFile_652_);
v_a_681_ = lean_ctor_get(v___x_662_, 0);
lean_inc(v_a_681_);
lean_dec_ref_known(v___x_662_, 1);
v___x_682_ = lean_io_error_to_string(v_a_681_);
v___x_683_ = 3;
v___x_684_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_684_, 0, v___x_682_);
lean_ctor_set_uint8(v___x_684_, sizeof(void*)*1, v___x_683_);
v___x_685_ = lean_array_get_size(v_a_649_);
v___x_686_ = lean_array_push(v_a_649_, v___x_684_);
v___x_687_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_687_, 0, v___x_685_);
lean_ctor_set(v___x_687_, 1, v___x_686_);
return v___x_687_;
}
v___jp_653_:
{
lean_object* v___x_655_; lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; 
v___x_655_ = ((lean_object*)(l_Lake_mkArgs___closed__1));
v___x_656_ = lean_string_append(v___x_655_, v_rspFile_652_);
lean_dec_ref(v_rspFile_652_);
v___x_657_ = lean_unsigned_to_nat(1u);
v___x_658_ = lean_mk_empty_array_with_capacity(v___x_657_);
v___x_659_ = lean_array_push(v___x_658_, v___x_656_);
v___x_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_660_, 0, v___x_659_);
lean_ctor_set(v___x_660_, 1, v_a_654_);
return v___x_660_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_mkArgs___boxed(lean_object* v_basePath_688_, lean_object* v_args_689_, lean_object* v_a_690_, lean_object* v_a_691_){
_start:
{
lean_object* v_res_692_; 
v_res_692_ = l_Lake_mkArgs(v_basePath_688_, v_args_689_, v_a_690_);
lean_dec_ref(v_args_689_);
return v_res_692_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0(lean_object* v___x_693_, lean_object* v___x_694_, lean_object* v___y_695_, lean_object* v_inst_696_, lean_object* v_R_697_, lean_object* v_a_698_, lean_object* v_b_699_, lean_object* v_c_700_){
_start:
{
lean_object* v___x_701_; 
v___x_701_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___redArg(v___x_694_, v___y_695_, v_a_698_, v_b_699_);
return v___x_701_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0___boxed(lean_object* v___x_702_, lean_object* v___x_703_, lean_object* v___y_704_, lean_object* v_inst_705_, lean_object* v_R_706_, lean_object* v_a_707_, lean_object* v_b_708_, lean_object* v_c_709_){
_start:
{
lean_object* v_res_710_; 
v_res_710_ = l_WellFounded_opaqueFix_u2083___at___00Lake_mkArgs_spec__0(v___x_702_, v___x_703_, v___y_704_, v_inst_705_, v_R_706_, v_a_707_, v_b_708_, v_c_709_);
lean_dec_ref(v___y_704_);
lean_dec(v___x_703_);
lean_dec_ref(v___x_702_);
return v_res_710_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(size_t v_sz_711_, size_t v_i_712_, lean_object* v_bs_713_){
_start:
{
uint8_t v___x_714_; 
v___x_714_ = lean_usize_dec_lt(v_i_712_, v_sz_711_);
if (v___x_714_ == 0)
{
return v_bs_713_;
}
else
{
lean_object* v_v_715_; lean_object* v___x_716_; lean_object* v_bs_x27_717_; size_t v___x_718_; size_t v___x_719_; lean_object* v___x_720_; 
v_v_715_ = lean_array_uget(v_bs_713_, v_i_712_);
v___x_716_ = lean_unsigned_to_nat(0u);
v_bs_x27_717_ = lean_array_uset(v_bs_713_, v_i_712_, v___x_716_);
v___x_718_ = ((size_t)1ULL);
v___x_719_ = lean_usize_add(v_i_712_, v___x_718_);
v___x_720_ = lean_array_uset(v_bs_x27_717_, v_i_712_, v_v_715_);
v_i_712_ = v___x_719_;
v_bs_713_ = v___x_720_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0___boxed(lean_object* v_sz_722_, lean_object* v_i_723_, lean_object* v_bs_724_){
_start:
{
size_t v_sz_boxed_725_; size_t v_i_boxed_726_; lean_object* v_res_727_; 
v_sz_boxed_725_ = lean_unbox_usize(v_sz_722_);
lean_dec(v_sz_722_);
v_i_boxed_726_ = lean_unbox_usize(v_i_723_);
lean_dec(v_i_723_);
v_res_727_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(v_sz_boxed_725_, v_i_boxed_726_, v_bs_724_);
return v_res_727_;
}
}
static lean_object* _init_l_Lake_compileStaticLib___closed__3(void){
_start:
{
lean_object* v___x_734_; lean_object* v___x_735_; lean_object* v___x_736_; 
v___x_734_ = ((lean_object*)(l_Lake_compileStaticLib___closed__2));
v___x_735_ = ((lean_object*)(l_Lake_compileStaticLib___closed__1));
v___x_736_ = lean_array_push(v___x_735_, v___x_734_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileStaticLib(lean_object* v_libFile_737_, lean_object* v_oFiles_738_, lean_object* v_ar_739_, uint8_t v_thin_740_, lean_object* v_a_741_){
_start:
{
lean_object* v___x_743_; 
lean_inc_ref(v_libFile_737_);
v___x_743_ = l_Lake_createParentDirs(v_libFile_737_);
if (lean_ptr_tag(v___x_743_) == 0)
{
lean_object* v___x_744_; 
lean_dec_ref_known(v___x_743_, 1);
v___x_744_ = l_Lake_removeFileIfExists(v_libFile_737_);
if (lean_ptr_tag(v___x_744_) == 0)
{
lean_object* v___x_745_; uint8_t v___x_746_; lean_object* v___y_748_; 
lean_dec_ref_known(v___x_744_, 1);
v___x_745_ = ((lean_object*)(l_Lake_compileStaticLib___closed__1));
v___x_746_ = 1;
if (v_thin_740_ == 0)
{
v___y_748_ = v___x_745_;
goto v___jp_747_;
}
else
{
lean_object* v___x_772_; 
v___x_772_ = lean_obj_once(&l_Lake_compileStaticLib___closed__3, &l_Lake_compileStaticLib___closed__3_once, _init_l_Lake_compileStaticLib___closed__3);
v___y_748_ = v___x_772_;
goto v___jp_747_;
}
v___jp_747_:
{
size_t v_sz_749_; size_t v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; 
v_sz_749_ = lean_array_size(v_oFiles_738_);
v___x_750_ = ((size_t)0ULL);
v___x_751_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_compileStaticLib_spec__0(v_sz_749_, v___x_750_, v_oFiles_738_);
lean_inc_ref(v_libFile_737_);
v___x_752_ = l_Lake_mkArgs(v_libFile_737_, v___x_751_, v_a_741_);
lean_dec_ref(v___x_751_);
if (lean_ptr_tag(v___x_752_) == 0)
{
lean_object* v_a_753_; lean_object* v_a_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; uint8_t v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; 
v_a_753_ = lean_ctor_get(v___x_752_, 0);
lean_inc(v_a_753_);
v_a_754_ = lean_ctor_get(v___x_752_, 1);
lean_inc(v_a_754_);
lean_dec_ref_known(v___x_752_, 2);
lean_inc_ref(v___y_748_);
v___x_755_ = lean_array_push(v___y_748_, v_libFile_737_);
v___x_756_ = l_Array_append___redArg(v___x_755_, v_a_753_);
lean_dec(v_a_753_);
v___x_757_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_758_ = lean_box(0);
v___x_759_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_760_ = 0;
v___x_761_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_761_, 0, v___x_757_);
lean_ctor_set(v___x_761_, 1, v_ar_739_);
lean_ctor_set(v___x_761_, 2, v___x_756_);
lean_ctor_set(v___x_761_, 3, v___x_758_);
lean_ctor_set(v___x_761_, 4, v___x_759_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*5, v___x_746_);
lean_ctor_set_uint8(v___x_761_, sizeof(void*)*5 + 1, v___x_760_);
v___x_762_ = l_Lake_proc(v___x_761_, v___x_760_, v___x_758_, v_a_754_);
return v___x_762_;
}
else
{
lean_object* v_a_763_; lean_object* v_a_764_; lean_object* v___x_766_; uint8_t v_isShared_767_; uint8_t v_isSharedCheck_771_; 
lean_dec_ref(v_ar_739_);
lean_dec_ref(v_libFile_737_);
v_a_763_ = lean_ctor_get(v___x_752_, 0);
v_a_764_ = lean_ctor_get(v___x_752_, 1);
v_isSharedCheck_771_ = !lean_is_exclusive(v___x_752_);
if (v_isSharedCheck_771_ == 0)
{
v___x_766_ = v___x_752_;
v_isShared_767_ = v_isSharedCheck_771_;
goto v_resetjp_765_;
}
else
{
lean_inc(v_a_764_);
lean_inc(v_a_763_);
lean_dec(v___x_752_);
v___x_766_ = lean_box(0);
v_isShared_767_ = v_isSharedCheck_771_;
goto v_resetjp_765_;
}
v_resetjp_765_:
{
lean_object* v___x_769_; 
if (v_isShared_767_ == 0)
{
v___x_769_ = v___x_766_;
goto v_reusejp_768_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v_a_763_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v_a_764_);
v___x_769_ = v_reuseFailAlloc_770_;
goto v_reusejp_768_;
}
v_reusejp_768_:
{
return v___x_769_;
}
}
}
}
}
else
{
lean_object* v_a_773_; lean_object* v___x_774_; uint8_t v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; 
lean_dec_ref(v_ar_739_);
lean_dec_ref(v_oFiles_738_);
lean_dec_ref(v_libFile_737_);
v_a_773_ = lean_ctor_get(v___x_744_, 0);
lean_inc(v_a_773_);
lean_dec_ref_known(v___x_744_, 1);
v___x_774_ = lean_io_error_to_string(v_a_773_);
v___x_775_ = 3;
v___x_776_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_776_, 0, v___x_774_);
lean_ctor_set_uint8(v___x_776_, sizeof(void*)*1, v___x_775_);
v___x_777_ = lean_array_get_size(v_a_741_);
v___x_778_ = lean_array_push(v_a_741_, v___x_776_);
v___x_779_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_779_, 0, v___x_777_);
lean_ctor_set(v___x_779_, 1, v___x_778_);
return v___x_779_;
}
}
else
{
lean_object* v_a_780_; lean_object* v___x_781_; uint8_t v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; 
lean_dec_ref(v_ar_739_);
lean_dec_ref(v_oFiles_738_);
lean_dec_ref(v_libFile_737_);
v_a_780_ = lean_ctor_get(v___x_743_, 0);
lean_inc(v_a_780_);
lean_dec_ref_known(v___x_743_, 1);
v___x_781_ = lean_io_error_to_string(v_a_780_);
v___x_782_ = 3;
v___x_783_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_783_, 0, v___x_781_);
lean_ctor_set_uint8(v___x_783_, sizeof(void*)*1, v___x_782_);
v___x_784_ = lean_array_get_size(v_a_741_);
v___x_785_ = lean_array_push(v_a_741_, v___x_783_);
v___x_786_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_786_, 0, v___x_784_);
lean_ctor_set(v___x_786_, 1, v___x_785_);
return v___x_786_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileStaticLib___boxed(lean_object* v_libFile_787_, lean_object* v_oFiles_788_, lean_object* v_ar_789_, lean_object* v_thin_790_, lean_object* v_a_791_, lean_object* v_a_792_){
_start:
{
uint8_t v_thin_boxed_793_; lean_object* v_res_794_; 
v_thin_boxed_793_ = lean_unbox(v_thin_790_);
v_res_794_ = l_Lake_compileStaticLib(v_libFile_787_, v_oFiles_788_, v_ar_789_, v_thin_boxed_793_, v_a_791_);
return v_res_794_;
}
}
static lean_object* _init_l_Lake_compileSharedLib___closed__1(void){
_start:
{
lean_object* v___x_796_; lean_object* v___x_797_; lean_object* v___x_798_; lean_object* v___x_799_; 
v___x_796_ = ((lean_object*)(l_Lake_compileSharedLib___closed__0));
v___x_797_ = lean_unsigned_to_nat(3u);
v___x_798_ = lean_mk_empty_array_with_capacity(v___x_797_);
v___x_799_ = lean_array_push(v___x_798_, v___x_796_);
return v___x_799_;
}
}
static lean_object* _init_l_Lake_compileSharedLib___closed__2(void){
_start:
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; 
v___x_800_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_801_ = lean_obj_once(&l_Lake_compileSharedLib___closed__1, &l_Lake_compileSharedLib___closed__1_once, _init_l_Lake_compileSharedLib___closed__1);
v___x_802_ = lean_array_push(v___x_801_, v___x_800_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileSharedLib(lean_object* v_libFile_804_, lean_object* v_linkArgs_805_, lean_object* v_linker_806_, lean_object* v_macosxDeploymentTarget_x3f_807_, lean_object* v_a_808_){
_start:
{
lean_object* v___x_810_; 
lean_inc_ref(v_libFile_804_);
v___x_810_ = l_Lake_createParentDirs(v_libFile_804_);
if (lean_ptr_tag(v___x_810_) == 0)
{
lean_object* v___x_811_; 
lean_dec_ref_known(v___x_810_, 1);
lean_inc_ref(v_libFile_804_);
v___x_811_ = l_Lake_mkArgs(v_libFile_804_, v_linkArgs_805_, v_a_808_);
if (lean_ptr_tag(v___x_811_) == 0)
{
lean_object* v_a_812_; lean_object* v_a_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___y_820_; 
v_a_812_ = lean_ctor_get(v___x_811_, 0);
lean_inc(v_a_812_);
v_a_813_ = lean_ctor_get(v___x_811_, 1);
lean_inc(v_a_813_);
lean_dec_ref_known(v___x_811_, 2);
v___x_814_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_815_ = lean_obj_once(&l_Lake_compileSharedLib___closed__2, &l_Lake_compileSharedLib___closed__2_once, _init_l_Lake_compileSharedLib___closed__2);
v___x_816_ = lean_array_push(v___x_815_, v_libFile_804_);
v___x_817_ = l_Array_append___redArg(v___x_816_, v_a_812_);
lean_dec(v_a_812_);
v___x_818_ = lean_box(0);
if (!lean_is_scalar(v_macosxDeploymentTarget_x3f_807_))
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_826_ = ((lean_object*)(l_Lake_compileSharedLib___closed__3));
v___x_827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_827_, 0, v___x_826_);
lean_ctor_set(v___x_827_, 1, v_macosxDeploymentTarget_x3f_807_);
v___x_828_ = lean_unsigned_to_nat(1u);
v___x_829_ = lean_mk_empty_array_with_capacity(v___x_828_);
v___x_830_ = lean_array_push(v___x_829_, v___x_827_);
v___y_820_ = v___x_830_;
goto v___jp_819_;
}
else
{
lean_object* v___x_825_; 
v___x_825_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___y_820_ = v___x_825_;
goto v___jp_819_;
}
v___jp_819_:
{
uint8_t v___x_821_; uint8_t v___x_822_; lean_object* v___x_823_; lean_object* v___x_824_; 
v___x_821_ = 1;
v___x_822_ = 0;
v___x_823_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_823_, 0, v___x_814_);
lean_ctor_set(v___x_823_, 1, v_linker_806_);
lean_ctor_set(v___x_823_, 2, v___x_817_);
lean_ctor_set(v___x_823_, 3, v___x_818_);
lean_ctor_set(v___x_823_, 4, v___y_820_);
lean_ctor_set_uint8(v___x_823_, sizeof(void*)*5, v___x_821_);
lean_ctor_set_uint8(v___x_823_, sizeof(void*)*5 + 1, v___x_822_);
v___x_824_ = l_Lake_proc(v___x_823_, v___x_822_, v___x_818_, v_a_813_);
return v___x_824_;
}
}
else
{
lean_object* v_a_831_; lean_object* v_a_832_; lean_object* v___x_834_; uint8_t v_isShared_835_; uint8_t v_isSharedCheck_839_; 
lean_dec(v_macosxDeploymentTarget_x3f_807_);
lean_dec_ref(v_linker_806_);
lean_dec_ref(v_libFile_804_);
v_a_831_ = lean_ctor_get(v___x_811_, 0);
v_a_832_ = lean_ctor_get(v___x_811_, 1);
v_isSharedCheck_839_ = !lean_is_exclusive(v___x_811_);
if (v_isSharedCheck_839_ == 0)
{
v___x_834_ = v___x_811_;
v_isShared_835_ = v_isSharedCheck_839_;
goto v_resetjp_833_;
}
else
{
lean_inc(v_a_832_);
lean_inc(v_a_831_);
lean_dec(v___x_811_);
v___x_834_ = lean_box(0);
v_isShared_835_ = v_isSharedCheck_839_;
goto v_resetjp_833_;
}
v_resetjp_833_:
{
lean_object* v___x_837_; 
if (v_isShared_835_ == 0)
{
v___x_837_ = v___x_834_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v_a_831_);
lean_ctor_set(v_reuseFailAlloc_838_, 1, v_a_832_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
return v___x_837_;
}
}
}
}
else
{
lean_object* v_a_840_; lean_object* v___x_841_; uint8_t v___x_842_; lean_object* v___x_843_; lean_object* v___x_844_; lean_object* v___x_845_; lean_object* v___x_846_; 
lean_dec(v_macosxDeploymentTarget_x3f_807_);
lean_dec_ref(v_linker_806_);
lean_dec_ref(v_libFile_804_);
v_a_840_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_a_840_);
lean_dec_ref_known(v___x_810_, 1);
v___x_841_ = lean_io_error_to_string(v_a_840_);
v___x_842_ = 3;
v___x_843_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_843_, 0, v___x_841_);
lean_ctor_set_uint8(v___x_843_, sizeof(void*)*1, v___x_842_);
v___x_844_ = lean_array_get_size(v_a_808_);
v___x_845_ = lean_array_push(v_a_808_, v___x_843_);
v___x_846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_846_, 0, v___x_844_);
lean_ctor_set(v___x_846_, 1, v___x_845_);
return v___x_846_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileSharedLib___boxed(lean_object* v_libFile_847_, lean_object* v_linkArgs_848_, lean_object* v_linker_849_, lean_object* v_macosxDeploymentTarget_x3f_850_, lean_object* v_a_851_, lean_object* v_a_852_){
_start:
{
lean_object* v_res_853_; 
v_res_853_ = l_Lake_compileSharedLib(v_libFile_847_, v_linkArgs_848_, v_linker_849_, v_macosxDeploymentTarget_x3f_850_, v_a_851_);
lean_dec_ref(v_linkArgs_848_);
return v_res_853_;
}
}
LEAN_EXPORT lean_object* l_Lake_compileExe(lean_object* v_binFile_854_, lean_object* v_linkArgs_855_, lean_object* v_linker_856_, lean_object* v_macosxDeploymentTarget_x3f_857_, lean_object* v_a_858_){
_start:
{
lean_object* v___x_860_; 
lean_inc_ref(v_binFile_854_);
v___x_860_ = l_Lake_createParentDirs(v_binFile_854_);
if (lean_ptr_tag(v___x_860_) == 0)
{
lean_object* v___x_861_; 
lean_dec_ref_known(v___x_860_, 1);
lean_inc_ref(v_binFile_854_);
v___x_861_ = l_Lake_mkArgs(v_binFile_854_, v_linkArgs_855_, v_a_858_);
if (lean_ptr_tag(v___x_861_) == 0)
{
lean_object* v_a_862_; lean_object* v_a_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___y_872_; 
v_a_862_ = lean_ctor_get(v___x_861_, 0);
lean_inc(v_a_862_);
v_a_863_ = lean_ctor_get(v___x_861_, 1);
lean_inc(v_a_863_);
lean_dec_ref_known(v___x_861_, 2);
v___x_864_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_865_ = lean_unsigned_to_nat(2u);
v___x_866_ = lean_mk_empty_array_with_capacity(v___x_865_);
lean_dec_ref(v___x_866_);
v___x_867_ = lean_obj_once(&l_Lake_compileLeanModule___closed__13, &l_Lake_compileLeanModule___closed__13_once, _init_l_Lake_compileLeanModule___closed__13);
v___x_868_ = lean_array_push(v___x_867_, v_binFile_854_);
v___x_869_ = l_Array_append___redArg(v___x_868_, v_a_862_);
lean_dec(v_a_862_);
v___x_870_ = lean_box(0);
if (!lean_is_scalar(v_macosxDeploymentTarget_x3f_857_))
{
lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v___x_878_ = ((lean_object*)(l_Lake_compileSharedLib___closed__3));
v___x_879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_879_, 0, v___x_878_);
lean_ctor_set(v___x_879_, 1, v_macosxDeploymentTarget_x3f_857_);
v___x_880_ = lean_unsigned_to_nat(1u);
v___x_881_ = lean_mk_empty_array_with_capacity(v___x_880_);
v___x_882_ = lean_array_push(v___x_881_, v___x_879_);
v___y_872_ = v___x_882_;
goto v___jp_871_;
}
else
{
lean_object* v___x_877_; 
v___x_877_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___y_872_ = v___x_877_;
goto v___jp_871_;
}
v___jp_871_:
{
uint8_t v___x_873_; uint8_t v___x_874_; lean_object* v___x_875_; lean_object* v___x_876_; 
v___x_873_ = 1;
v___x_874_ = 0;
v___x_875_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_875_, 0, v___x_864_);
lean_ctor_set(v___x_875_, 1, v_linker_856_);
lean_ctor_set(v___x_875_, 2, v___x_869_);
lean_ctor_set(v___x_875_, 3, v___x_870_);
lean_ctor_set(v___x_875_, 4, v___y_872_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*5, v___x_873_);
lean_ctor_set_uint8(v___x_875_, sizeof(void*)*5 + 1, v___x_874_);
v___x_876_ = l_Lake_proc(v___x_875_, v___x_874_, v___x_870_, v_a_863_);
return v___x_876_;
}
}
else
{
lean_object* v_a_883_; lean_object* v_a_884_; lean_object* v___x_886_; uint8_t v_isShared_887_; uint8_t v_isSharedCheck_891_; 
lean_dec(v_macosxDeploymentTarget_x3f_857_);
lean_dec_ref(v_linker_856_);
lean_dec_ref(v_binFile_854_);
v_a_883_ = lean_ctor_get(v___x_861_, 0);
v_a_884_ = lean_ctor_get(v___x_861_, 1);
v_isSharedCheck_891_ = !lean_is_exclusive(v___x_861_);
if (v_isSharedCheck_891_ == 0)
{
v___x_886_ = v___x_861_;
v_isShared_887_ = v_isSharedCheck_891_;
goto v_resetjp_885_;
}
else
{
lean_inc(v_a_884_);
lean_inc(v_a_883_);
lean_dec(v___x_861_);
v___x_886_ = lean_box(0);
v_isShared_887_ = v_isSharedCheck_891_;
goto v_resetjp_885_;
}
v_resetjp_885_:
{
lean_object* v___x_889_; 
if (v_isShared_887_ == 0)
{
v___x_889_ = v___x_886_;
goto v_reusejp_888_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v_a_883_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_a_884_);
v___x_889_ = v_reuseFailAlloc_890_;
goto v_reusejp_888_;
}
v_reusejp_888_:
{
return v___x_889_;
}
}
}
}
else
{
lean_object* v_a_892_; lean_object* v___x_893_; uint8_t v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
lean_dec(v_macosxDeploymentTarget_x3f_857_);
lean_dec_ref(v_linker_856_);
lean_dec_ref(v_binFile_854_);
v_a_892_ = lean_ctor_get(v___x_860_, 0);
lean_inc(v_a_892_);
lean_dec_ref_known(v___x_860_, 1);
v___x_893_ = lean_io_error_to_string(v_a_892_);
v___x_894_ = 3;
v___x_895_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_895_, 0, v___x_893_);
lean_ctor_set_uint8(v___x_895_, sizeof(void*)*1, v___x_894_);
v___x_896_ = lean_array_get_size(v_a_858_);
v___x_897_ = lean_array_push(v_a_858_, v___x_895_);
v___x_898_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_898_, 0, v___x_896_);
lean_ctor_set(v___x_898_, 1, v___x_897_);
return v___x_898_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_compileExe___boxed(lean_object* v_binFile_899_, lean_object* v_linkArgs_900_, lean_object* v_linker_901_, lean_object* v_macosxDeploymentTarget_x3f_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_res_905_; 
v_res_905_ = l_Lake_compileExe(v_binFile_899_, v_linkArgs_900_, v_linker_901_, v_macosxDeploymentTarget_x3f_902_, v_a_903_);
lean_dec_ref(v_linkArgs_900_);
return v_res_905_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1(void){
_start:
{
lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; 
v___x_907_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__0));
v___x_908_ = lean_unsigned_to_nat(2u);
v___x_909_ = lean_mk_empty_array_with_capacity(v___x_908_);
v___x_910_ = lean_array_push(v___x_909_, v___x_907_);
return v___x_910_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(lean_object* v_as_911_, size_t v_i_912_, size_t v_stop_913_, lean_object* v_b_914_){
_start:
{
uint8_t v___x_915_; 
v___x_915_ = lean_usize_dec_eq(v_i_912_, v_stop_913_);
if (v___x_915_ == 0)
{
lean_object* v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; size_t v___x_920_; size_t v___x_921_; 
v___x_916_ = lean_array_uget_borrowed(v_as_911_, v_i_912_);
v___x_917_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___closed__1);
lean_inc(v___x_916_);
v___x_918_ = lean_array_push(v___x_917_, v___x_916_);
v___x_919_ = l_Array_append___redArg(v_b_914_, v___x_918_);
lean_dec_ref(v___x_918_);
v___x_920_ = ((size_t)1ULL);
v___x_921_ = lean_usize_add(v_i_912_, v___x_920_);
v_i_912_ = v___x_921_;
v_b_914_ = v___x_919_;
goto _start;
}
else
{
return v_b_914_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0___boxed(lean_object* v_as_923_, lean_object* v_i_924_, lean_object* v_stop_925_, lean_object* v_b_926_){
_start:
{
size_t v_i_boxed_927_; size_t v_stop_boxed_928_; lean_object* v_res_929_; 
v_i_boxed_927_ = lean_unbox_usize(v_i_924_);
lean_dec(v_i_924_);
v_stop_boxed_928_ = lean_unbox_usize(v_stop_925_);
lean_dec(v_stop_925_);
v_res_929_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(v_as_923_, v_i_boxed_927_, v_stop_boxed_928_, v_b_926_);
lean_dec_ref(v_as_923_);
return v_res_929_;
}
}
static lean_object* _init_l_Lake_download___closed__6(void){
_start:
{
lean_object* v___x_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; 
v___x_936_ = ((lean_object*)(l_Lake_download___closed__2));
v___x_937_ = lean_unsigned_to_nat(7u);
v___x_938_ = lean_mk_empty_array_with_capacity(v___x_937_);
v___x_939_ = lean_array_push(v___x_938_, v___x_936_);
return v___x_939_;
}
}
static lean_object* _init_l_Lake_download___closed__7(void){
_start:
{
lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; 
v___x_940_ = ((lean_object*)(l_Lake_download___closed__3));
v___x_941_ = lean_obj_once(&l_Lake_download___closed__6, &l_Lake_download___closed__6_once, _init_l_Lake_download___closed__6);
v___x_942_ = lean_array_push(v___x_941_, v___x_940_);
return v___x_942_;
}
}
static lean_object* _init_l_Lake_download___closed__8(void){
_start:
{
lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v___x_943_ = ((lean_object*)(l_Lake_download___closed__4));
v___x_944_ = lean_obj_once(&l_Lake_download___closed__7, &l_Lake_download___closed__7_once, _init_l_Lake_download___closed__7);
v___x_945_ = lean_array_push(v___x_944_, v___x_943_);
return v___x_945_;
}
}
static lean_object* _init_l_Lake_download___closed__9(void){
_start:
{
lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; 
v___x_946_ = ((lean_object*)(l_Lake_compileLeanModule___closed__12));
v___x_947_ = lean_obj_once(&l_Lake_download___closed__8, &l_Lake_download___closed__8_once, _init_l_Lake_download___closed__8);
v___x_948_ = lean_array_push(v___x_947_, v___x_946_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lake_download(lean_object* v_url_949_, lean_object* v_file_950_, lean_object* v_headers_951_, lean_object* v_a_952_){
_start:
{
lean_object* v___y_955_; lean_object* v_val_956_; lean_object* v___x_964_; 
lean_inc_ref(v_file_950_);
v___x_964_ = l_Lake_createParentDirs(v_file_950_);
if (lean_ptr_tag(v___x_964_) == 0)
{
lean_object* v___x_965_; 
lean_dec_ref_known(v___x_964_, 1);
v___x_965_ = l_Lake_removeFileIfExists(v_file_950_);
if (lean_ptr_tag(v___x_965_) == 0)
{
lean_object* v___y_967_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v___x_977_; lean_object* v___x_978_; uint8_t v___x_979_; 
lean_dec_ref_known(v___x_965_, 1);
v___x_972_ = ((lean_object*)(l_Lake_download___closed__5));
v___x_973_ = lean_obj_once(&l_Lake_download___closed__9, &l_Lake_download___closed__9_once, _init_l_Lake_download___closed__9);
v___x_974_ = lean_array_push(v___x_973_, v_file_950_);
v___x_975_ = lean_array_push(v___x_974_, v___x_972_);
v___x_976_ = lean_array_push(v___x_975_, v_url_949_);
v___x_977_ = lean_unsigned_to_nat(0u);
v___x_978_ = lean_array_get_size(v_headers_951_);
v___x_979_ = lean_nat_dec_lt(v___x_977_, v___x_978_);
if (v___x_979_ == 0)
{
v___y_967_ = v___x_976_;
goto v___jp_966_;
}
else
{
size_t v___x_980_; size_t v___x_981_; lean_object* v___x_982_; 
v___x_980_ = ((size_t)0ULL);
v___x_981_ = lean_usize_of_nat(v___x_978_);
v___x_982_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_download_spec__0(v_headers_951_, v___x_980_, v___x_981_, v___x_976_);
v___y_967_ = v___x_982_;
goto v___jp_966_;
}
v___jp_966_:
{
lean_object* v___x_968_; lean_object* v___x_969_; 
v___x_968_ = ((lean_object*)(l_Lake_download___closed__0));
v___x_969_ = lean_io_getenv(v___x_968_);
if (!lean_is_scalar(v___x_969_))
{
lean_object* v_val_971_; 
v_val_971_ = lean_ctor_get(v___x_969_, 0);
lean_inc(v_val_971_);
lean_dec_ref_known(v___x_969_, 1);
v___y_955_ = v___y_967_;
v_val_956_ = v_val_971_;
goto v___jp_954_;
}
else
{
lean_object* v___x_970_; 
v___x_970_ = ((lean_object*)(l_Lake_download___closed__1));
v___y_955_ = v___y_967_;
v_val_956_ = v___x_970_;
goto v___jp_954_;
}
}
}
else
{
lean_object* v_a_983_; lean_object* v___x_984_; uint8_t v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
lean_dec_ref(v_file_950_);
lean_dec_ref(v_url_949_);
v_a_983_ = lean_ctor_get(v___x_965_, 0);
lean_inc(v_a_983_);
lean_dec_ref_known(v___x_965_, 1);
v___x_984_ = lean_io_error_to_string(v_a_983_);
v___x_985_ = 3;
v___x_986_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_986_, 0, v___x_984_);
lean_ctor_set_uint8(v___x_986_, sizeof(void*)*1, v___x_985_);
v___x_987_ = lean_array_get_size(v_a_952_);
v___x_988_ = lean_array_push(v_a_952_, v___x_986_);
v___x_989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_989_, 0, v___x_987_);
lean_ctor_set(v___x_989_, 1, v___x_988_);
return v___x_989_;
}
}
else
{
lean_object* v_a_990_; lean_object* v___x_991_; uint8_t v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; 
lean_dec_ref(v_file_950_);
lean_dec_ref(v_url_949_);
v_a_990_ = lean_ctor_get(v___x_964_, 0);
lean_inc(v_a_990_);
lean_dec_ref_known(v___x_964_, 1);
v___x_991_ = lean_io_error_to_string(v_a_990_);
v___x_992_ = 3;
v___x_993_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_993_, 0, v___x_991_);
lean_ctor_set_uint8(v___x_993_, sizeof(void*)*1, v___x_992_);
v___x_994_ = lean_array_get_size(v_a_952_);
v___x_995_ = lean_array_push(v_a_952_, v___x_993_);
v___x_996_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_996_, 0, v___x_994_);
lean_ctor_set(v___x_996_, 1, v___x_995_);
return v___x_996_;
}
v___jp_954_:
{
lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; uint8_t v___x_960_; uint8_t v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; 
v___x_957_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_958_ = lean_box(0);
v___x_959_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_960_ = 1;
v___x_961_ = 0;
v___x_962_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_962_, 0, v___x_957_);
lean_ctor_set(v___x_962_, 1, v_val_956_);
lean_ctor_set(v___x_962_, 2, v___y_955_);
lean_ctor_set(v___x_962_, 3, v___x_958_);
lean_ctor_set(v___x_962_, 4, v___x_959_);
lean_ctor_set_uint8(v___x_962_, sizeof(void*)*5, v___x_960_);
lean_ctor_set_uint8(v___x_962_, sizeof(void*)*5 + 1, v___x_961_);
v___x_963_ = l_Lake_proc(v___x_962_, v___x_960_, v___x_958_, v_a_952_);
return v___x_963_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_download___boxed(lean_object* v_url_997_, lean_object* v_file_998_, lean_object* v_headers_999_, lean_object* v_a_1000_, lean_object* v_a_1001_){
_start:
{
lean_object* v_res_1002_; 
v_res_1002_ = l_Lake_download(v_url_997_, v_file_998_, v_headers_999_, v_a_1000_);
lean_dec_ref(v_headers_999_);
return v_res_1002_;
}
}
LEAN_EXPORT lean_object* l_Lake_untar(lean_object* v_file_1007_, lean_object* v_dir_1008_, uint8_t v_gzip_1009_, lean_object* v_a_1010_){
_start:
{
lean_object* v_opts_1013_; lean_object* v___y_1014_; lean_object* v___x_1032_; 
lean_inc_ref(v_dir_1008_);
v___x_1032_ = l_IO_FS_createDirAll(v_dir_1008_);
if (lean_ptr_tag(v___x_1032_) == 0)
{
lean_dec_ref_known(v___x_1032_, 1);
if (v_gzip_1009_ == 0)
{
lean_object* v___x_1033_; 
v___x_1033_ = ((lean_object*)(l_Lake_untar___closed__2));
v_opts_1013_ = v___x_1033_;
v___y_1014_ = v_a_1010_;
goto v___jp_1012_;
}
else
{
lean_object* v___x_1034_; 
v___x_1034_ = ((lean_object*)(l_Lake_untar___closed__3));
v_opts_1013_ = v___x_1034_;
v___y_1014_ = v_a_1010_;
goto v___jp_1012_;
}
}
else
{
lean_object* v_a_1035_; lean_object* v___x_1036_; uint8_t v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
lean_dec_ref(v_dir_1008_);
lean_dec_ref(v_file_1007_);
v_a_1035_ = lean_ctor_get(v___x_1032_, 0);
lean_inc(v_a_1035_);
lean_dec_ref_known(v___x_1032_, 1);
v___x_1036_ = lean_io_error_to_string(v_a_1035_);
v___x_1037_ = 3;
v___x_1038_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1038_, 0, v___x_1036_);
lean_ctor_set_uint8(v___x_1038_, sizeof(void*)*1, v___x_1037_);
v___x_1039_ = lean_array_get_size(v_a_1010_);
v___x_1040_ = lean_array_push(v_a_1010_, v___x_1038_);
v___x_1041_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1041_, 0, v___x_1039_);
lean_ctor_set(v___x_1041_, 1, v___x_1040_);
return v___x_1041_;
}
v___jp_1012_:
{
lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; uint8_t v___x_1028_; uint8_t v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v___x_1015_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_1016_ = ((lean_object*)(l_Lake_untar___closed__0));
v___x_1017_ = ((lean_object*)(l_Lake_download___closed__4));
v___x_1018_ = ((lean_object*)(l_Lake_untar___closed__1));
v___x_1019_ = lean_unsigned_to_nat(5u);
v___x_1020_ = lean_mk_empty_array_with_capacity(v___x_1019_);
lean_inc_ref(v_opts_1013_);
v___x_1021_ = lean_array_push(v___x_1020_, v_opts_1013_);
v___x_1022_ = lean_array_push(v___x_1021_, v___x_1017_);
v___x_1023_ = lean_array_push(v___x_1022_, v_file_1007_);
v___x_1024_ = lean_array_push(v___x_1023_, v___x_1018_);
v___x_1025_ = lean_array_push(v___x_1024_, v_dir_1008_);
v___x_1026_ = lean_box(0);
v___x_1027_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___x_1028_ = 1;
v___x_1029_ = 0;
v___x_1030_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1030_, 0, v___x_1015_);
lean_ctor_set(v___x_1030_, 1, v___x_1016_);
lean_ctor_set(v___x_1030_, 2, v___x_1025_);
lean_ctor_set(v___x_1030_, 3, v___x_1026_);
lean_ctor_set(v___x_1030_, 4, v___x_1027_);
lean_ctor_set_uint8(v___x_1030_, sizeof(void*)*5, v___x_1028_);
lean_ctor_set_uint8(v___x_1030_, sizeof(void*)*5 + 1, v___x_1029_);
v___x_1031_ = l_Lake_proc(v___x_1030_, v___x_1028_, v___x_1026_, v___y_1014_);
return v___x_1031_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_untar___boxed(lean_object* v_file_1042_, lean_object* v_dir_1043_, lean_object* v_gzip_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_){
_start:
{
uint8_t v_gzip_boxed_1047_; lean_object* v_res_1048_; 
v_gzip_boxed_1047_ = lean_unbox(v_gzip_1044_);
v_res_1048_ = l_Lake_untar(v_file_1042_, v_dir_1043_, v_gzip_boxed_1047_, v_a_1045_);
return v_res_1048_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(lean_object* v_as_1050_, size_t v_sz_1051_, size_t v_i_1052_, lean_object* v_b_1053_, lean_object* v___y_1054_){
_start:
{
uint8_t v___x_1056_; 
v___x_1056_ = lean_usize_dec_lt(v_i_1052_, v_sz_1051_);
if (v___x_1056_ == 0)
{
lean_object* v___x_1057_; 
v___x_1057_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1057_, 0, v_b_1053_);
lean_ctor_set(v___x_1057_, 1, v___y_1054_);
return v___x_1057_;
}
else
{
lean_object* v_a_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; size_t v___x_1062_; size_t v___x_1063_; 
v_a_1058_ = lean_array_uget_borrowed(v_as_1050_, v_i_1052_);
v___x_1059_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___closed__0));
v___x_1060_ = lean_string_append(v___x_1059_, v_a_1058_);
v___x_1061_ = lean_array_push(v_b_1053_, v___x_1060_);
v___x_1062_ = ((size_t)1ULL);
v___x_1063_ = lean_usize_add(v_i_1052_, v___x_1062_);
v_i_1052_ = v___x_1063_;
v_b_1053_ = v___x_1061_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0___boxed(lean_object* v_as_1065_, lean_object* v_sz_1066_, lean_object* v_i_1067_, lean_object* v_b_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
size_t v_sz_boxed_1071_; size_t v_i_boxed_1072_; lean_object* v_res_1073_; 
v_sz_boxed_1071_ = lean_unbox_usize(v_sz_1066_);
lean_dec(v_sz_1066_);
v_i_boxed_1072_ = lean_unbox_usize(v_i_1067_);
lean_dec(v_i_1067_);
v_res_1073_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(v_as_1065_, v_sz_boxed_1071_, v_i_boxed_1072_, v_b_1068_, v___y_1069_);
lean_dec_ref(v_as_1065_);
return v_res_1073_;
}
}
static lean_object* _init_l_Lake_tar___closed__1(void){
_start:
{
lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; 
v___x_1075_ = ((lean_object*)(l_Lake_download___closed__4));
v___x_1076_ = lean_unsigned_to_nat(5u);
v___x_1077_ = lean_mk_empty_array_with_capacity(v___x_1076_);
v___x_1078_ = lean_array_push(v___x_1077_, v___x_1075_);
return v___x_1078_;
}
}
static lean_object* _init_l_Lake_tar___closed__10(void){
_start:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1096_ = ((lean_object*)(l_Lake_tar___closed__9));
v___x_1097_ = ((lean_object*)(l_Lake_tar___closed__8));
v___x_1098_ = lean_array_push(v___x_1097_, v___x_1096_);
return v___x_1098_;
}
}
LEAN_EXPORT lean_object* l_Lake_tar(lean_object* v_dir_1099_, lean_object* v_file_1100_, uint8_t v_gzip_1101_, lean_object* v_excludePaths_1102_, lean_object* v_a_1103_){
_start:
{
lean_object* v___y_1106_; lean_object* v___y_1107_; uint8_t v___y_1108_; lean_object* v___y_1109_; lean_object* v___y_1110_; lean_object* v___y_1111_; lean_object* v___y_1112_; lean_object* v_args_1118_; lean_object* v___y_1119_; lean_object* v___x_1149_; 
lean_inc_ref(v_file_1100_);
v___x_1149_ = l_Lake_createParentDirs(v_file_1100_);
if (lean_ptr_tag(v___x_1149_) == 0)
{
lean_object* v___x_1150_; 
lean_dec_ref_known(v___x_1149_, 1);
v___x_1150_ = ((lean_object*)(l_Lake_tar___closed__8));
if (v_gzip_1101_ == 0)
{
v_args_1118_ = v___x_1150_;
v___y_1119_ = v_a_1103_;
goto v___jp_1117_;
}
else
{
lean_object* v___x_1151_; 
v___x_1151_ = lean_obj_once(&l_Lake_tar___closed__10, &l_Lake_tar___closed__10_once, _init_l_Lake_tar___closed__10);
v_args_1118_ = v___x_1151_;
v___y_1119_ = v_a_1103_;
goto v___jp_1117_;
}
}
else
{
lean_object* v_a_1152_; lean_object* v___x_1153_; uint8_t v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
lean_dec_ref(v_file_1100_);
lean_dec_ref(v_dir_1099_);
v_a_1152_ = lean_ctor_get(v___x_1149_, 0);
lean_inc(v_a_1152_);
lean_dec_ref_known(v___x_1149_, 1);
v___x_1153_ = lean_io_error_to_string(v_a_1152_);
v___x_1154_ = 3;
v___x_1155_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1155_, 0, v___x_1153_);
lean_ctor_set_uint8(v___x_1155_, sizeof(void*)*1, v___x_1154_);
v___x_1156_ = lean_array_get_size(v_a_1103_);
v___x_1157_ = lean_array_push(v_a_1103_, v___x_1155_);
v___x_1158_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1158_, 0, v___x_1156_);
lean_ctor_set(v___x_1158_, 1, v___x_1157_);
return v___x_1158_;
}
v___jp_1105_:
{
uint8_t v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; 
v___x_1113_ = 0;
lean_inc_ref(v___y_1112_);
lean_inc(v___y_1107_);
lean_inc_ref(v___y_1109_);
lean_inc_ref(v___y_1110_);
v___x_1114_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1114_, 0, v___y_1110_);
lean_ctor_set(v___x_1114_, 1, v___y_1109_);
lean_ctor_set(v___x_1114_, 2, v___y_1106_);
lean_ctor_set(v___x_1114_, 3, v___y_1107_);
lean_ctor_set(v___x_1114_, 4, v___y_1112_);
lean_ctor_set_uint8(v___x_1114_, sizeof(void*)*5, v___y_1108_);
lean_ctor_set_uint8(v___x_1114_, sizeof(void*)*5 + 1, v___x_1113_);
v___x_1115_ = lean_box(0);
v___x_1116_ = l_Lake_proc(v___x_1114_, v___y_1108_, v___x_1115_, v___y_1111_);
return v___x_1116_;
}
v___jp_1117_:
{
size_t v_sz_1120_; size_t v___x_1121_; lean_object* v___x_1122_; 
v_sz_1120_ = lean_array_size(v_excludePaths_1102_);
v___x_1121_ = ((size_t)0ULL);
lean_inc_ref(v_args_1118_);
v___x_1122_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lake_tar_spec__0(v_excludePaths_1102_, v_sz_1120_, v___x_1121_, v_args_1118_, v___y_1119_);
if (lean_ptr_tag(v___x_1122_) == 0)
{
lean_object* v_a_1123_; lean_object* v_a_1124_; lean_object* v___x_1125_; lean_object* v___x_1126_; lean_object* v___x_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; lean_object* v___x_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; uint8_t v___x_1136_; uint8_t v___x_1137_; 
v_a_1123_ = lean_ctor_get(v___x_1122_, 0);
lean_inc(v_a_1123_);
v_a_1124_ = lean_ctor_get(v___x_1122_, 1);
lean_inc(v_a_1124_);
lean_dec_ref_known(v___x_1122_, 2);
v___x_1125_ = ((lean_object*)(l_Lake_compileLeanIR___closed__0));
v___x_1126_ = ((lean_object*)(l_Lake_untar___closed__0));
v___x_1127_ = ((lean_object*)(l_Lake_untar___closed__1));
v___x_1128_ = ((lean_object*)(l_Lake_tar___closed__0));
v___x_1129_ = lean_obj_once(&l_Lake_tar___closed__1, &l_Lake_tar___closed__1_once, _init_l_Lake_tar___closed__1);
v___x_1130_ = lean_array_push(v___x_1129_, v_file_1100_);
v___x_1131_ = lean_array_push(v___x_1130_, v___x_1127_);
v___x_1132_ = lean_array_push(v___x_1131_, v_dir_1099_);
v___x_1133_ = lean_array_push(v___x_1132_, v___x_1128_);
v___x_1134_ = l_Array_append___redArg(v_a_1123_, v___x_1133_);
lean_dec_ref(v___x_1133_);
v___x_1135_ = lean_box(0);
v___x_1136_ = l_System_Platform_isOSX;
v___x_1137_ = 1;
if (v___x_1136_ == 0)
{
lean_object* v___x_1138_; 
v___x_1138_ = ((lean_object*)(l_Lake_compileO___closed__2));
v___y_1106_ = v___x_1134_;
v___y_1107_ = v___x_1135_;
v___y_1108_ = v___x_1137_;
v___y_1109_ = v___x_1126_;
v___y_1110_ = v___x_1125_;
v___y_1111_ = v_a_1124_;
v___y_1112_ = v___x_1138_;
goto v___jp_1105_;
}
else
{
lean_object* v___x_1139_; 
v___x_1139_ = ((lean_object*)(l_Lake_tar___closed__6));
v___y_1106_ = v___x_1134_;
v___y_1107_ = v___x_1135_;
v___y_1108_ = v___x_1137_;
v___y_1109_ = v___x_1126_;
v___y_1110_ = v___x_1125_;
v___y_1111_ = v_a_1124_;
v___y_1112_ = v___x_1139_;
goto v___jp_1105_;
}
}
else
{
lean_object* v_a_1140_; lean_object* v_a_1141_; lean_object* v___x_1143_; uint8_t v_isShared_1144_; uint8_t v_isSharedCheck_1148_; 
lean_dec_ref(v_file_1100_);
lean_dec_ref(v_dir_1099_);
v_a_1140_ = lean_ctor_get(v___x_1122_, 0);
v_a_1141_ = lean_ctor_get(v___x_1122_, 1);
v_isSharedCheck_1148_ = !lean_is_exclusive(v___x_1122_);
if (v_isSharedCheck_1148_ == 0)
{
v___x_1143_ = v___x_1122_;
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
else
{
lean_inc(v_a_1141_);
lean_inc(v_a_1140_);
lean_dec(v___x_1122_);
v___x_1143_ = lean_box(0);
v_isShared_1144_ = v_isSharedCheck_1148_;
goto v_resetjp_1142_;
}
v_resetjp_1142_:
{
lean_object* v___x_1146_; 
if (v_isShared_1144_ == 0)
{
v___x_1146_ = v___x_1143_;
goto v_reusejp_1145_;
}
else
{
lean_object* v_reuseFailAlloc_1147_; 
v_reuseFailAlloc_1147_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1147_, 0, v_a_1140_);
lean_ctor_set(v_reuseFailAlloc_1147_, 1, v_a_1141_);
v___x_1146_ = v_reuseFailAlloc_1147_;
goto v_reusejp_1145_;
}
v_reusejp_1145_:
{
return v___x_1146_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_tar___boxed(lean_object* v_dir_1159_, lean_object* v_file_1160_, lean_object* v_gzip_1161_, lean_object* v_excludePaths_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_){
_start:
{
uint8_t v_gzip_boxed_1165_; lean_object* v_res_1166_; 
v_gzip_boxed_1165_ = lean_unbox(v_gzip_1161_);
v_res_1166_ = l_Lake_tar(v_dir_1159_, v_file_1160_, v_gzip_boxed_1165_, v_excludePaths_1162_, v_a_1163_);
lean_dec_ref(v_excludePaths_1162_);
return v_res_1166_;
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
