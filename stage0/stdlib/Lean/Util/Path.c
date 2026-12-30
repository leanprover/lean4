// Lean compiler output
// Module: Lean.Util.Path
// Imports: public import Init.System.IO public import Init.Data.String.Compare import Init.Control.Do import Init.Data.ToString.Name import Init.Data.String.TakeDrop import Init.Data.List.Monadic import Init.Data.Option.BasicAux import Init.Data.ToString.Macro import Init.Data.String.Length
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
extern uint32_t l_System_FilePath_pathSeparator;
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* l_Lean_Name_getRoot(lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_System_FilePath_join(lean_object*, lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t lean_internal_is_stage0(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
lean_object* lean_mk_io_user_error(lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t l_instBEqOption_beq___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* l_instDecidableEqString___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_readDir___boxed(lean_object*, lean_object*);
lean_object* l_IO_FS_DirEntry_path(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_io_getenv(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_IO_Process_run(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_trimAscii(lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* lean_io_realpath(lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_length(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* l_System_FilePath_components(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_io_current_dir();
lean_object* l_System_SearchPath_parse(lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_swap(lean_object*, lean_object*);
struct lean_results_1 l_System_FilePath_walkDir(lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_IO_appDir();
lean_object* l_System_FilePath_parent(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* lean_runtime_deep_copy(lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_forEachModuleInDir___redArg___lam__3(lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__2(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_forEachModuleInDir___redArg___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_forEachModuleInDir___redArg___lam__4___closed__0 = (const lean_object*)&l_Lean_forEachModuleInDir___redArg___lam__4___closed__0_value;
static const lean_ctor_object l_Lean_forEachModuleInDir___redArg___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_forEachModuleInDir___redArg___lam__4___closed__0_value)}};
static const lean_object* l_Lean_forEachModuleInDir___redArg___lam__4___closed__1 = (const lean_object*)&l_Lean_forEachModuleInDir___redArg___lam__4___closed__1_value;
static const lean_string_object l_Lean_forEachModuleInDir___redArg___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_forEachModuleInDir___redArg___lam__4___closed__2 = (const lean_object*)&l_Lean_forEachModuleInDir___redArg___lam__4___closed__2_value;
static lean_once_cell_t l_Lean_forEachModuleInDir___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_forEachModuleInDir___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_realPathNormalized(lean_object*);
LEAN_EXPORT lean_object* l_Lean_realPathNormalized___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_Path_0__Lean_modToFilePath_go_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Util.Path"};
static const lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__0 = (const lean_object*)&l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__0_value;
static const lean_string_object l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 48, .m_capacity = 48, .m_length = 47, .m_data = "_private.Lean.Util.Path.0.Lean.modToFilePath.go"};
static const lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__1 = (const lean_object*)&l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__1_value;
static const lean_string_object l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "ill-formed import"};
static const lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__2 = (const lean_object*)&l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_modToFilePath(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_modToFilePath___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_findM_x3f___at___00Lean_SearchPath_findRootWithExt_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_findM_x3f___at___00Lean_SearchPath_findRootWithExt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findRootWithExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SearchPath_findRootWithExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findWithExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SearchPath_findWithExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findModuleWithExt(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SearchPath_findModuleWithExt___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_SearchPath_findAllWithExt_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_SearchPath_findAllWithExt_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SearchPath_findAllWithExt_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SearchPath_findAllWithExt_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findAllWithExt(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_SearchPath_findAllWithExt___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_2007882598____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_2007882598____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_searchPathRef;
static const lean_string_object l_Lean_getBuildDir___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_getBuildDir___closed__0 = (const lean_object*)&l_Lean_getBuildDir___closed__0_value;
static const lean_string_object l_Lean_getBuildDir___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_getBuildDir___closed__1 = (const lean_object*)&l_Lean_getBuildDir___closed__1_value;
static const lean_string_object l_Lean_getBuildDir___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_getBuildDir___closed__2 = (const lean_object*)&l_Lean_getBuildDir___closed__2_value;
static lean_once_cell_t l_Lean_getBuildDir___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_getBuildDir___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_getBuildDir();
LEAN_EXPORT lean_object* l_Lean_getBuildDir___boxed(lean_object*);
static const lean_string_object l_Lean_getLibDir___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lib"};
static const lean_object* l_Lean_getLibDir___closed__0 = (const lean_object*)&l_Lean_getLibDir___closed__0_value;
static lean_once_cell_t l_Lean_getLibDir___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lean_getLibDir___closed__1;
static const lean_string_object l_Lean_getLibDir___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ".."};
static const lean_object* l_Lean_getLibDir___closed__2 = (const lean_object*)&l_Lean_getLibDir___closed__2_value;
static const lean_string_object l_Lean_getLibDir___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "stage1"};
static const lean_object* l_Lean_getLibDir___closed__3 = (const lean_object*)&l_Lean_getLibDir___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getLibDir(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getLibDir___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinSearchPath(lean_object*);
LEAN_EXPORT lean_object* l_Lean_getBuiltinSearchPath___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_addSearchPathFromEnv___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "LEAN_PATH"};
static const lean_object* l_Lean_addSearchPathFromEnv___closed__0 = (const lean_object*)&l_Lean_addSearchPathFromEnv___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addSearchPathFromEnv(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addSearchPathFromEnv___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_initSearchPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_initSearchPath___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_init_search_path();
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_initSearchPathInternal___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Util_Path_0__Lean_initFn___closed__0_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Util_Path_0__Lean_initFn___closed__0_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Util_Path_0__Lean_initFn___closed__0_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_oleanRootCacheRef;
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_findOLean_spec__1(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_findOLean_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_findOLean_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lean_findOLean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "olean"};
static const lean_object* l_Lean_findOLean___closed__0 = (const lean_object*)&l_Lean_findOLean___closed__0_value;
static const lean_string_object l_Lean_findOLean___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "unknown module prefix '"};
static const lean_object* l_Lean_findOLean___closed__1 = (const lean_object*)&l_Lean_findOLean___closed__1_value;
static const lean_string_object l_Lean_findOLean___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "'\n\nNo directory '"};
static const lean_object* l_Lean_findOLean___closed__2 = (const lean_object*)&l_Lean_findOLean___closed__2_value;
static const lean_string_object l_Lean_findOLean___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "' or file '"};
static const lean_object* l_Lean_findOLean___closed__3 = (const lean_object*)&l_Lean_findOLean___closed__3_value;
static const lean_string_object l_Lean_findOLean___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = ".olean' in the search path entries:\n"};
static const lean_object* l_Lean_findOLean___closed__4 = (const lean_object*)&l_Lean_findOLean___closed__4_value;
static const lean_string_object l_Lean_findOLean___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l_Lean_findOLean___closed__5 = (const lean_object*)&l_Lean_findOLean___closed__5_value;
LEAN_EXPORT struct lean_results_1 l_Lean_findOLean(lean_object*);
LEAN_EXPORT lean_object* l_Lean_findOLean___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_findLean___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = ".lean' in the search path entries:\n"};
static const lean_object* l_Lean_findLean___closed__0 = (const lean_object*)&l_Lean_findLean___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_findLean(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_findLean___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_getSrcSearchPath___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "LEAN_SRC_PATH"};
static const lean_object* l_Lean_getSrcSearchPath___closed__0 = (const lean_object*)&l_Lean_getSrcSearchPath___closed__0_value;
static const lean_string_object l_Lean_getSrcSearchPath___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "src"};
static const lean_object* l_Lean_getSrcSearchPath___closed__1 = (const lean_object*)&l_Lean_getSrcSearchPath___closed__1_value;
static const lean_string_object l_Lean_getSrcSearchPath___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lake"};
static const lean_object* l_Lean_getSrcSearchPath___closed__2 = (const lean_object*)&l_Lean_getSrcSearchPath___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_getSrcSearchPath();
LEAN_EXPORT lean_object* l_Lean_getSrcSearchPath___boxed(lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_moduleNameOfFileName_spec__0(lean_object*, lean_object*);
static const lean_string_object l_Lean_moduleNameOfFileName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "input file '"};
static const lean_object* l_Lean_moduleNameOfFileName___closed__0 = (const lean_object*)&l_Lean_moduleNameOfFileName___closed__0_value;
static const lean_string_object l_Lean_moduleNameOfFileName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "' must be contained in root directory ("};
static const lean_object* l_Lean_moduleNameOfFileName___closed__1 = (const lean_object*)&l_Lean_moduleNameOfFileName___closed__1_value;
static const lean_string_object l_Lean_moduleNameOfFileName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_Lean_moduleNameOfFileName___closed__2 = (const lean_object*)&l_Lean_moduleNameOfFileName___closed__2_value;
static lean_once_cell_t l_Lean_moduleNameOfFileName___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_moduleNameOfFileName___closed__3;
static lean_once_cell_t l_Lean_moduleNameOfFileName___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_moduleNameOfFileName___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_moduleNameOfFileName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_moduleNameOfFileName___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_searchModuleNameOfFileName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_searchModuleNameOfFileName___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_findSysroot___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "LEAN_SYSROOT"};
static const lean_object* l_Lean_findSysroot___closed__0 = (const lean_object*)&l_Lean_findSysroot___closed__0_value;
static const lean_ctor_object l_Lean_findSysroot___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lean_findSysroot___closed__1 = (const lean_object*)&l_Lean_findSysroot___closed__1_value;
static const lean_string_object l_Lean_findSysroot___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "--print-prefix"};
static const lean_object* l_Lean_findSysroot___closed__2 = (const lean_object*)&l_Lean_findSysroot___closed__2_value;
static const lean_array_object l_Lean_findSysroot___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_Lean_findSysroot___closed__2_value)}};
static const lean_object* l_Lean_findSysroot___closed__3 = (const lean_object*)&l_Lean_findSysroot___closed__3_value;
static const lean_array_object l_Lean_findSysroot___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_findSysroot___closed__4 = (const lean_object*)&l_Lean_findSysroot___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_findSysroot(lean_object*);
LEAN_EXPORT lean_object* l_Lean_findSysroot___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__0(lean_object* v_toPure_1_, lean_object* v_____s_2_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_box(0);
v___x_4_ = lean_apply_2(v_toPure_1_, lean_box(0), v___x_3_);
return v___x_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__1(lean_object* v___x_5_, lean_object* v_toPure_6_, lean_object* v_r_7_){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_8_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_8_, 0, v___x_5_);
v___x_9_ = lean_apply_2(v_toPure_6_, lean_box(0), v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_forEachModuleInDir___redArg___lam__3(lean_object* v___x_10_){
_start:
{
uint8_t v___x_12_; uint8_t v_tag_13_; lean_object* v___x_14_; 
v___x_12_ = l_System_FilePath_isDir(v___x_10_);
v_tag_13_ = 0;
v___x_14_ = lean_box(v___x_12_);
struct lean_results_1 _res = {v___x_14_, v_tag_13_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__3___boxed(lean_object* v___x_15_, lean_object* v___y_16_){
_start:
{
lean_object* v_res_17_; 
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___redArg___lam__3(v___x_15_);
v_res_17_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_17_, 0, _res.v0);
}
lean_dec_ref(v___x_15_);
return v_res_17_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__2(lean_object* v___x_18_, lean_object* v_f_19_, lean_object* v_x_20_){
_start:
{
lean_object* v___x_21_; lean_object* v___x_22_; 
v___x_21_ = l_Lean_Name_append(v___x_18_, v_x_20_);
v___x_22_ = lean_apply_1(v_f_19_, v___x_21_);
return v___x_22_;
}
}
static lean_object* _init_l_Lean_forEachModuleInDir___redArg___closed__0(void){
_start:
{
lean_object* v___x_27_; lean_object* v___f_28_; 
v___x_27_ = lean_alloc_closure((void*)(l_instDecidableEqString___boxed), 2, 0);
v___f_28_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_28_, 0, v___x_27_);
return v___f_28_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__6(lean_object* v_toPure_29_, lean_object* v___f_30_, lean_object* v_f_31_, lean_object* v_toBind_32_, lean_object* v_inst_33_, lean_object* v_inst_34_, lean_object* v___f_35_, lean_object* v_____do__lift_36_){
_start:
{
lean_object* v___x_37_; lean_object* v___f_38_; lean_object* v___f_39_; size_t v_sz_40_; size_t v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_37_ = lean_box(0);
lean_inc(v_toPure_29_);
v___f_38_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__1), 3, 2);
lean_closure_set(v___f_38_, 0, v___x_37_);
lean_closure_set(v___f_38_, 1, v_toPure_29_);
lean_inc_ref(v_inst_33_);
lean_inc_ref(v___f_38_);
lean_inc(v_toBind_32_);
v___f_39_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__5), 12, 9);
lean_closure_set(v___f_39_, 0, v___f_30_);
lean_closure_set(v___f_39_, 1, v___x_37_);
lean_closure_set(v___f_39_, 2, v_toPure_29_);
lean_closure_set(v___f_39_, 3, v_f_31_);
lean_closure_set(v___f_39_, 4, v_toBind_32_);
lean_closure_set(v___f_39_, 5, v___f_38_);
lean_closure_set(v___f_39_, 6, v_inst_33_);
lean_closure_set(v___f_39_, 7, v_inst_34_);
lean_closure_set(v___f_39_, 8, v___f_38_);
v_sz_40_ = lean_array_size(v_____do__lift_36_);
v___x_41_ = ((size_t)0ULL);
v___x_42_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop(lean_box(0), lean_box(0), lean_box(0), v_inst_33_, v_____do__lift_36_, v___f_39_, v_sz_40_, v___x_41_, v___x_37_);
v___x_43_ = lean_apply_4(v_toBind_32_, lean_box(0), lean_box(0), v___x_42_, v___f_35_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg(lean_object* v_inst_44_, lean_object* v_inst_45_, lean_object* v_dir_46_, lean_object* v_f_47_){
_start:
{
lean_object* v_toApplicative_48_; lean_object* v_toBind_49_; lean_object* v_toPure_50_; lean_object* v___f_51_; lean_object* v___x_52_; lean_object* v___x_53_; lean_object* v___f_54_; lean_object* v___f_55_; lean_object* v___x_56_; 
v_toApplicative_48_ = lean_ctor_get(v_inst_44_, 0);
v_toBind_49_ = lean_ctor_get(v_inst_44_, 1);
lean_inc_n(v_toBind_49_, 2);
v_toPure_50_ = lean_ctor_get(v_toApplicative_48_, 1);
lean_inc_n(v_toPure_50_, 2);
v___f_51_ = lean_obj_once(&l_Lean_forEachModuleInDir___redArg___closed__0, &l_Lean_forEachModuleInDir___redArg___closed__0_once, _init_l_Lean_forEachModuleInDir___redArg___closed__0);
v___x_52_ = lean_alloc_closure((void*)(l_System_FilePath_readDir___boxed), 2, 1);
lean_closure_set(v___x_52_, 0, v_dir_46_);
lean_inc(v_inst_45_);
v___x_53_ = lean_apply_2(v_inst_45_, lean_box(0), v___x_52_);
v___f_54_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__0), 2, 1);
lean_closure_set(v___f_54_, 0, v_toPure_50_);
v___f_55_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__6), 8, 7);
lean_closure_set(v___f_55_, 0, v_toPure_50_);
lean_closure_set(v___f_55_, 1, v___f_51_);
lean_closure_set(v___f_55_, 2, v_f_47_);
lean_closure_set(v___f_55_, 3, v_toBind_49_);
lean_closure_set(v___f_55_, 4, v_inst_44_);
lean_closure_set(v___f_55_, 5, v_inst_45_);
lean_closure_set(v___f_55_, 6, v___f_54_);
v___x_56_ = lean_apply_4(v_toBind_49_, lean_box(0), lean_box(0), v___x_53_, v___f_55_);
return v___x_56_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__4(lean_object* v___x_57_, lean_object* v___f_58_, lean_object* v___x_59_, lean_object* v_toPure_60_, lean_object* v_a_61_, lean_object* v_f_62_, lean_object* v_toBind_63_, lean_object* v___f_64_, lean_object* v_inst_65_, lean_object* v_inst_66_, lean_object* v___f_67_, uint8_t v_____do__lift_68_){
_start:
{
if (v_____do__lift_68_ == 0)
{
lean_object* v___x_69_; lean_object* v___x_70_; uint8_t v___x_71_; 
lean_dec(v___f_67_);
lean_dec(v_inst_66_);
lean_dec_ref(v_inst_65_);
v___x_69_ = l_System_FilePath_extension(v___x_57_);
v___x_70_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__1));
v___x_71_ = l_instBEqOption_beq___redArg(v___f_58_, v___x_69_, v___x_70_);
if (v___x_71_ == 0)
{
lean_object* v___x_72_; lean_object* v___x_73_; 
lean_dec(v___f_64_);
lean_dec(v_toBind_63_);
lean_dec(v_f_62_);
lean_dec_ref(v_a_61_);
v___x_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_59_);
v___x_73_ = lean_apply_2(v_toPure_60_, lean_box(0), v___x_72_);
return v___x_73_;
}
else
{
lean_object* v_fileName_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; 
lean_dec(v_toPure_60_);
v_fileName_74_ = lean_ctor_get(v_a_61_, 1);
lean_inc_ref(v_fileName_74_);
lean_dec_ref(v_a_61_);
v___x_75_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__2));
v___x_76_ = l_System_FilePath_withExtension(v_fileName_74_, v___x_75_);
v___x_77_ = lean_box(0);
v___x_78_ = l_Lean_Name_str___override(v___x_77_, v___x_76_);
v___x_79_ = lean_apply_1(v_f_62_, v___x_78_);
v___x_80_ = lean_apply_4(v_toBind_63_, lean_box(0), lean_box(0), v___x_79_, v___f_64_);
return v___x_80_;
}
}
else
{
lean_object* v_fileName_81_; lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___f_84_; lean_object* v___x_85_; lean_object* v___x_86_; 
lean_dec(v___f_64_);
lean_dec(v_toPure_60_);
lean_dec_ref(v___f_58_);
v_fileName_81_ = lean_ctor_get(v_a_61_, 1);
lean_inc_ref(v_fileName_81_);
lean_dec_ref(v_a_61_);
v___x_82_ = lean_box(0);
v___x_83_ = l_Lean_Name_str___override(v___x_82_, v_fileName_81_);
v___f_84_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__2), 3, 2);
lean_closure_set(v___f_84_, 0, v___x_83_);
lean_closure_set(v___f_84_, 1, v_f_62_);
v___x_85_ = l_Lean_forEachModuleInDir___redArg(v_inst_65_, v_inst_66_, v___x_57_, v___f_84_);
v___x_86_ = lean_apply_4(v_toBind_63_, lean_box(0), lean_box(0), v___x_85_, v___f_67_);
return v___x_86_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__4___boxed(lean_object* v___x_87_, lean_object* v___f_88_, lean_object* v___x_89_, lean_object* v_toPure_90_, lean_object* v_a_91_, lean_object* v_f_92_, lean_object* v_toBind_93_, lean_object* v___f_94_, lean_object* v_inst_95_, lean_object* v_inst_96_, lean_object* v___f_97_, lean_object* v_____do__lift_98_){
_start:
{
uint8_t v_____do__lift_394__boxed_99_; lean_object* v_res_100_; 
v_____do__lift_394__boxed_99_ = lean_unbox(v_____do__lift_98_);
v_res_100_ = l_Lean_forEachModuleInDir___redArg___lam__4(v___x_87_, v___f_88_, v___x_89_, v_toPure_90_, v_a_91_, v_f_92_, v_toBind_93_, v___f_94_, v_inst_95_, v_inst_96_, v___f_97_, v_____do__lift_394__boxed_99_);
return v_res_100_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___redArg___lam__5(lean_object* v___f_101_, lean_object* v___x_102_, lean_object* v_toPure_103_, lean_object* v_f_104_, lean_object* v_toBind_105_, lean_object* v___f_106_, lean_object* v_inst_107_, lean_object* v_inst_108_, lean_object* v___f_109_, lean_object* v_a_110_, lean_object* v_x_111_, lean_object* v___y_112_){
_start:
{
lean_object* v___x_113_; lean_object* v___f_114_; lean_object* v___f_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
lean_inc_ref(v_a_110_);
v___x_113_ = l_IO_FS_DirEntry_path(v_a_110_);
lean_inc_ref(v___x_113_);
v___f_114_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__3___boxed), 2, 1);
lean_closure_set(v___f_114_, 0, v___x_113_);
lean_inc(v_inst_108_);
lean_inc(v_toBind_105_);
v___f_115_ = lean_alloc_closure((void*)(l_Lean_forEachModuleInDir___redArg___lam__4___boxed), 12, 11);
lean_closure_set(v___f_115_, 0, v___x_113_);
lean_closure_set(v___f_115_, 1, v___f_101_);
lean_closure_set(v___f_115_, 2, v___x_102_);
lean_closure_set(v___f_115_, 3, v_toPure_103_);
lean_closure_set(v___f_115_, 4, v_a_110_);
lean_closure_set(v___f_115_, 5, v_f_104_);
lean_closure_set(v___f_115_, 6, v_toBind_105_);
lean_closure_set(v___f_115_, 7, v___f_106_);
lean_closure_set(v___f_115_, 8, v_inst_107_);
lean_closure_set(v___f_115_, 9, v_inst_108_);
lean_closure_set(v___f_115_, 10, v___f_109_);
v___x_116_ = lean_apply_2(v_inst_108_, lean_box(0), v___f_114_);
v___x_117_ = lean_apply_4(v_toBind_105_, lean_box(0), lean_box(0), v___x_116_, v___f_115_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir(lean_object* v_m_118_, lean_object* v_inst_119_, lean_object* v_inst_120_, lean_object* v_dir_121_, lean_object* v_f_122_){
_start:
{
lean_object* v___x_123_; 
v___x_123_ = l_Lean_forEachModuleInDir___redArg(v_inst_119_, v_inst_120_, v_dir_121_, v_f_122_);
return v___x_123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_realPathNormalized(lean_object* v_p_124_){
_start:
{
lean_object* v___x_126_; 
v___x_126_ = lean_io_realpath(v_p_124_);
if (lean_ptr_tag(v___x_126_) == 0)
{
lean_object* v_a_127_; lean_object* v___x_128_; uint8_t v_tag_129_; 
v_a_127_ = lean_ctor_get(v___x_126_, 0);
lean_inc(v_a_127_);
lean_dec_ref_known(v___x_126_, 1);
v___x_128_ = l_System_FilePath_normalize(v_a_127_);
v_tag_129_ = 0;
struct lean_results_1 _res = {v___x_128_, v_tag_129_};
return _res;
}
else
{
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_126_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_126_);
lean_dec_ref(v___x_126_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_realPathNormalized___boxed(lean_object* v_p_130_, lean_object* v_a_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l_Lean_realPathNormalized(v_p_130_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
return v_res_132_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Util_Path_0__Lean_modToFilePath_go_spec__0(lean_object* v_msg_133_){
_start:
{
lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_134_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__2));
v___x_135_ = lean_panic_fn_borrowed(v___x_134_, v_msg_133_);
return v___x_135_;
}
}
static lean_object* _init_l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__3(void){
_start:
{
lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; 
v___x_139_ = ((lean_object*)(l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__2));
v___x_140_ = lean_unsigned_to_nat(20u);
v___x_141_ = lean_unsigned_to_nat(52u);
v___x_142_ = ((lean_object*)(l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__1));
v___x_143_ = ((lean_object*)(l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__0));
v___x_144_ = l_mkPanicMessageWithDecl(v___x_143_, v___x_142_, v___x_141_, v___x_140_, v___x_139_);
return v___x_144_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go(lean_object* v_base_145_, lean_object* v_a_146_){
_start:
{
switch(lean_obj_tag(v_a_146_))
{
case 0:
{
lean_inc_ref(v_base_145_);
return v_base_145_;
}
case 1:
{
lean_object* v_pre_147_; lean_object* v_str_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v_pre_147_ = lean_ctor_get(v_a_146_, 0);
lean_inc(v_pre_147_);
v_str_148_ = lean_ctor_get(v_a_146_, 1);
lean_inc_ref(v_str_148_);
lean_dec_ref_known(v_a_146_, 2);
v___x_149_ = l___private_Lean_Util_Path_0__Lean_modToFilePath_go(v_base_145_, v_pre_147_);
v___x_150_ = l_System_FilePath_join(v___x_149_, v_str_148_);
return v___x_150_;
}
case 2:
{
lean_object* v___x_151_; lean_object* v___x_152_; 
lean_dec_ref_known(v_a_146_, 2);
v___x_151_ = lean_obj_once(&l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__3, &l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__3_once, _init_l___private_Lean_Util_Path_0__Lean_modToFilePath_go___closed__3);
v___x_152_ = l_panic___at___00__private_Lean_Util_Path_0__Lean_modToFilePath_go_spec__0(v___x_151_);
return v___x_152_;
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_modToFilePath_go___boxed(lean_object* v_base_153_, lean_object* v_a_154_){
_start:
{
lean_object* v_res_155_; 
v_res_155_ = l___private_Lean_Util_Path_0__Lean_modToFilePath_go(v_base_153_, v_a_154_);
lean_dec_ref(v_base_153_);
return v_res_155_;
}
}
LEAN_EXPORT lean_object* l_Lean_modToFilePath(lean_object* v_base_156_, lean_object* v_mod_157_, lean_object* v_ext_158_){
_start:
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = l___private_Lean_Util_Path_0__Lean_modToFilePath_go(v_base_156_, v_mod_157_);
v___x_160_ = l_System_FilePath_addExtension(v___x_159_, v_ext_158_);
return v___x_160_;
}
}
LEAN_EXPORT lean_object* l_Lean_modToFilePath___boxed(lean_object* v_base_161_, lean_object* v_mod_162_, lean_object* v_ext_163_){
_start:
{
lean_object* v_res_164_; 
v_res_164_ = l_Lean_modToFilePath(v_base_161_, v_mod_162_, v_ext_163_);
lean_dec_ref(v_ext_163_);
lean_dec_ref(v_base_161_);
return v_res_164_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_findM_x3f___at___00Lean_SearchPath_findRootWithExt_spec__0(lean_object* v_pkg_165_, lean_object* v_ext_166_, lean_object* v_x_167_){
_start:
{
if (!lean_is_scalar(v_x_167_))
{
lean_object* v_head_171_; lean_object* v_tail_172_; lean_object* v___x_176_; uint8_t v___x_177_; 
v_head_171_ = lean_ctor_get(v_x_167_, 0);
lean_inc_n(v_head_171_, 2);
v_tail_172_ = lean_ctor_get(v_x_167_, 1);
lean_inc(v_tail_172_);
lean_dec_ref_known(v_x_167_, 2);
lean_inc_ref(v_pkg_165_);
v___x_176_ = l_System_FilePath_join(v_head_171_, v_pkg_165_);
v___x_177_ = l_System_FilePath_isDir(v___x_176_);
if (v___x_177_ == 0)
{
lean_object* v___x_178_; uint8_t v___x_179_; 
v___x_178_ = l_System_FilePath_addExtension(v___x_176_, v_ext_166_);
v___x_179_ = l_System_FilePath_pathExists(v___x_178_);
lean_dec_ref(v___x_178_);
if (v___x_179_ == 0)
{
lean_dec(v_head_171_);
v_x_167_ = v_tail_172_;
goto _start;
}
else
{
lean_dec(v_tail_172_);
lean_dec_ref(v_pkg_165_);
goto v___jp_173_;
}
}
else
{
lean_dec_ref(v___x_176_);
lean_dec(v_tail_172_);
lean_dec_ref(v_pkg_165_);
goto v___jp_173_;
}
v___jp_173_:
{
lean_object* v___x_174_; uint8_t v_tag_175_; 
v___x_174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_174_, 0, v_head_171_);
v_tag_175_ = 0;
struct lean_results_1 _res = {v___x_174_, v_tag_175_};
return _res;
}
}
else
{
lean_object* v___x_169_; uint8_t v_tag_170_; 
lean_dec_ref(v_pkg_165_);
v___x_169_ = lean_box(0);
v_tag_170_ = 0;
struct lean_results_1 _res = {v___x_169_, v_tag_170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_findM_x3f___at___00Lean_SearchPath_findRootWithExt_spec__0___boxed(lean_object* v_pkg_182_, lean_object* v_ext_183_, lean_object* v_x_184_, lean_object* v___y_185_){
_start:
{
lean_object* v_res_186_; 
{
struct lean_results_1 _res = l_List_findM_x3f___at___00Lean_SearchPath_findRootWithExt_spec__0(v_pkg_182_, v_ext_183_, v_x_184_);
v_res_186_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_186_, 0, _res.v0);
}
lean_dec_ref(v_ext_183_);
return v_res_186_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findRootWithExt(lean_object* v_sp_187_, lean_object* v_ext_188_, lean_object* v_mod_189_){
_start:
{
lean_object* v___x_191_; uint8_t v___x_192_; lean_object* v_pkg_193_; 
v___x_191_ = l_Lean_Name_getRoot(v_mod_189_);
v___x_192_ = 0;
v_pkg_193_ = l_Lean_Name_toString(v___x_191_, v___x_192_);
return l_List_findM_x3f___at___00Lean_SearchPath_findRootWithExt_spec__0(v_pkg_193_, v_ext_188_, v_sp_187_);
}
}
LEAN_EXPORT lean_object* l_Lean_SearchPath_findRootWithExt___boxed(lean_object* v_sp_196_, lean_object* v_ext_197_, lean_object* v_mod_198_, lean_object* v_a_199_){
_start:
{
lean_object* v_res_200_; 
{
struct lean_results_1 _res = l_Lean_SearchPath_findRootWithExt(v_sp_196_, v_ext_197_, v_mod_198_);
v_res_200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_200_, 0, _res.v0);
}
lean_dec(v_mod_198_);
lean_dec_ref(v_ext_197_);
return v_res_200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findWithExt(lean_object* v_sp_201_, lean_object* v_ext_202_, lean_object* v_mod_203_){
_start:
{
lean_object* v___y_205_; uint8_t v___y_206_; 
{
struct lean_results_1 _res = l_Lean_SearchPath_findRootWithExt(v_sp_201_, v_ext_202_, v_mod_203_);
v___y_205_ = _res.v0;
v___y_206_ = _res.v1;
}
if (!lean_is_scalar(v___y_205_))
{
lean_object* v_val_207_; lean_object* v___x_209_; uint8_t v_isShared_210_; uint8_t v_isSharedCheck_216_; 
v_val_207_ = lean_ctor_get(v___y_205_, 0);
v_isSharedCheck_216_ = !lean_is_exclusive(v___y_205_);
if (v_isSharedCheck_216_ == 0)
{
v___x_209_ = v___y_205_;
v_isShared_210_ = v_isSharedCheck_216_;
goto v_resetjp_208_;
}
else
{
lean_inc(v_val_207_);
lean_dec(v___y_205_);
v___x_209_ = lean_box(0);
v_isShared_210_ = v_isSharedCheck_216_;
goto v_resetjp_208_;
}
v_resetjp_208_:
{
lean_object* v___x_211_; lean_object* v___x_213_; 
v___x_211_ = l_Lean_modToFilePath(v_val_207_, v_mod_203_, v_ext_202_);
lean_dec(v_val_207_);
if (v_isShared_210_ == 0)
{
lean_ctor_set(v___x_209_, 0, v___x_211_);
v___x_213_ = v___x_209_;
goto v_reusejp_212_;
}
else
{
lean_object* v_reuseFailAlloc_215_; 
v_reuseFailAlloc_215_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_215_, 0, v___x_211_);
v___x_213_ = v_reuseFailAlloc_215_;
goto v_reusejp_212_;
}
v_reusejp_212_:
{
uint8_t v_tag_214_; 
v_tag_214_ = 0;
struct lean_results_1 _res = {v___x_213_, v_tag_214_};
return _res;
}
}
}
else
{
lean_dec(v_mod_203_);
struct lean_results_1 _res = {v___y_205_, v___y_206_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SearchPath_findWithExt___boxed(lean_object* v_sp_217_, lean_object* v_ext_218_, lean_object* v_mod_219_, lean_object* v_a_220_){
_start:
{
lean_object* v_res_221_; 
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_217_, v_ext_218_, v_mod_219_);
v_res_221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_221_, 0, _res.v0);
}
lean_dec_ref(v_ext_218_);
return v_res_221_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findModuleWithExt(lean_object* v_sp_222_, lean_object* v_ext_223_, lean_object* v_mod_224_){
_start:
{
lean_object* v___y_229_; uint8_t v___y_230_; 
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_222_, v_ext_223_, v_mod_224_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
if (!lean_is_scalar(v___y_229_))
{
lean_object* v_val_231_; uint8_t v___x_232_; 
v_val_231_ = lean_ctor_get(v___y_229_, 0);
v___x_232_ = l_System_FilePath_pathExists(v_val_231_);
if (v___x_232_ == 0)
{
lean_dec_ref_known(v___y_229_, 1);
goto v___jp_226_;
}
else
{
uint8_t v_tag_233_; 
v_tag_233_ = 0;
struct lean_results_1 _res = {v___y_229_, v_tag_233_};
return _res;
}
}
else
{
goto v___jp_226_;
}
v___jp_226_:
{
lean_object* v___x_227_; uint8_t v_tag_228_; 
v___x_227_ = lean_box(0);
v_tag_228_ = 0;
struct lean_results_1 _res = {v___x_227_, v_tag_228_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_SearchPath_findModuleWithExt___boxed(lean_object* v_sp_234_, lean_object* v_ext_235_, lean_object* v_mod_236_, lean_object* v_a_237_){
_start:
{
lean_object* v_res_238_; 
{
struct lean_results_1 _res = l_Lean_SearchPath_findModuleWithExt(v_sp_234_, v_ext_235_, v_mod_236_);
v_res_238_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_238_, 0, _res.v0);
}
lean_dec_ref(v_ext_235_);
return v_res_238_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_SearchPath_findAllWithExt_spec__0(lean_object* v_x_239_, lean_object* v_x_240_){
_start:
{
if (!lean_is_scalar(v_x_239_))
{
if (!lean_is_scalar(v_x_240_))
{
lean_object* v_val_244_; lean_object* v_val_245_; uint8_t v___x_246_; 
v_val_244_ = lean_ctor_get(v_x_239_, 0);
v_val_245_ = lean_ctor_get(v_x_240_, 0);
v___x_246_ = lean_string_dec_eq(v_val_244_, v_val_245_);
return v___x_246_;
}
else
{
uint8_t v___x_243_; 
v___x_243_ = 0;
return v___x_243_;
}
}
else
{
if (!lean_is_scalar(v_x_240_))
{
uint8_t v___x_242_; 
v___x_242_ = 0;
return v___x_242_;
}
else
{
uint8_t v___x_241_; 
v___x_241_ = 1;
return v___x_241_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_SearchPath_findAllWithExt_spec__0___boxed(lean_object* v_x_247_, lean_object* v_x_248_){
_start:
{
uint8_t v_res_249_; lean_object* v_r_250_; 
v_res_249_ = l_instBEqOption_beq___at___00Lean_SearchPath_findAllWithExt_spec__0(v_x_247_, v_x_248_);
lean_dec(v_x_248_);
lean_dec(v_x_247_);
v_r_250_ = lean_box(v_res_249_);
return v_r_250_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SearchPath_findAllWithExt_spec__1(lean_object* v_ext_251_, lean_object* v_as_252_, size_t v_i_253_, size_t v_stop_254_, lean_object* v_b_255_){
_start:
{
lean_object* v___y_257_; uint8_t v___x_261_; 
v___x_261_ = lean_usize_dec_eq(v_i_253_, v_stop_254_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; uint8_t v___x_265_; 
v___x_262_ = lean_array_uget_borrowed(v_as_252_, v_i_253_);
lean_inc(v___x_262_);
v___x_263_ = l_System_FilePath_extension(v___x_262_);
lean_inc_ref(v_ext_251_);
v___x_264_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_264_, 0, v_ext_251_);
v___x_265_ = l_instBEqOption_beq___at___00Lean_SearchPath_findAllWithExt_spec__0(v___x_263_, v___x_264_);
lean_dec_ref_known(v___x_264_, 1);
lean_dec(v___x_263_);
if (v___x_265_ == 0)
{
v___y_257_ = v_b_255_;
goto v___jp_256_;
}
else
{
lean_object* v___x_266_; 
lean_inc(v___x_262_);
v___x_266_ = lean_array_push(v_b_255_, v___x_262_);
v___y_257_ = v___x_266_;
goto v___jp_256_;
}
}
else
{
lean_dec_ref(v_ext_251_);
return v_b_255_;
}
v___jp_256_:
{
size_t v___x_258_; size_t v___x_259_; 
v___x_258_ = ((size_t)1ULL);
v___x_259_ = lean_usize_add(v_i_253_, v___x_258_);
v_i_253_ = v___x_259_;
v_b_255_ = v___y_257_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SearchPath_findAllWithExt_spec__1___boxed(lean_object* v_ext_267_, lean_object* v_as_268_, lean_object* v_i_269_, lean_object* v_stop_270_, lean_object* v_b_271_){
_start:
{
size_t v_i_boxed_272_; size_t v_stop_boxed_273_; lean_object* v_res_274_; 
v_i_boxed_272_ = lean_unbox_usize(v_i_269_);
lean_dec(v_i_269_);
v_stop_boxed_273_ = lean_unbox_usize(v_stop_270_);
lean_dec(v_stop_270_);
v_res_274_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SearchPath_findAllWithExt_spec__1(v_ext_267_, v_as_268_, v_i_boxed_272_, v_stop_boxed_273_, v_b_271_);
lean_dec_ref(v_as_268_);
return v_res_274_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___lam__0(uint8_t v_val_275_, lean_object* v_x_276_){
_start:
{
uint8_t v_tag_278_; lean_object* v___x_279_; 
v_tag_278_ = 0;
v___x_279_ = lean_box(v_val_275_);
struct lean_results_1 _res = {v___x_279_, v_tag_278_};
return _res;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___lam__0___boxed(lean_object* v_val_280_, lean_object* v_x_281_, lean_object* v___y_282_){
_start:
{
uint8_t v_val_745__boxed_283_; lean_object* v_res_284_; 
v_val_745__boxed_283_ = lean_unbox(v_val_280_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___lam__0(v_val_745__boxed_283_, v_x_281_);
v_res_284_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_284_, 0, _res.v0);
}
lean_dec_ref(v_x_281_);
return v_res_284_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg(lean_object* v_ext_287_, lean_object* v_as_x27_288_, lean_object* v_b_289_){
_start:
{
if (!lean_is_scalar(v_as_x27_288_))
{
lean_object* v_head_292_; lean_object* v_tail_293_; uint8_t v___x_294_; 
v_head_292_ = lean_ctor_get(v_as_x27_288_, 0);
v_tail_293_ = lean_ctor_get(v_as_x27_288_, 1);
v___x_294_ = l_System_FilePath_isDir(v_head_292_);
if (v___x_294_ == 0)
{
v_as_x27_288_ = v_tail_293_;
goto _start;
}
else
{
lean_object* v___x_297_; lean_object* v___f_298_; lean_object* v___y_299_; uint8_t v___y_300_; 
v___x_297_ = lean_box(v___x_294_);
v___f_298_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_298_, 0, v___x_297_);
lean_inc(v_head_292_);
{
struct lean_results_1 _res = l_System_FilePath_walkDir(v_head_292_, v___f_298_);
v___y_299_ = _res.v0;
v___y_300_ = _res.v1;
}
if (v___y_300_ == 0)
{
lean_object* v___y_302_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_306_ = lean_unsigned_to_nat(0u);
v___x_307_ = lean_array_get_size(v___y_299_);
v___x_308_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___closed__0));
v___x_309_ = lean_nat_dec_lt(v___x_306_, v___x_307_);
if (v___x_309_ == 0)
{
lean_dec(v___y_299_);
v___y_302_ = v___x_308_;
goto v___jp_301_;
}
else
{
size_t v___x_310_; size_t v___x_311_; lean_object* v___x_312_; 
v___x_310_ = ((size_t)0ULL);
v___x_311_ = lean_usize_of_nat(v___x_307_);
lean_inc_ref(v_ext_287_);
v___x_312_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_SearchPath_findAllWithExt_spec__1(v_ext_287_, v___y_299_, v___x_310_, v___x_311_, v___x_308_);
lean_dec(v___y_299_);
v___y_302_ = v___x_312_;
goto v___jp_301_;
}
v___jp_301_:
{
lean_object* v___x_303_; 
v___x_303_ = l_Array_append___redArg(v_b_289_, v___y_302_);
lean_dec_ref(v___y_302_);
v_as_x27_288_ = v_tail_293_;
v_b_289_ = v___x_303_;
goto _start;
}
}
else
{
lean_dec_ref(v_b_289_);
lean_dec_ref(v_ext_287_);
struct lean_results_1 _res = {v___y_299_, v___y_300_};
return _res;
}
}
}
else
{
uint8_t v_tag_291_; 
lean_dec_ref(v_ext_287_);
v_tag_291_ = 0;
struct lean_results_1 _res = {v_b_289_, v_tag_291_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___boxed(lean_object* v_ext_313_, lean_object* v_as_x27_314_, lean_object* v_b_315_, lean_object* v___y_316_){
_start:
{
lean_object* v_res_317_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg(v_ext_313_, v_as_x27_314_, v_b_315_);
v_res_317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_317_, 0, _res.v0);
}
lean_dec(v_as_x27_314_);
return v_res_317_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_SearchPath_findAllWithExt(lean_object* v_sp_318_, lean_object* v_ext_319_){
_start:
{
lean_object* v_paths_321_; 
v_paths_321_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg___closed__0));
return l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg(v_ext_319_, v_sp_318_, v_paths_321_);
}
}
LEAN_EXPORT lean_object* l_Lean_SearchPath_findAllWithExt___boxed(lean_object* v_sp_324_, lean_object* v_ext_325_, lean_object* v_a_326_){
_start:
{
lean_object* v_res_327_; 
{
struct lean_results_1 _res = l_Lean_SearchPath_findAllWithExt(v_sp_324_, v_ext_325_);
v_res_327_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_327_, 0, _res.v0);
}
lean_dec(v_sp_324_);
return v_res_327_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2(lean_object* v_ext_328_, lean_object* v_as_329_, lean_object* v_as_x27_330_, lean_object* v_b_331_, lean_object* v_a_332_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___redArg(v_ext_328_, v_as_x27_330_, v_b_331_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2___boxed(lean_object* v_ext_336_, lean_object* v_as_337_, lean_object* v_as_x27_338_, lean_object* v_b_339_, lean_object* v_a_340_, lean_object* v___y_341_){
_start:
{
lean_object* v_res_342_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_SearchPath_findAllWithExt_spec__2(v_ext_336_, v_as_337_, v_as_x27_338_, v_b_339_, v_a_340_);
v_res_342_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_342_, 0, _res.v0);
}
lean_dec(v_as_x27_338_);
lean_dec(v_as_337_);
return v_res_342_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_2007882598____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_344_; lean_object* v___x_345_; uint8_t v_tag_346_; 
v___x_344_ = lean_box(0);
v___x_345_ = lean_st_mk_ref(v___x_344_);
v_tag_346_ = 0;
struct lean_results_1 _res = {v___x_345_, v_tag_346_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_2007882598____hygCtx___hyg_2____boxed(lean_object* v_a_347_){
_start:
{
lean_object* v_res_348_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_2007882598____hygCtx___hyg_2_();
v_res_348_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_348_, 0, _res.v0);
}
return v_res_348_;
}
}
static lean_object* _init_l_Lean_getBuildDir___closed__3(void){
_start:
{
lean_object* v___x_352_; lean_object* v___x_353_; lean_object* v___x_354_; lean_object* v___x_355_; lean_object* v___x_356_; lean_object* v___x_357_; 
v___x_352_ = ((lean_object*)(l_Lean_getBuildDir___closed__2));
v___x_353_ = lean_unsigned_to_nat(14u);
v___x_354_ = lean_unsigned_to_nat(22u);
v___x_355_ = ((lean_object*)(l_Lean_getBuildDir___closed__1));
v___x_356_ = ((lean_object*)(l_Lean_getBuildDir___closed__0));
v___x_357_ = l_mkPanicMessageWithDecl(v___x_356_, v___x_355_, v___x_354_, v___x_353_, v___x_352_);
return v___x_357_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getBuildDir(){
_start:
{
lean_object* v___y_359_; uint8_t v___y_360_; 
{
struct lean_results_1 _res = l_IO_appDir();
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
if (v___y_360_ == 0)
{
lean_object* v___x_361_; 
v___x_361_ = l_System_FilePath_parent(v___y_359_);
if (!lean_is_scalar(v___x_361_))
{
lean_object* v_val_365_; uint8_t v_tag_366_; 
v_val_365_ = lean_ctor_get(v___x_361_, 0);
lean_inc(v_val_365_);
lean_dec_ref_known(v___x_361_, 1);
v_tag_366_ = 0;
struct lean_results_1 _res = {v_val_365_, v_tag_366_};
return _res;
}
else
{
lean_object* v___x_362_; lean_object* v___x_363_; uint8_t v_tag_364_; 
v___x_362_ = lean_obj_once(&l_Lean_getBuildDir___closed__3, &l_Lean_getBuildDir___closed__3_once, _init_l_Lean_getBuildDir___closed__3);
v___x_363_ = l_panic___at___00__private_Lean_Util_Path_0__Lean_modToFilePath_go_spec__0(v___x_362_);
v_tag_364_ = 0;
struct lean_results_1 _res = {v___x_363_, v_tag_364_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_359_, v___y_360_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getBuildDir___boxed(lean_object* v_a_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l_Lean_getBuildDir();
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
return v_res_368_;
}
}
static uint8_t _init_l_Lean_getLibDir___closed__1(void){
_start:
{
lean_object* v___x_370_; uint8_t v___x_371_; 
v___x_370_ = lean_box(0);
v___x_371_ = lean_internal_is_stage0(v___x_370_);
return v___x_371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getLibDir(lean_object* v_leanSysroot_374_){
_start:
{
lean_object* v_buildDir_377_; uint8_t v___x_383_; 
v___x_383_ = lean_uint8_once(&l_Lean_getLibDir___closed__1, &l_Lean_getLibDir___closed__1_once, _init_l_Lean_getLibDir___closed__1);
if (v___x_383_ == 0)
{
v_buildDir_377_ = v_leanSysroot_374_;
goto v___jp_376_;
}
else
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v_buildDir_387_; 
v___x_384_ = ((lean_object*)(l_Lean_getLibDir___closed__2));
v___x_385_ = l_System_FilePath_join(v_leanSysroot_374_, v___x_384_);
v___x_386_ = ((lean_object*)(l_Lean_getLibDir___closed__3));
v_buildDir_387_ = l_System_FilePath_join(v___x_385_, v___x_386_);
v_buildDir_377_ = v_buildDir_387_;
goto v___jp_376_;
}
v___jp_376_:
{
lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; uint8_t v_tag_382_; 
v___x_378_ = ((lean_object*)(l_Lean_getLibDir___closed__0));
v___x_379_ = l_System_FilePath_join(v_buildDir_377_, v___x_378_);
v___x_380_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__0));
v___x_381_ = l_System_FilePath_join(v___x_379_, v___x_380_);
v_tag_382_ = 0;
struct lean_results_1 _res = {v___x_381_, v_tag_382_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getLibDir___boxed(lean_object* v_leanSysroot_388_, lean_object* v_a_389_){
_start:
{
lean_object* v_res_390_; 
{
struct lean_results_1 _res = l_Lean_getLibDir(v_leanSysroot_388_);
v_res_390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_390_, 0, _res.v0);
}
return v_res_390_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getBuiltinSearchPath(lean_object* v_leanSysroot_391_){
_start:
{
lean_object* v___y_393_; uint8_t v___y_394_; lean_object* v___x_395_; lean_object* v___x_396_; uint8_t v_tag_397_; 
{
struct lean_results_1 _res = l_Lean_getLibDir(v_leanSysroot_391_);
v___y_393_ = _res.v0;
v___y_394_ = _res.v1;
}
v___x_395_ = lean_box(0);
v___x_396_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_396_, 0, v___y_393_);
lean_ctor_set(v___x_396_, 1, v___x_395_);
v_tag_397_ = 0;
struct lean_results_1 _res = {v___x_396_, v_tag_397_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getBuiltinSearchPath___boxed(lean_object* v_leanSysroot_398_, lean_object* v_a_399_){
_start:
{
lean_object* v_res_400_; 
{
struct lean_results_1 _res = l_Lean_getBuiltinSearchPath(v_leanSysroot_398_);
v_res_400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_400_, 0, _res.v0);
}
return v_res_400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addSearchPathFromEnv(lean_object* v_sp_402_){
_start:
{
lean_object* v___x_404_; lean_object* v___x_405_; 
v___x_404_ = ((lean_object*)(l_Lean_addSearchPathFromEnv___closed__0));
v___x_405_ = lean_io_getenv(v___x_404_);
if (!lean_is_scalar(v___x_405_))
{
lean_object* v_val_407_; lean_object* v___x_408_; lean_object* v___x_409_; uint8_t v_tag_410_; 
v_val_407_ = lean_ctor_get(v___x_405_, 0);
lean_inc(v_val_407_);
lean_dec_ref_known(v___x_405_, 1);
v___x_408_ = l_System_SearchPath_parse(v_val_407_);
v___x_409_ = l_List_appendTR___redArg(v___x_408_, v_sp_402_);
v_tag_410_ = 0;
struct lean_results_1 _res = {v___x_409_, v_tag_410_};
return _res;
}
else
{
uint8_t v_tag_406_; 
v_tag_406_ = 0;
struct lean_results_1 _res = {v_sp_402_, v_tag_406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_addSearchPathFromEnv___boxed(lean_object* v_sp_411_, lean_object* v_a_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_Lean_addSearchPathFromEnv(v_sp_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_initSearchPath(lean_object* v_leanSysroot_414_, lean_object* v_sp_415_){
_start:
{
lean_object* v___y_417_; uint8_t v___y_418_; 
{
struct lean_results_1 _res = l_Lean_getBuiltinSearchPath(v_leanSysroot_414_);
v___y_417_ = _res.v0;
v___y_418_ = _res.v1;
}
if (v___y_418_ == 0)
{
lean_object* v___y_419_; uint8_t v___y_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; uint8_t v_tag_425_; 
{
struct lean_results_1 _res = l_Lean_addSearchPathFromEnv(v___y_417_);
v___y_419_ = _res.v0;
v___y_420_ = _res.v1;
}
v___x_421_ = l_List_appendTR___redArg(v_sp_415_, v___y_419_);
v___x_422_ = l_Lean_searchPathRef;
v___x_423_ = lean_box(0);
v___x_424_ = lean_st_ref_swap(v___x_422_, v___x_421_);
lean_dec(v___x_424_);
v_tag_425_ = 0;
struct lean_results_1 _res = {v___x_423_, v_tag_425_};
return _res;
}
else
{
uint8_t v_tag_426_; 
lean_dec(v_sp_415_);
v_tag_426_ = 1;
struct lean_results_1 _res = {v___y_417_, v_tag_426_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_initSearchPath___boxed(lean_object* v_leanSysroot_427_, lean_object* v_sp_428_, lean_object* v_a_429_){
_start:
{
lean_object* v_res_430_; 
{
struct lean_results_1 _res = l_Lean_initSearchPath(v_leanSysroot_427_, v_sp_428_);
v_res_430_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_430_, 0, _res.v0);
}
return v_res_430_;
}
}
LEAN_EXPORT lean_object* lean_init_search_path(){
_start:
{
lean_object* v___y_432_; uint8_t v___y_433_; 
{
struct lean_results_1 _res = l_Lean_getBuildDir();
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
if (v___y_433_ == 0)
{
lean_object* v___x_434_; lean_object* v___x_435_; 
v___x_434_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_initSearchPath(v___y_432_, v___x_434_);
v___x_435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_435_, 0, _res.v0);
}
return v___x_435_;
}
else
{
lean_object* v___x_436_; 
v___x_436_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_436_, 0, v___y_432_);
return v___x_436_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_initSearchPathInternal___boxed(lean_object* v_a_437_){
_start:
{
lean_object* v_res_438_; 
v_res_438_ = lean_init_search_path();
return v_res_438_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_442_; lean_object* v___x_443_; uint8_t v_tag_444_; 
v___x_442_ = ((lean_object*)(l___private_Lean_Util_Path_0__Lean_initFn___closed__0_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2_));
v___x_443_ = lean_st_mk_ref(v___x_442_);
v_tag_444_ = 0;
struct lean_results_1 _res = {v___x_443_, v_tag_444_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2____boxed(lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2_();
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
return v_res_446_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___redArg(lean_object* v_x_447_, lean_object* v_x_448_){
_start:
{
if (!lean_is_scalar(v_x_448_))
{
lean_object* v_head_450_; lean_object* v_tail_451_; lean_object* v_fst_452_; lean_object* v_snd_453_; uint8_t v___x_454_; 
v_head_450_ = lean_ctor_get(v_x_448_, 0);
v_tail_451_ = lean_ctor_get(v_x_448_, 1);
v_fst_452_ = lean_ctor_get(v_head_450_, 0);
v_snd_453_ = lean_ctor_get(v_head_450_, 1);
v___x_454_ = lean_name_eq(v_x_447_, v_fst_452_);
if (v___x_454_ == 0)
{
v_x_448_ = v_tail_451_;
goto _start;
}
else
{
lean_object* v___x_456_; 
lean_inc(v_snd_453_);
v___x_456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_456_, 0, v_snd_453_);
return v___x_456_;
}
}
else
{
lean_object* v___x_449_; 
v___x_449_ = lean_box(0);
return v___x_449_;
}
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___redArg___boxed(lean_object* v_x_457_, lean_object* v_x_458_){
_start:
{
lean_object* v_res_459_; 
v_res_459_ = l_List_lookup___at___00Lean_findOLean_spec__0___redArg(v_x_457_, v_x_458_);
lean_dec(v_x_458_);
lean_dec(v_x_457_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_findOLean_spec__1(lean_object* v_a_460_, lean_object* v_a_461_){
_start:
{
if (!lean_is_scalar(v_a_460_))
{
lean_object* v_head_463_; lean_object* v_tail_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_472_; 
v_head_463_ = lean_ctor_get(v_a_460_, 0);
v_tail_464_ = lean_ctor_get(v_a_460_, 1);
v_isSharedCheck_472_ = !lean_is_exclusive(v_a_460_);
if (v_isSharedCheck_472_ == 0)
{
v___x_466_ = v_a_460_;
v_isShared_467_ = v_isSharedCheck_472_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_tail_464_);
lean_inc(v_head_463_);
lean_dec(v_a_460_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_472_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
lean_ctor_set(v___x_466_, 1, v_a_461_);
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_471_; 
v_reuseFailAlloc_471_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_471_, 0, v_head_463_);
lean_ctor_set(v_reuseFailAlloc_471_, 1, v_a_461_);
v___x_469_ = v_reuseFailAlloc_471_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
v_a_460_ = v_tail_464_;
v_a_461_ = v___x_469_;
goto _start;
}
}
}
else
{
lean_object* v___x_462_; 
v___x_462_ = l_List_reverse___redArg(v_a_461_);
return v___x_462_;
}
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00Lean_findOLean_spec__2(lean_object* v_x_473_, lean_object* v_x_474_){
_start:
{
if (!lean_is_scalar(v_x_473_))
{
if (!lean_is_scalar(v_x_474_))
{
lean_object* v_head_478_; lean_object* v_tail_479_; lean_object* v_head_480_; lean_object* v_tail_481_; uint8_t v___x_482_; 
v_head_478_ = lean_ctor_get(v_x_473_, 0);
v_tail_479_ = lean_ctor_get(v_x_473_, 1);
v_head_480_ = lean_ctor_get(v_x_474_, 0);
v_tail_481_ = lean_ctor_get(v_x_474_, 1);
v___x_482_ = lean_string_dec_eq(v_head_478_, v_head_480_);
if (v___x_482_ == 0)
{
return v___x_482_;
}
else
{
v_x_473_ = v_tail_479_;
v_x_474_ = v_tail_481_;
goto _start;
}
}
else
{
uint8_t v___x_477_; 
v___x_477_ = 0;
return v___x_477_;
}
}
else
{
if (!lean_is_scalar(v_x_474_))
{
uint8_t v___x_476_; 
v___x_476_ = 0;
return v___x_476_;
}
else
{
uint8_t v___x_475_; 
v___x_475_ = 1;
return v___x_475_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00Lean_findOLean_spec__2___boxed(lean_object* v_x_484_, lean_object* v_x_485_){
_start:
{
uint8_t v_res_486_; lean_object* v_r_487_; 
v_res_486_ = l_List_beq___at___00Lean_findOLean_spec__2(v_x_484_, v_x_485_);
lean_dec(v_x_485_);
lean_dec(v_x_484_);
v_r_487_ = lean_box(v_res_486_);
return v_r_487_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findOLean(lean_object* v_mod_494_){
_start:
{
lean_object* v___x_496_; lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___y_502_; lean_object* v_fst_541_; lean_object* v_snd_542_; uint8_t v___x_543_; 
v___x_496_ = l_Lean_searchPathRef;
v___x_497_ = lean_st_ref_get(v___x_496_);
v___x_498_ = l_Lean_Name_getRoot(v_mod_494_);
v___x_499_ = l___private_Lean_Util_Path_0__Lean_oleanRootCacheRef;
v___x_500_ = lean_st_ref_get(v___x_499_);
v_fst_541_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_fst_541_);
v_snd_542_ = lean_ctor_get(v___x_500_, 1);
lean_inc(v_snd_542_);
lean_dec(v___x_500_);
v___x_543_ = l_List_beq___at___00Lean_findOLean_spec__2(v_fst_541_, v___x_497_);
lean_dec(v_fst_541_);
if (v___x_543_ == 0)
{
lean_object* v___x_544_; 
lean_dec(v_snd_542_);
v___x_544_ = lean_box(0);
v___y_502_ = v___x_544_;
goto v___jp_501_;
}
else
{
v___y_502_ = v_snd_542_;
goto v___jp_501_;
}
v___jp_501_:
{
lean_object* v___x_503_; 
v___x_503_ = l_List_lookup___at___00Lean_findOLean_spec__0___redArg(v___x_498_, v___y_502_);
if (!lean_is_scalar(v___x_503_))
{
lean_object* v_val_537_; lean_object* v___x_538_; lean_object* v___x_539_; uint8_t v_tag_540_; 
lean_dec(v___y_502_);
lean_dec(v___x_498_);
lean_dec(v___x_497_);
v_val_537_ = lean_ctor_get(v___x_503_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v___x_503_, 1);
v___x_538_ = ((lean_object*)(l_Lean_findOLean___closed__0));
v___x_539_ = l_Lean_modToFilePath(v_val_537_, v_mod_494_, v___x_538_);
lean_dec(v_val_537_);
v_tag_540_ = 0;
struct lean_results_1 _res = {v___x_539_, v_tag_540_};
return _res;
}
else
{
lean_object* v___x_504_; lean_object* v___y_505_; uint8_t v___y_506_; 
v___x_504_ = ((lean_object*)(l_Lean_findOLean___closed__0));
lean_inc(v___x_497_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findRootWithExt(v___x_497_, v___x_504_, v_mod_494_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (!lean_is_scalar(v___y_505_))
{
lean_object* v_val_526_; lean_object* v___x_527_; 
v_val_526_ = lean_ctor_get(v___y_505_, 0);
lean_inc(v_val_526_);
lean_dec_ref_known(v___y_505_, 1);
v___x_527_ = lean_runtime_deep_copy(v___x_498_);
lean_dec(v___x_498_);
if (lean_ptr_tag(v___x_527_) == 0)
{
lean_object* v_a_528_; lean_object* v___x_529_; lean_object* v___x_530_; lean_object* v___x_531_; lean_object* v___x_532_; lean_object* v___x_533_; uint8_t v_tag_534_; 
v_a_528_ = lean_ctor_get(v___x_527_, 0);
lean_inc(v_a_528_);
lean_dec_ref_known(v___x_527_, 1);
lean_inc(v_val_526_);
v___x_529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_529_, 0, v_a_528_);
lean_ctor_set(v___x_529_, 1, v_val_526_);
v___x_530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
lean_ctor_set(v___x_530_, 1, v___y_502_);
v___x_531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_531_, 0, v___x_497_);
lean_ctor_set(v___x_531_, 1, v___x_530_);
v___x_532_ = lean_st_ref_swap(v___x_499_, v___x_531_);
lean_dec(v___x_532_);
v___x_533_ = l_Lean_modToFilePath(v_val_526_, v_mod_494_, v___x_504_);
lean_dec(v_val_526_);
v_tag_534_ = 0;
struct lean_results_1 _res = {v___x_533_, v_tag_534_};
return _res;
}
else
{
lean_object* v_a_535_; uint8_t v_tag_536_; 
lean_dec(v_val_526_);
lean_dec(v___y_502_);
lean_dec(v___x_497_);
lean_dec(v_mod_494_);
v_a_535_ = lean_ctor_get(v___x_527_, 0);
lean_inc(v_a_535_);
lean_dec_ref_known(v___x_527_, 1);
v_tag_536_ = 1;
struct lean_results_1 _res = {v_a_535_, v_tag_536_};
return _res;
}
}
else
{
uint8_t v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; uint8_t v_tag_525_; 
lean_dec(v___y_502_);
lean_dec(v_mod_494_);
v___x_507_ = 0;
v___x_508_ = l_Lean_Name_toString(v___x_498_, v___x_507_);
v___x_509_ = ((lean_object*)(l_Lean_findOLean___closed__1));
v___x_510_ = lean_string_append(v___x_509_, v___x_508_);
v___x_511_ = ((lean_object*)(l_Lean_findOLean___closed__2));
v___x_512_ = lean_string_append(v___x_510_, v___x_511_);
v___x_513_ = lean_string_append(v___x_512_, v___x_508_);
v___x_514_ = ((lean_object*)(l_Lean_findOLean___closed__3));
v___x_515_ = lean_string_append(v___x_513_, v___x_514_);
v___x_516_ = lean_string_append(v___x_515_, v___x_508_);
lean_dec_ref(v___x_508_);
v___x_517_ = ((lean_object*)(l_Lean_findOLean___closed__4));
v___x_518_ = lean_string_append(v___x_516_, v___x_517_);
v___x_519_ = ((lean_object*)(l_Lean_findOLean___closed__5));
v___x_520_ = lean_box(0);
v___x_521_ = l_List_mapTR_loop___at___00Lean_findOLean_spec__1(v___x_497_, v___x_520_);
v___x_522_ = l_String_intercalate(v___x_519_, v___x_521_);
v___x_523_ = lean_string_append(v___x_518_, v___x_522_);
lean_dec_ref(v___x_522_);
v___x_524_ = lean_mk_io_user_error(v___x_523_);
v_tag_525_ = 1;
struct lean_results_1 _res = {v___x_524_, v_tag_525_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findOLean___boxed(lean_object* v_mod_545_, lean_object* v_a_546_){
_start:
{
lean_object* v_res_547_; 
{
struct lean_results_1 _res = l_Lean_findOLean(v_mod_545_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
return v_res_547_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0(lean_object* v_00_u03b2_548_, lean_object* v_x_549_, lean_object* v_x_550_){
_start:
{
lean_object* v___x_551_; 
v___x_551_ = l_List_lookup___at___00Lean_findOLean_spec__0___redArg(v_x_549_, v_x_550_);
return v___x_551_;
}
}
LEAN_EXPORT lean_object* l_List_lookup___at___00Lean_findOLean_spec__0___boxed(lean_object* v_00_u03b2_552_, lean_object* v_x_553_, lean_object* v_x_554_){
_start:
{
lean_object* v_res_555_; 
v_res_555_ = l_List_lookup___at___00Lean_findOLean_spec__0(v_00_u03b2_552_, v_x_553_, v_x_554_);
lean_dec(v_x_554_);
lean_dec(v_x_553_);
return v_res_555_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findLean(lean_object* v_sp_557_, lean_object* v_mod_558_){
_start:
{
lean_object* v___x_560_; lean_object* v___y_561_; uint8_t v___y_562_; 
v___x_560_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__0));
lean_inc(v_mod_558_);
lean_inc(v_sp_557_);
{
struct lean_results_1 _res = l_Lean_SearchPath_findWithExt(v_sp_557_, v___x_560_, v_mod_558_);
v___y_561_ = _res.v0;
v___y_562_ = _res.v1;
}
if (!lean_is_scalar(v___y_561_))
{
lean_object* v_val_583_; uint8_t v_tag_584_; 
lean_dec(v_mod_558_);
lean_dec(v_sp_557_);
v_val_583_ = lean_ctor_get(v___y_561_, 0);
lean_inc(v_val_583_);
lean_dec_ref_known(v___y_561_, 1);
v_tag_584_ = 0;
struct lean_results_1 _res = {v_val_583_, v_tag_584_};
return _res;
}
else
{
lean_object* v___x_563_; uint8_t v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; lean_object* v___x_579_; lean_object* v___x_580_; lean_object* v___x_581_; uint8_t v_tag_582_; 
v___x_563_ = l_Lean_Name_getRoot(v_mod_558_);
lean_dec(v_mod_558_);
v___x_564_ = 0;
v___x_565_ = l_Lean_Name_toString(v___x_563_, v___x_564_);
v___x_566_ = ((lean_object*)(l_Lean_findOLean___closed__1));
v___x_567_ = lean_string_append(v___x_566_, v___x_565_);
v___x_568_ = ((lean_object*)(l_Lean_findOLean___closed__2));
v___x_569_ = lean_string_append(v___x_567_, v___x_568_);
v___x_570_ = lean_string_append(v___x_569_, v___x_565_);
v___x_571_ = ((lean_object*)(l_Lean_findOLean___closed__3));
v___x_572_ = lean_string_append(v___x_570_, v___x_571_);
v___x_573_ = lean_string_append(v___x_572_, v___x_565_);
lean_dec_ref(v___x_565_);
v___x_574_ = ((lean_object*)(l_Lean_findLean___closed__0));
v___x_575_ = lean_string_append(v___x_573_, v___x_574_);
v___x_576_ = ((lean_object*)(l_Lean_findOLean___closed__5));
v___x_577_ = lean_box(0);
v___x_578_ = l_List_mapTR_loop___at___00Lean_findOLean_spec__1(v_sp_557_, v___x_577_);
v___x_579_ = l_String_intercalate(v___x_576_, v___x_578_);
v___x_580_ = lean_string_append(v___x_575_, v___x_579_);
lean_dec_ref(v___x_579_);
v___x_581_ = lean_mk_io_user_error(v___x_580_);
v_tag_582_ = 1;
struct lean_results_1 _res = {v___x_581_, v_tag_582_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_findLean___boxed(lean_object* v_sp_585_, lean_object* v_mod_586_, lean_object* v_a_587_){
_start:
{
lean_object* v_res_588_; 
{
struct lean_results_1 _res = l_Lean_findLean(v_sp_585_, v_mod_586_);
v_res_588_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_588_, 0, _res.v0);
}
return v_res_588_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getSrcSearchPath(){
_start:
{
lean_object* v___x_593_; lean_object* v___x_594_; lean_object* v___y_596_; 
v___x_593_ = ((lean_object*)(l_Lean_getSrcSearchPath___closed__0));
v___x_594_ = lean_io_getenv(v___x_593_);
if (!lean_is_scalar(v___x_594_))
{
lean_object* v_val_614_; lean_object* v___x_615_; 
v_val_614_ = lean_ctor_get(v___x_594_, 0);
lean_inc(v_val_614_);
lean_dec_ref_known(v___x_594_, 1);
v___x_615_ = l_System_SearchPath_parse(v_val_614_);
v___y_596_ = v___x_615_;
goto v___jp_595_;
}
else
{
lean_object* v___x_613_; 
v___x_613_ = lean_box(0);
v___y_596_ = v___x_613_;
goto v___jp_595_;
}
v___jp_595_:
{
lean_object* v___y_597_; uint8_t v___y_598_; 
{
struct lean_results_1 _res = l_IO_appDir();
v___y_597_ = _res.v0;
v___y_598_ = _res.v1;
}
if (v___y_598_ == 0)
{
lean_object* v___x_599_; lean_object* v___x_600_; lean_object* v___x_601_; lean_object* v___x_602_; lean_object* v___x_603_; lean_object* v___x_604_; lean_object* v___x_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; uint8_t v_tag_611_; 
v___x_599_ = ((lean_object*)(l_Lean_getLibDir___closed__2));
v___x_600_ = l_System_FilePath_join(v___y_597_, v___x_599_);
v___x_601_ = ((lean_object*)(l_Lean_getSrcSearchPath___closed__1));
v___x_602_ = l_System_FilePath_join(v___x_600_, v___x_601_);
v___x_603_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__0));
v___x_604_ = l_System_FilePath_join(v___x_602_, v___x_603_);
v___x_605_ = ((lean_object*)(l_Lean_getSrcSearchPath___closed__2));
lean_inc_ref(v___x_604_);
v___x_606_ = l_System_FilePath_join(v___x_604_, v___x_605_);
v___x_607_ = lean_box(0);
v___x_608_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_608_, 0, v___x_604_);
lean_ctor_set(v___x_608_, 1, v___x_607_);
v___x_609_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_609_, 0, v___x_606_);
lean_ctor_set(v___x_609_, 1, v___x_608_);
v___x_610_ = l_List_appendTR___redArg(v___y_596_, v___x_609_);
v_tag_611_ = 0;
struct lean_results_1 _res = {v___x_610_, v_tag_611_};
return _res;
}
else
{
uint8_t v_tag_612_; 
lean_dec(v___y_596_);
v_tag_612_ = 1;
struct lean_results_1 _res = {v___y_597_, v_tag_612_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_getSrcSearchPath___boxed(lean_object* v_a_616_){
_start:
{
lean_object* v_res_617_; 
{
struct lean_results_1 _res = l_Lean_getSrcSearchPath();
v_res_617_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_617_, 0, _res.v0);
}
return v_res_617_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_moduleNameOfFileName_spec__0(lean_object* v_x_618_, lean_object* v_x_619_){
_start:
{
if (!lean_is_scalar(v_x_619_))
{
lean_object* v_head_620_; lean_object* v_tail_621_; lean_object* v___x_622_; 
v_head_620_ = lean_ctor_get(v_x_619_, 0);
lean_inc(v_head_620_);
v_tail_621_ = lean_ctor_get(v_x_619_, 1);
lean_inc(v_tail_621_);
lean_dec_ref_known(v_x_619_, 2);
v___x_622_ = l_Lean_Name_str___override(v_x_618_, v_head_620_);
v_x_618_ = v___x_622_;
v_x_619_ = v_tail_621_;
goto _start;
}
else
{
return v_x_618_;
}
}
}
static lean_object* _init_l_Lean_moduleNameOfFileName___closed__3(void){
_start:
{
uint32_t v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_627_ = l_System_FilePath_pathSeparator;
v___x_628_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__2));
v___x_629_ = lean_string_push(v___x_628_, v___x_627_);
return v___x_629_;
}
}
static lean_object* _init_l_Lean_moduleNameOfFileName___closed__4(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = lean_obj_once(&l_Lean_moduleNameOfFileName___closed__3, &l_Lean_moduleNameOfFileName___closed__3_once, _init_l_Lean_moduleNameOfFileName___closed__3);
v___x_631_ = lean_string_utf8_byte_size(v___x_630_);
return v___x_631_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_moduleNameOfFileName(lean_object* v_fname_632_, lean_object* v_rootDir_633_){
_start:
{
lean_object* v___x_635_; 
v___x_635_ = lean_io_realpath(v_fname_632_);
if (lean_ptr_tag(v___x_635_) == 0)
{
lean_object* v_a_636_; lean_object* v___y_638_; lean_object* v_rootDir_649_; lean_object* v___y_668_; lean_object* v___y_669_; lean_object* v_rootDir_672_; 
v_a_636_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_a_636_);
lean_dec_ref_known(v___x_635_, 1);
if (!lean_is_scalar(v_rootDir_633_))
{
lean_object* v_val_687_; 
v_val_687_ = lean_ctor_get(v_rootDir_633_, 0);
lean_inc(v_val_687_);
lean_dec_ref_known(v_rootDir_633_, 1);
v_rootDir_672_ = v_val_687_;
goto v___jp_671_;
}
else
{
lean_object* v___x_683_; 
v___x_683_ = lean_io_current_dir();
if (lean_ptr_tag(v___x_683_) == 0)
{
lean_object* v_a_684_; 
v_a_684_ = lean_ctor_get(v___x_683_, 0);
lean_inc(v_a_684_);
lean_dec_ref_known(v___x_683_, 1);
v_rootDir_672_ = v_a_684_;
goto v___jp_671_;
}
else
{
lean_object* v_a_685_; uint8_t v_tag_686_; 
lean_dec(v_a_636_);
v_a_685_ = lean_ctor_get(v___x_683_, 0);
lean_inc(v_a_685_);
lean_dec_ref_known(v___x_683_, 1);
v_tag_686_ = 1;
struct lean_results_1 _res = {v_a_685_, v_tag_686_};
return _res;
}
}
v___jp_637_:
{
lean_object* v___x_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; lean_object* v___x_644_; lean_object* v___x_645_; lean_object* v___x_646_; uint8_t v_tag_647_; 
v___x_639_ = ((lean_object*)(l_Lean_moduleNameOfFileName___closed__0));
v___x_640_ = lean_string_append(v___x_639_, v_a_636_);
lean_dec(v_a_636_);
v___x_641_ = ((lean_object*)(l_Lean_moduleNameOfFileName___closed__1));
v___x_642_ = lean_string_append(v___x_640_, v___x_641_);
v___x_643_ = lean_string_append(v___x_642_, v___y_638_);
lean_dec_ref(v___y_638_);
v___x_644_ = ((lean_object*)(l_Lean_moduleNameOfFileName___closed__2));
v___x_645_ = lean_string_append(v___x_643_, v___x_644_);
v___x_646_ = lean_mk_io_user_error(v___x_645_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___x_646_, v_tag_647_};
return _res;
}
v___jp_648_:
{
lean_object* v___x_650_; lean_object* v___x_651_; lean_object* v___x_652_; uint8_t v___x_653_; 
lean_inc(v_a_636_);
v___x_650_ = l_System_FilePath_normalize(v_a_636_);
v___x_651_ = lean_string_utf8_byte_size(v___x_650_);
v___x_652_ = lean_string_utf8_byte_size(v_rootDir_649_);
v___x_653_ = lean_nat_dec_le(v___x_652_, v___x_651_);
if (v___x_653_ == 0)
{
lean_dec_ref(v___x_650_);
v___y_638_ = v_rootDir_649_;
goto v___jp_637_;
}
else
{
lean_object* v___x_654_; uint8_t v___x_655_; 
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_655_ = lean_string_memcmp(v___x_650_, v_rootDir_649_, v___x_654_, v___x_654_, v___x_652_);
lean_dec_ref(v___x_650_);
if (v___x_655_ == 0)
{
v___y_638_ = v_rootDir_649_;
goto v___jp_637_;
}
else
{
lean_object* v___x_656_; lean_object* v___x_657_; lean_object* v___x_658_; lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; uint8_t v_tag_666_; 
v___x_656_ = lean_string_length(v_rootDir_649_);
lean_dec_ref(v_rootDir_649_);
v___x_657_ = lean_string_utf8_byte_size(v_a_636_);
lean_inc(v_a_636_);
v___x_658_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_658_, 0, v_a_636_);
lean_ctor_set(v___x_658_, 1, v___x_654_);
lean_ctor_set(v___x_658_, 2, v___x_657_);
v___x_659_ = l_String_Slice_Pos_nextn(v___x_658_, v___x_654_, v___x_656_);
lean_dec_ref_known(v___x_658_, 3);
v___x_660_ = lean_string_utf8_extract_fast(v_a_636_, v___x_659_, v___x_657_);
lean_dec(v___x_659_);
lean_dec(v_a_636_);
v___x_661_ = ((lean_object*)(l_Lean_forEachModuleInDir___redArg___lam__4___closed__2));
v___x_662_ = l_System_FilePath_withExtension(v___x_660_, v___x_661_);
v___x_663_ = lean_box(0);
v___x_664_ = l_System_FilePath_components(v___x_662_);
v___x_665_ = l_List_foldl___at___00Lean_moduleNameOfFileName_spec__0(v___x_663_, v___x_664_);
v_tag_666_ = 0;
struct lean_results_1 _res = {v___x_665_, v_tag_666_};
return _res;
}
}
}
v___jp_667_:
{
lean_object* v___x_670_; 
v___x_670_ = lean_string_append(v___y_669_, v___y_668_);
v_rootDir_649_ = v___x_670_;
goto v___jp_648_;
}
v___jp_671_:
{
lean_object* v___y_673_; uint8_t v___y_674_; 
{
struct lean_results_1 _res = l_Lean_realPathNormalized(v_rootDir_672_);
v___y_673_ = _res.v0;
v___y_674_ = _res.v1;
}
if (v___y_674_ == 0)
{
lean_object* v___x_675_; lean_object* v___x_676_; lean_object* v___x_677_; uint8_t v___x_678_; 
v___x_675_ = lean_obj_once(&l_Lean_moduleNameOfFileName___closed__3, &l_Lean_moduleNameOfFileName___closed__3_once, _init_l_Lean_moduleNameOfFileName___closed__3);
v___x_676_ = lean_string_utf8_byte_size(v___y_673_);
v___x_677_ = lean_obj_once(&l_Lean_moduleNameOfFileName___closed__4, &l_Lean_moduleNameOfFileName___closed__4_once, _init_l_Lean_moduleNameOfFileName___closed__4);
v___x_678_ = lean_nat_dec_le(v___x_677_, v___x_676_);
if (v___x_678_ == 0)
{
v___y_668_ = v___x_675_;
v___y_669_ = v___y_673_;
goto v___jp_667_;
}
else
{
lean_object* v___x_679_; lean_object* v___x_680_; uint8_t v___x_681_; 
v___x_679_ = lean_unsigned_to_nat(0u);
v___x_680_ = lean_nat_sub(v___x_676_, v___x_677_);
v___x_681_ = lean_string_memcmp(v___y_673_, v___x_675_, v___x_680_, v___x_679_, v___x_677_);
lean_dec(v___x_680_);
if (v___x_681_ == 0)
{
v___y_668_ = v___x_675_;
v___y_669_ = v___y_673_;
goto v___jp_667_;
}
else
{
v_rootDir_649_ = v___y_673_;
goto v___jp_648_;
}
}
}
else
{
uint8_t v_tag_682_; 
lean_dec(v_a_636_);
v_tag_682_ = 1;
struct lean_results_1 _res = {v___y_673_, v_tag_682_};
return _res;
}
}
}
else
{
lean_object* v_a_688_; uint8_t v_tag_689_; 
lean_dec(v_rootDir_633_);
v_a_688_ = lean_ctor_get(v___x_635_, 0);
lean_inc(v_a_688_);
lean_dec_ref_known(v___x_635_, 1);
v_tag_689_ = 1;
struct lean_results_1 _res = {v_a_688_, v_tag_689_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_moduleNameOfFileName___boxed(lean_object* v_fname_690_, lean_object* v_rootDir_691_, lean_object* v_a_692_){
_start:
{
lean_object* v_res_693_; 
{
struct lean_results_1 _res = l_Lean_moduleNameOfFileName(v_fname_690_, v_rootDir_691_);
v_res_693_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_693_, 0, _res.v0);
}
return v_res_693_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg(lean_object* v_fname_697_, lean_object* v_as_x27_698_, lean_object* v_b_699_){
_start:
{
if (!lean_is_scalar(v_as_x27_698_))
{
lean_object* v_head_702_; lean_object* v_tail_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___y_707_; uint8_t v___y_708_; 
lean_dec_ref(v_b_699_);
v_head_702_ = lean_ctor_get(v_as_x27_698_, 0);
v_tail_703_ = lean_ctor_get(v_as_x27_698_, 1);
v___x_704_ = lean_box(0);
v___x_705_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___closed__0));
lean_inc(v_head_702_);
v___x_706_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_706_, 0, v_head_702_);
lean_inc_ref(v_fname_697_);
{
struct lean_results_1 _res = l_Lean_moduleNameOfFileName(v_fname_697_, v___x_706_);
v___y_707_ = _res.v0;
v___y_708_ = _res.v1;
}
if (v___y_708_ == 0)
{
lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; uint8_t v_tag_712_; 
lean_dec_ref(v_fname_697_);
v___x_709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_709_, 0, v___y_707_);
v___x_710_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_710_, 0, v___x_709_);
v___x_711_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_711_, 0, v___x_710_);
lean_ctor_set(v___x_711_, 1, v___x_704_);
v_tag_712_ = 0;
struct lean_results_1 _res = {v___x_711_, v_tag_712_};
return _res;
}
else
{
lean_dec(v___y_707_);
v_as_x27_698_ = v_tail_703_;
v_b_699_ = v___x_705_;
goto _start;
}
}
else
{
uint8_t v_tag_701_; 
lean_dec_ref(v_fname_697_);
v_tag_701_ = 0;
struct lean_results_1 _res = {v_b_699_, v_tag_701_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___boxed(lean_object* v_fname_715_, lean_object* v_as_x27_716_, lean_object* v_b_717_, lean_object* v___y_718_){
_start:
{
lean_object* v_res_719_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg(v_fname_715_, v_as_x27_716_, v_b_717_);
v_res_719_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_719_, 0, _res.v0);
}
lean_dec(v_as_x27_716_);
return v_res_719_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_searchModuleNameOfFileName(lean_object* v_fname_720_, lean_object* v_rootDirs_721_){
_start:
{
lean_object* v___x_723_; lean_object* v___x_724_; lean_object* v___y_725_; uint8_t v___y_726_; lean_object* v_fst_727_; 
v___x_723_ = lean_box(0);
v___x_724_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg(v_fname_720_, v_rootDirs_721_, v___x_724_);
v___y_725_ = _res.v0;
v___y_726_ = _res.v1;
}
v_fst_727_ = lean_ctor_get(v___y_725_, 0);
lean_inc(v_fst_727_);
lean_dec(v___y_725_);
if (!lean_is_scalar(v_fst_727_))
{
lean_object* v_val_729_; uint8_t v_tag_730_; 
v_val_729_ = lean_ctor_get(v_fst_727_, 0);
lean_inc(v_val_729_);
lean_dec_ref_known(v_fst_727_, 1);
v_tag_730_ = 0;
struct lean_results_1 _res = {v_val_729_, v_tag_730_};
return _res;
}
else
{
uint8_t v_tag_728_; 
v_tag_728_ = 0;
struct lean_results_1 _res = {v___x_723_, v_tag_728_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_searchModuleNameOfFileName___boxed(lean_object* v_fname_731_, lean_object* v_rootDirs_732_, lean_object* v_a_733_){
_start:
{
lean_object* v_res_734_; 
{
struct lean_results_1 _res = l_Lean_searchModuleNameOfFileName(v_fname_731_, v_rootDirs_732_);
v_res_734_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_734_, 0, _res.v0);
}
lean_dec(v_rootDirs_732_);
return v_res_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0(lean_object* v_fname_735_, lean_object* v_as_736_, lean_object* v_as_x27_737_, lean_object* v_b_738_, lean_object* v_a_739_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___redArg(v_fname_735_, v_as_x27_737_, v_b_738_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0___boxed(lean_object* v_fname_743_, lean_object* v_as_744_, lean_object* v_as_x27_745_, lean_object* v_b_746_, lean_object* v_a_747_, lean_object* v___y_748_){
_start:
{
lean_object* v_res_749_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_searchModuleNameOfFileName_spec__0(v_fname_743_, v_as_744_, v_as_x27_745_, v_b_746_, v_a_747_);
v_res_749_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_749_, 0, _res.v0);
}
lean_dec(v_as_x27_745_);
lean_dec(v_as_744_);
return v_res_749_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_findSysroot(lean_object* v_lean_760_){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = ((lean_object*)(l_Lean_findSysroot___closed__0));
v___x_763_ = lean_io_getenv(v___x_762_);
if (!lean_is_scalar(v___x_763_))
{
lean_object* v_val_783_; uint8_t v_tag_784_; 
lean_dec_ref(v_lean_760_);
v_val_783_ = lean_ctor_get(v___x_763_, 0);
lean_inc(v_val_783_);
lean_dec_ref_known(v___x_763_, 1);
v_tag_784_ = 0;
struct lean_results_1 _res = {v_val_783_, v_tag_784_};
return _res;
}
else
{
lean_object* v___x_764_; lean_object* v___x_765_; lean_object* v___x_766_; lean_object* v___x_767_; lean_object* v___x_768_; uint8_t v___x_769_; uint8_t v___x_770_; lean_object* v___x_771_; lean_object* v___y_772_; uint8_t v___y_773_; 
v___x_764_ = ((lean_object*)(l_Lean_findSysroot___closed__1));
v___x_765_ = ((lean_object*)(l_Lean_findSysroot___closed__3));
v___x_766_ = lean_box(0);
v___x_767_ = lean_unsigned_to_nat(0u);
v___x_768_ = ((lean_object*)(l_Lean_findSysroot___closed__4));
v___x_769_ = 1;
v___x_770_ = 0;
v___x_771_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_771_, 0, v___x_764_);
lean_ctor_set(v___x_771_, 1, v_lean_760_);
lean_ctor_set(v___x_771_, 2, v___x_765_);
lean_ctor_set(v___x_771_, 3, v___x_766_);
lean_ctor_set(v___x_771_, 4, v___x_768_);
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*5, v___x_769_);
lean_ctor_set_uint8(v___x_771_, sizeof(void*)*5 + 1, v___x_770_);
{
struct lean_results_1 _res = l_IO_Process_run(v___x_771_, v___x_763_);
v___y_772_ = _res.v0;
v___y_773_ = _res.v1;
}
if (v___y_773_ == 0)
{
lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v_str_777_; lean_object* v_startInclusive_778_; lean_object* v_endExclusive_779_; lean_object* v___x_780_; uint8_t v_tag_781_; 
v___x_774_ = lean_string_utf8_byte_size(v___y_772_);
v___x_775_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_775_, 0, v___y_772_);
lean_ctor_set(v___x_775_, 1, v___x_767_);
lean_ctor_set(v___x_775_, 2, v___x_774_);
v___x_776_ = l_String_Slice_trimAscii(v___x_775_);
v_str_777_ = lean_ctor_get(v___x_776_, 0);
lean_inc_ref(v_str_777_);
v_startInclusive_778_ = lean_ctor_get(v___x_776_, 1);
lean_inc(v_startInclusive_778_);
v_endExclusive_779_ = lean_ctor_get(v___x_776_, 2);
lean_inc(v_endExclusive_779_);
lean_dec_ref(v___x_776_);
v___x_780_ = lean_string_utf8_extract_fast(v_str_777_, v_startInclusive_778_, v_endExclusive_779_);
lean_dec(v_endExclusive_779_);
lean_dec(v_startInclusive_778_);
lean_dec_ref(v_str_777_);
v_tag_781_ = 0;
struct lean_results_1 _res = {v___x_780_, v_tag_781_};
return _res;
}
else
{
uint8_t v_tag_782_; 
v_tag_782_ = 1;
struct lean_results_1 _res = {v___y_772_, v_tag_782_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_findSysroot___boxed(lean_object* v_lean_785_, lean_object* v_a_786_){
_start:
{
lean_object* v_res_787_; 
{
struct lean_results_1 _res = l_Lean_findSysroot(v_lean_785_);
v_res_787_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_787_, 0, _res.v0);
}
return v_res_787_;
}
}
lean_object* runtime_initialize_Init_System_IO(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Compare(uint8_t builtin);
lean_object* runtime_initialize_Init_Control_Do(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Name(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_Monadic(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_String_Length(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Util_Path(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_2007882598____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l_Lean_searchPathRef = lean_io_result_get_value(res);
lean_mark_persistent(l_Lean_searchPathRef);
lean_dec_ref(res);
res = l___private_Lean_Util_Path_0__Lean_initFn_00___x40_Lean_Util_Path_1261712593____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
l___private_Lean_Util_Path_0__Lean_oleanRootCacheRef = lean_io_result_get_value(res);
lean_mark_persistent(l___private_Lean_Util_Path_0__Lean_oleanRootCacheRef);
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Util_Path(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_System_IO(uint8_t builtin);
lean_object* initialize_Init_Data_String_Compare(uint8_t builtin);
lean_object* initialize_Init_Control_Do(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Name(uint8_t builtin);
lean_object* initialize_Init_Data_String_TakeDrop(uint8_t builtin);
lean_object* initialize_Init_Data_List_Monadic(uint8_t builtin);
lean_object* initialize_Init_Data_Option_BasicAux(uint8_t builtin);
lean_object* initialize_Init_Data_ToString_Macro(uint8_t builtin);
lean_object* initialize_Init_Data_String_Length(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Util_Path(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_System_IO(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Compare(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Control_Do(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Name(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_TakeDrop(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_Monadic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Option_BasicAux(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_ToString_Macro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_String_Length(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Util_Path(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Util_Path(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Util_Path(builtin);
}
#ifdef __cplusplus
}
#endif
