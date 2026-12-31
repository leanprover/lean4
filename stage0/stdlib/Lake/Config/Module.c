// Lean compiler output
// Module: Lake.Config.Module
// Imports: public import Lake.Config.LeanLib public import Lean.Compiler.Options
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
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
uint8_t lean_string_memcmp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_Slice_pos_x21(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Lean_modToFilePath(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
extern uint32_t l_System_FilePath_pathSeparator;
lean_object* lean_string_push(lean_object*, uint32_t);
size_t lean_usize_of_nat(lean_object*);
lean_object* lean_usize_to_nat(size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uswap(lean_object*, size_t, size_t);
uint8_t lean_usize_dec_le(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* lean_io_read_dir(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_IO_FS_DirEntry_path(lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lake_LeanLibConfig_isBuildableModule___redArg(lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_getPrefix(lean_object*);
lean_object* l_Lake_OrdHashSet_empty___redArg();
extern lean_object* l_Lean_KVMap_instValueBool;
lean_object* l_Lake_BuildType_leanOptions(uint8_t);
lean_object* l_Lean_LeanOptions_ofArray(lean_object*);
lean_object* l_Lean_LeanOptions_append(lean_object*, lean_object*);
lean_object* l_Lean_LeanOptions_appendArray(lean_object*, lean_object*);
lean_object* l_Lean_LeanOptions_toOptions(lean_object*);
extern lean_object* l_Lean_Compiler_compiler_postponeCompile;
lean_object* l_Lean_Option_get___redArg(lean_object*, lean_object*, lean_object*);
uint8_t l_Lake_instOrdBuildType_ord(uint8_t, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lake_Package_id_x3f(lean_object*);
lean_object* l_Lean_mkModuleInitializationStem(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lake_sharedLibExt;
lean_object* l_String_Slice_toString(lean_object*);
lean_object* l_System_FilePath_components(lean_object*);
lean_object* l_String_Slice_Pos_nextn(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t l_Lake_Backend_orPreferLeft(uint8_t, uint8_t);
lean_object* l_Lean_Name_getString_x21(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* l_Lake_BuildType_leanArgs___redArg();
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
uint8_t lean_internal_has_llvm_backend(lean_object*);
lean_object* l_Lake_BuildType_leancArgs(uint8_t);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lake_relPathFrom(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_keyName(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_keyName___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instToJsonModule___lam__0(lean_object*);
static const lean_closure_object l_Lake_instToJsonModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToJsonModule___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToJsonModule___closed__0 = (const lean_object*)&l_Lake_instToJsonModule___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToJsonModule = (const lean_object*)&l_Lake_instToJsonModule___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_instToStringModule___lam__0(lean_object*);
static const lean_closure_object l_Lake_instToStringModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instToStringModule___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instToStringModule___closed__0 = (const lean_object*)&l_Lake_instToStringModule___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instToStringModule = (const lean_object*)&l_Lake_instToStringModule___closed__0_value;
LEAN_EXPORT uint64_t l_Lake_instHashableModule___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lake_instHashableModule___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lake_instHashableModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instHashableModule___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instHashableModule___closed__0 = (const lean_object*)&l_Lake_instHashableModule___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instHashableModule = (const lean_object*)&l_Lake_instHashableModule___closed__0_value;
LEAN_EXPORT uint8_t l_Lake_instBEqModule___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_instBEqModule___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_instBEqModule___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instBEqModule___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_instBEqModule___closed__0 = (const lean_object*)&l_Lake_instBEqModule___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_instBEqModule = (const lean_object*)&l_Lake_instBEqModule___closed__0_value;
static lean_once_cell_t l_Lake_ModuleSet_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ModuleSet_empty___closed__0;
static lean_once_cell_t l_Lake_ModuleSet_empty___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_ModuleSet_empty___closed__1;
LEAN_EXPORT lean_object* l_Lake_ModuleSet_empty;
static lean_once_cell_t l_Lake_OrdModuleSet_empty___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_OrdModuleSet_empty___closed__0;
LEAN_EXPORT lean_object* l_Lake_OrdModuleSet_empty;
LEAN_EXPORT lean_object* l_Lake_ModuleMap_empty___redArg();
LEAN_EXPORT lean_object* l_Lake_ModuleMap_empty___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_ModuleMap_empty(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_findModule_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = ".lean"};
static const lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg___closed__0 = (const lean_object*)&l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___boxed(lean_object*, lean_object*);
static const lean_string_object l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0 = (const lean_object*)&l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1;
static lean_once_cell_t l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__2;
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_foldl___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_findModuleBySrc_x3f(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lean_lib"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 123, 8, 14, 20, 41, 164, 170)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Package_findModule_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Package_findModule_x3f___closed__0 = (const lean_object*)&l_Lake_Package_findModule_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_findModule_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_LeanLib_getModuleArray___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0___boxed(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_getModuleArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LeanLib_getModuleArray___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_getModuleArray___closed__0 = (const lean_object*)&l_Lake_LeanLib_getModuleArray___closed__0_value;
static const lean_array_object l_Lake_LeanLib_getModuleArray___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_LeanLib_getModuleArray___closed__1 = (const lean_object*)&l_Lake_LeanLib_getModuleArray___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lake_LeanLib_getModuleArray(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1(lean_object*, lean_object*, size_t, size_t, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_rootModules(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_pkg(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_pkg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_rootDir(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_fileName(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_fileName___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_filePath(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_filePath___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_srcPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_srcPath___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_relLeanFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanLibDir(lean_object*);
static const lean_string_object l_Lake_Module_oleanFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "olean"};
static const lean_object* l_Lake_Module_oleanFile___closed__0 = (const lean_object*)&l_Lake_Module_oleanFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_oleanFile(lean_object*);
static const lean_string_object l_Lake_Module_oleanServerFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "olean.server"};
static const lean_object* l_Lake_Module_oleanServerFile___closed__0 = (const lean_object*)&l_Lake_Module_oleanServerFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_oleanServerFile(lean_object*);
static const lean_string_object l_Lake_Module_oleanPrivateFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "olean.private"};
static const lean_object* l_Lake_Module_oleanPrivateFile___closed__0 = (const lean_object*)&l_Lake_Module_oleanPrivateFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_oleanPrivateFile(lean_object*);
static const lean_string_object l_Lake_Module_ileanFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ilean"};
static const lean_object* l_Lake_Module_ileanFile___closed__0 = (const lean_object*)&l_Lake_Module_ileanFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_ileanFile(lean_object*);
static const lean_string_object l_Lake_Module_irSigFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ir.sig"};
static const lean_object* l_Lake_Module_irSigFile___closed__0 = (const lean_object*)&l_Lake_Module_irSigFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_irSigFile(lean_object*);
static const lean_string_object l_Lake_Module_irFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ir"};
static const lean_object* l_Lake_Module_irFile___closed__0 = (const lean_object*)&l_Lake_Module_irFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_irFile(lean_object*);
static const lean_string_object l_Lake_Module_traceFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lake_Module_traceFile___closed__0 = (const lean_object*)&l_Lake_Module_traceFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_traceFile(lean_object*);
static const lean_string_object l_Lake_Module_irTraceFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "ir.trace"};
static const lean_object* l_Lake_Module_irTraceFile___closed__0 = (const lean_object*)&l_Lake_Module_irTraceFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_irTraceFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_irPath(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_irPath___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_irDir(lean_object*);
static const lean_string_object l_Lake_Module_setupFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "setup.json"};
static const lean_object* l_Lake_Module_setupFile___closed__0 = (const lean_object*)&l_Lake_Module_setupFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_setupFile(lean_object*);
static const lean_string_object l_Lake_Module_irSetupFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "irsetup.json"};
static const lean_object* l_Lake_Module_irSetupFile___closed__0 = (const lean_object*)&l_Lake_Module_irSetupFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_irSetupFile(lean_object*);
static const lean_string_object l_Lake_Module_cFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "c"};
static const lean_object* l_Lake_Module_cFile___closed__0 = (const lean_object*)&l_Lake_Module_cFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_cFile(lean_object*);
static const lean_string_object l_Lake_Module_coExportFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "c.o.export"};
static const lean_object* l_Lake_Module_coExportFile___closed__0 = (const lean_object*)&l_Lake_Module_coExportFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_coExportFile(lean_object*);
static const lean_string_object l_Lake_Module_coNoExportFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "c.o.noexport"};
static const lean_object* l_Lake_Module_coNoExportFile___closed__0 = (const lean_object*)&l_Lake_Module_coNoExportFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_coNoExportFile(lean_object*);
static const lean_string_object l_Lake_Module_bcFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "bc"};
static const lean_object* l_Lake_Module_bcFile___closed__0 = (const lean_object*)&l_Lake_Module_bcFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_bcFile(lean_object*);
static lean_once_cell_t l_Lake_Module_bcFile_x3f___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static uint8_t l_Lake_Module_bcFile_x3f___closed__0;
LEAN_EXPORT lean_object* l_Lake_Module_bcFile_x3f(lean_object*);
static const lean_string_object l_Lake_Module_bcoFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "bc.o"};
static const lean_object* l_Lake_Module_bcoFile___closed__0 = (const lean_object*)&l_Lake_Module_bcoFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_bcoFile(lean_object*);
static const lean_string_object l_Lake_Module_ltarFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "ltar"};
static const lean_object* l_Lake_Module_ltarFile___closed__0 = (const lean_object*)&l_Lake_Module_ltarFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_ltarFile(lean_object*);
static const lean_string_object l_Lake_Module_dynlibSuffix___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-1"};
static const lean_object* l_Lake_Module_dynlibSuffix___closed__0 = (const lean_object*)&l_Lake_Module_dynlibSuffix___closed__0_value;
LEAN_EXPORT const lean_object* l_Lake_Module_dynlibSuffix = (const lean_object*)&l_Lake_Module_dynlibSuffix___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_dynlibName(lean_object*);
static const lean_string_object l_Lake_Module_dynlibFile___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "."};
static const lean_object* l_Lake_Module_dynlibFile___closed__0 = (const lean_object*)&l_Lake_Module_dynlibFile___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_dynlibFile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_buildType(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_buildType___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_backend(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_backend___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_allowImportAll(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_allowImportAll___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_requiresModuleSystem(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_requiresModuleSystem___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_allowNonModules(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_allowNonModules___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_dynlibs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_plugins(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_postponeCompile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_postponeCompile___boxed(lean_object*);
static lean_once_cell_t l_Lake_Module_leanArgs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Module_leanArgs___closed__0;
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_weakLeanArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_weakLeancArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_linkArgs(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_weakLinkArgs(lean_object*);
static const lean_string_object l_Lake_Module_leanIncludeDir_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "include"};
static const lean_object* l_Lake_Module_leanIncludeDir_x3f___closed__0 = (const lean_object*)&l_Lake_Module_leanIncludeDir_x3f___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Module_leanIncludeDir_x3f(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompileImports(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompileImports___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompile(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompile___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets(lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Module_keyName(lean_object* v_self_1_){
_start:
{
lean_object* v_name_2_; 
v_name_2_ = lean_ctor_get(v_self_1_, 1);
lean_inc(v_name_2_);
return v_name_2_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_keyName___boxed(lean_object* v_self_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lake_Module_keyName(v_self_3_);
lean_dec_ref(v_self_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToJsonModule___lam__0(lean_object* v_x_5_){
_start:
{
lean_object* v_name_6_; uint8_t v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v_name_6_ = lean_ctor_get(v_x_5_, 1);
lean_inc(v_name_6_);
lean_dec_ref(v_x_5_);
v___x_7_ = 1;
v___x_8_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_6_, v___x_7_);
v___x_9_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_9_, 0, v___x_8_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* l_Lake_instToStringModule___lam__0(lean_object* v_x_12_){
_start:
{
lean_object* v_name_13_; uint8_t v___x_14_; lean_object* v___x_15_; 
v_name_13_ = lean_ctor_get(v_x_12_, 1);
lean_inc(v_name_13_);
lean_dec_ref(v_x_12_);
v___x_14_ = 1;
v___x_15_ = l_Lean_Name_toString(v_name_13_, v___x_14_);
return v___x_15_;
}
}
LEAN_EXPORT uint64_t l_Lake_instHashableModule___lam__0(lean_object* v_m_18_){
_start:
{
lean_object* v_name_19_; 
v_name_19_ = lean_ctor_get(v_m_18_, 1);
if (lean_obj_tag(v_name_19_) == 0)
{
uint64_t v___x_20_; 
v___x_20_ = 1723ULL;
return v___x_20_;
}
else
{
uint64_t v_hash_21_; 
v_hash_21_ = lean_ctor_get_uint64(v_name_19_, sizeof(void*)*2);
return v_hash_21_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_instHashableModule___lam__0___boxed(lean_object* v_m_22_){
_start:
{
uint64_t v_res_23_; lean_object* v_r_24_; 
v_res_23_ = l_Lake_instHashableModule___lam__0(v_m_22_);
lean_dec_ref(v_m_22_);
v_r_24_ = lean_box_uint64(v_res_23_);
return v_r_24_;
}
}
LEAN_EXPORT uint8_t l_Lake_instBEqModule___lam__0(lean_object* v_m_27_, lean_object* v_n_28_){
_start:
{
lean_object* v_name_29_; lean_object* v_name_30_; uint8_t v___x_31_; 
v_name_29_ = lean_ctor_get(v_m_27_, 1);
v_name_30_ = lean_ctor_get(v_n_28_, 1);
v___x_31_ = lean_name_eq(v_name_29_, v_name_30_);
return v___x_31_;
}
}
LEAN_EXPORT lean_object* l_Lake_instBEqModule___lam__0___boxed(lean_object* v_m_32_, lean_object* v_n_33_){
_start:
{
uint8_t v_res_34_; lean_object* v_r_35_; 
v_res_34_ = l_Lake_instBEqModule___lam__0(v_m_32_, v_n_33_);
lean_dec_ref(v_n_33_);
lean_dec_ref(v_m_32_);
v_r_35_ = lean_box(v_res_34_);
return v_r_35_;
}
}
static lean_object* _init_l_Lake_ModuleSet_empty___closed__0(void){
_start:
{
lean_object* v___x_38_; lean_object* v___x_39_; lean_object* v___x_40_; 
v___x_38_ = lean_box(0);
v___x_39_ = lean_unsigned_to_nat(16u);
v___x_40_ = lean_mk_array(v___x_39_, v___x_38_);
return v___x_40_;
}
}
static lean_object* _init_l_Lake_ModuleSet_empty___closed__1(void){
_start:
{
lean_object* v___x_41_; lean_object* v___x_42_; lean_object* v___x_43_; 
v___x_41_ = lean_obj_once(&l_Lake_ModuleSet_empty___closed__0, &l_Lake_ModuleSet_empty___closed__0_once, _init_l_Lake_ModuleSet_empty___closed__0);
v___x_42_ = lean_unsigned_to_nat(0u);
v___x_43_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_43_, 0, v___x_42_);
lean_ctor_set(v___x_43_, 1, v___x_41_);
return v___x_43_;
}
}
static lean_object* _init_l_Lake_ModuleSet_empty(void){
_start:
{
lean_object* v___x_44_; 
v___x_44_ = lean_obj_once(&l_Lake_ModuleSet_empty___closed__1, &l_Lake_ModuleSet_empty___closed__1_once, _init_l_Lake_ModuleSet_empty___closed__1);
return v___x_44_;
}
}
static lean_object* _init_l_Lake_OrdModuleSet_empty___closed__0(void){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l_Lake_OrdHashSet_empty___redArg();
return v___x_45_;
}
}
static lean_object* _init_l_Lake_OrdModuleSet_empty(void){
_start:
{
lean_object* v___x_46_; 
v___x_46_ = lean_obj_once(&l_Lake_OrdModuleSet_empty___closed__0, &l_Lake_OrdModuleSet_empty___closed__0_once, _init_l_Lake_OrdModuleSet_empty___closed__0);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleMap_empty___redArg(){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = lean_box(1);
return v___x_48_;
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleMap_empty___redArg___boxed(lean_object* v___dummy_49_){
_start:
{
lean_object* v_res_50_; 
v_res_50_ = l_Lake_ModuleMap_empty___redArg();
return v_res_50_;
}
}
LEAN_EXPORT lean_object* l_Lake_ModuleMap_empty(lean_object* v_00_u03b1_51_){
_start:
{
lean_object* v___x_52_; 
v___x_52_ = lean_box(1);
return v___x_52_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_findModule_x3f(lean_object* v_mod_53_, lean_object* v_self_54_){
_start:
{
lean_object* v_config_55_; uint8_t v___x_56_; 
v_config_55_ = lean_ctor_get(v_self_54_, 2);
v___x_56_ = l_Lake_LeanLibConfig_isBuildableModule___redArg(v_mod_53_, v_config_55_);
if (v___x_56_ == 0)
{
lean_object* v___x_57_; 
lean_dec_ref(v_self_54_);
lean_dec(v_mod_53_);
v___x_57_ = lean_box(0);
return v___x_57_;
}
else
{
lean_object* v___x_58_; lean_object* v___x_59_; 
v___x_58_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_58_, 0, v_self_54_);
lean_ctor_set(v___x_58_, 1, v_mod_53_);
v___x_59_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
return v___x_59_;
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg(lean_object* v___x_60_, lean_object* v_s_61_){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; uint8_t v___x_64_; 
v___x_62_ = lean_string_utf8_byte_size(v_s_61_);
v___x_63_ = lean_string_utf8_byte_size(v___x_60_);
v___x_64_ = lean_nat_dec_le(v___x_63_, v___x_62_);
if (v___x_64_ == 0)
{
lean_object* v___x_65_; 
lean_dec_ref(v_s_61_);
v___x_65_ = lean_box(0);
return v___x_65_;
}
else
{
lean_object* v___x_66_; uint8_t v___x_67_; 
v___x_66_ = lean_unsigned_to_nat(0u);
v___x_67_ = lean_string_memcmp(v_s_61_, v___x_60_, v___x_66_, v___x_66_, v___x_63_);
if (v___x_67_ == 0)
{
lean_object* v___x_68_; 
lean_dec_ref(v_s_61_);
v___x_68_ = lean_box(0);
return v___x_68_;
}
else
{
lean_object* v___x_69_; lean_object* v___x_70_; lean_object* v___x_71_; lean_object* v___x_72_; 
lean_inc_ref(v_s_61_);
v___x_69_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_69_, 0, v_s_61_);
lean_ctor_set(v___x_69_, 1, v___x_66_);
lean_ctor_set(v___x_69_, 2, v___x_62_);
v___x_70_ = l_String_Slice_pos_x21(v___x_69_, v___x_63_);
lean_dec_ref_known(v___x_69_, 3);
v___x_71_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_71_, 0, v_s_61_);
lean_ctor_set(v___x_71_, 1, v___x_70_);
lean_ctor_set(v___x_71_, 2, v___x_62_);
v___x_72_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_72_, 0, v___x_71_);
return v___x_72_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg___boxed(lean_object* v___x_73_, lean_object* v_s_74_){
_start:
{
lean_object* v_res_75_; 
v_res_75_ = l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg(v___x_73_, v_s_74_);
lean_dec_ref(v___x_73_);
return v_res_75_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1(lean_object* v___x_76_, lean_object* v_s_77_, lean_object* v_pat_78_){
_start:
{
lean_object* v___x_79_; 
v___x_79_ = l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg(v___x_76_, v_s_77_);
return v___x_79_;
}
}
LEAN_EXPORT lean_object* l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___boxed(lean_object* v___x_80_, lean_object* v_s_81_, lean_object* v_pat_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1(v___x_80_, v_s_81_, v_pat_82_);
lean_dec_ref(v_pat_82_);
lean_dec_ref(v___x_80_);
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg(lean_object* v_s_85_){
_start:
{
lean_object* v___x_86_; lean_object* v___x_87_; uint8_t v___x_88_; 
v___x_86_ = lean_string_utf8_byte_size(v_s_85_);
v___x_87_ = lean_unsigned_to_nat(5u);
v___x_88_ = lean_nat_dec_le(v___x_87_, v___x_86_);
if (v___x_88_ == 0)
{
lean_object* v___x_89_; 
lean_dec_ref(v_s_85_);
v___x_89_ = lean_box(0);
return v___x_89_;
}
else
{
lean_object* v___x_90_; lean_object* v___x_91_; lean_object* v___x_92_; uint8_t v___x_93_; 
v___x_90_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg___closed__0));
v___x_91_ = lean_unsigned_to_nat(0u);
v___x_92_ = lean_nat_sub(v___x_86_, v___x_87_);
v___x_93_ = lean_string_memcmp(v_s_85_, v___x_90_, v___x_92_, v___x_91_, v___x_87_);
if (v___x_93_ == 0)
{
lean_object* v___x_94_; 
lean_dec(v___x_92_);
lean_dec_ref(v_s_85_);
v___x_94_ = lean_box(0);
return v___x_94_;
}
else
{
lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
lean_inc_ref(v_s_85_);
v___x_95_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_95_, 0, v_s_85_);
lean_ctor_set(v___x_95_, 1, v___x_91_);
lean_ctor_set(v___x_95_, 2, v___x_86_);
v___x_96_ = l_String_Slice_pos_x21(v___x_95_, v___x_92_);
lean_dec(v___x_92_);
lean_dec_ref_known(v___x_95_, 3);
v___x_97_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_97_, 0, v_s_85_);
lean_ctor_set(v___x_97_, 1, v___x_91_);
lean_ctor_set(v___x_97_, 2, v___x_96_);
v___x_98_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_98_, 0, v___x_97_);
return v___x_98_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2(lean_object* v_s_99_, lean_object* v_pat_100_){
_start:
{
lean_object* v___x_101_; 
v___x_101_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg(v_s_99_);
return v___x_101_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___boxed(lean_object* v_s_102_, lean_object* v_pat_103_){
_start:
{
lean_object* v_res_104_; 
v_res_104_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2(v_s_102_, v_pat_103_);
lean_dec_ref(v_pat_103_);
return v_res_104_;
}
}
static lean_object* _init_l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1(void){
_start:
{
uint32_t v___x_106_; lean_object* v___x_107_; lean_object* v___x_108_; 
v___x_106_ = l_System_FilePath_pathSeparator;
v___x_107_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_108_ = lean_string_push(v___x_107_, v___x_106_);
return v___x_108_;
}
}
static lean_object* _init_l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__2(void){
_start:
{
lean_object* v___x_109_; lean_object* v___x_110_; 
v___x_109_ = lean_obj_once(&l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1, &l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1_once, _init_l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1);
v___x_110_ = lean_string_utf8_byte_size(v___x_109_);
return v___x_110_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg(lean_object* v_s_111_){
_start:
{
lean_object* v___x_112_; lean_object* v___x_113_; lean_object* v___x_114_; uint8_t v___x_115_; 
v___x_112_ = lean_obj_once(&l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1, &l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1_once, _init_l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__1);
v___x_113_ = lean_string_utf8_byte_size(v_s_111_);
v___x_114_ = lean_obj_once(&l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__2, &l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__2_once, _init_l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__2);
v___x_115_ = lean_nat_dec_le(v___x_114_, v___x_113_);
if (v___x_115_ == 0)
{
lean_object* v___x_116_; 
lean_dec_ref(v_s_111_);
v___x_116_ = lean_box(0);
return v___x_116_;
}
else
{
lean_object* v___x_117_; lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_117_ = lean_unsigned_to_nat(0u);
v___x_118_ = lean_nat_sub(v___x_113_, v___x_114_);
v___x_119_ = lean_string_memcmp(v_s_111_, v___x_112_, v___x_118_, v___x_117_, v___x_114_);
if (v___x_119_ == 0)
{
lean_object* v___x_120_; 
lean_dec(v___x_118_);
lean_dec_ref(v_s_111_);
v___x_120_ = lean_box(0);
return v___x_120_;
}
else
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
lean_inc_ref(v_s_111_);
v___x_121_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_121_, 0, v_s_111_);
lean_ctor_set(v___x_121_, 1, v___x_117_);
lean_ctor_set(v___x_121_, 2, v___x_113_);
v___x_122_ = l_String_Slice_pos_x21(v___x_121_, v___x_118_);
lean_dec(v___x_118_);
lean_dec_ref_known(v___x_121_, 3);
v___x_123_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_123_, 0, v_s_111_);
lean_ctor_set(v___x_123_, 1, v___x_117_);
lean_ctor_set(v___x_123_, 2, v___x_122_);
v___x_124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_124_, 0, v___x_123_);
return v___x_124_;
}
}
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3(lean_object* v_s_125_, lean_object* v_pat_126_){
_start:
{
lean_object* v___x_127_; 
v___x_127_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg(v_s_125_);
return v___x_127_;
}
}
LEAN_EXPORT lean_object* l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___boxed(lean_object* v_s_128_, lean_object* v_pat_129_){
_start:
{
lean_object* v_res_130_; 
v_res_130_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3(v_s_128_, v_pat_129_);
lean_dec_ref(v_pat_129_);
return v_res_130_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__0(lean_object* v_x_131_, lean_object* v_x_132_){
_start:
{
if (!lean_is_scalar(v_x_132_))
{
lean_object* v_head_133_; lean_object* v_tail_134_; lean_object* v___x_135_; 
v_head_133_ = lean_ctor_get(v_x_132_, 0);
lean_inc(v_head_133_);
v_tail_134_ = lean_ctor_get(v_x_132_, 1);
lean_inc(v_tail_134_);
lean_dec_ref_known(v_x_132_, 2);
v___x_135_ = l_Lean_Name_str___override(v_x_131_, v_head_133_);
v_x_131_ = v___x_135_;
v_x_132_ = v_tail_134_;
goto _start;
}
else
{
return v_x_131_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_findModuleBySrc_x3f(lean_object* v_path_137_, lean_object* v_self_138_){
_start:
{
lean_object* v_val_140_; lean_object* v_pkg_146_; lean_object* v_config_147_; lean_object* v_config_148_; lean_object* v_dir_149_; lean_object* v_srcDir_150_; lean_object* v_srcDir_151_; lean_object* v___x_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; 
v_pkg_146_ = lean_ctor_get(v_self_138_, 0);
v_config_147_ = lean_ctor_get(v_pkg_146_, 6);
v_config_148_ = lean_ctor_get(v_self_138_, 2);
v_dir_149_ = lean_ctor_get(v_pkg_146_, 4);
v_srcDir_150_ = lean_ctor_get(v_config_147_, 4);
v_srcDir_151_ = lean_ctor_get(v_config_148_, 1);
lean_inc_ref(v_srcDir_150_);
v___x_152_ = l_System_FilePath_normalize(v_srcDir_150_);
lean_inc_ref(v_dir_149_);
v___x_153_ = l_Lake_joinRelative(v_dir_149_, v___x_152_);
lean_inc_ref(v_srcDir_151_);
v___x_154_ = l_System_FilePath_normalize(v_srcDir_151_);
v___x_155_ = l_Lake_joinRelative(v___x_153_, v___x_154_);
v___x_156_ = l_String_dropPrefix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__1___redArg(v___x_155_, v_path_137_);
lean_dec_ref(v___x_155_);
if (!lean_is_scalar(v___x_156_))
{
lean_object* v_val_158_; lean_object* v_str_159_; lean_object* v_startInclusive_160_; lean_object* v_endExclusive_161_; lean_object* v___x_162_; lean_object* v___x_163_; lean_object* v___x_164_; lean_object* v___x_166_; uint8_t v_isShared_167_; uint8_t v_isSharedCheck_178_; 
v_val_158_ = lean_ctor_get(v___x_156_, 0);
lean_inc(v_val_158_);
lean_dec_ref_known(v___x_156_, 1);
v_str_159_ = lean_ctor_get(v_val_158_, 0);
lean_inc_ref(v_str_159_);
v_startInclusive_160_ = lean_ctor_get(v_val_158_, 1);
lean_inc(v_startInclusive_160_);
v_endExclusive_161_ = lean_ctor_get(v_val_158_, 2);
lean_inc(v_endExclusive_161_);
v___x_162_ = lean_unsigned_to_nat(1u);
v___x_163_ = lean_unsigned_to_nat(0u);
v___x_164_ = l_String_Slice_Pos_nextn(v_val_158_, v___x_163_, v___x_162_);
v_isSharedCheck_178_ = !lean_is_exclusive(v_val_158_);
if (v_isSharedCheck_178_ == 0)
{
lean_object* v_unused_179_; lean_object* v_unused_180_; lean_object* v_unused_181_; 
v_unused_179_ = lean_ctor_get(v_val_158_, 2);
lean_dec(v_unused_179_);
v_unused_180_ = lean_ctor_get(v_val_158_, 1);
lean_dec(v_unused_180_);
v_unused_181_ = lean_ctor_get(v_val_158_, 0);
lean_dec(v_unused_181_);
v___x_166_ = v_val_158_;
v_isShared_167_ = v_isSharedCheck_178_;
goto v_resetjp_165_;
}
else
{
lean_dec(v_val_158_);
v___x_166_ = lean_box(0);
v_isShared_167_ = v_isSharedCheck_178_;
goto v_resetjp_165_;
}
v_resetjp_165_:
{
lean_object* v___x_168_; lean_object* v___x_170_; 
v___x_168_ = lean_nat_add(v_startInclusive_160_, v___x_164_);
lean_dec(v___x_164_);
lean_dec(v_startInclusive_160_);
if (v_isShared_167_ == 0)
{
lean_ctor_set(v___x_166_, 1, v___x_168_);
v___x_170_ = v___x_166_;
goto v_reusejp_169_;
}
else
{
lean_object* v_reuseFailAlloc_177_; 
v_reuseFailAlloc_177_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_177_, 0, v_str_159_);
lean_ctor_set(v_reuseFailAlloc_177_, 1, v___x_168_);
lean_ctor_set(v_reuseFailAlloc_177_, 2, v_endExclusive_161_);
v___x_170_ = v_reuseFailAlloc_177_;
goto v_reusejp_169_;
}
v_reusejp_169_:
{
lean_object* v___x_171_; lean_object* v___x_172_; 
v___x_171_ = l_String_Slice_toString(v___x_170_);
lean_dec_ref(v___x_170_);
lean_inc_ref(v___x_171_);
v___x_172_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__2___redArg(v___x_171_);
if (!lean_is_scalar(v___x_172_))
{
lean_object* v_val_176_; 
lean_dec_ref(v___x_171_);
v_val_176_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_val_176_);
lean_dec_ref_known(v___x_172_, 1);
v_val_140_ = v_val_176_;
goto v___jp_139_;
}
else
{
lean_object* v___x_173_; 
v___x_173_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg(v___x_171_);
if (!lean_is_scalar(v___x_173_))
{
lean_object* v_val_175_; 
v_val_175_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_val_175_);
lean_dec_ref_known(v___x_173_, 1);
v_val_140_ = v_val_175_;
goto v___jp_139_;
}
else
{
lean_object* v___x_174_; 
lean_dec_ref(v_self_138_);
v___x_174_ = lean_box(0);
return v___x_174_;
}
}
}
}
}
else
{
lean_object* v___x_157_; 
lean_dec_ref(v_self_138_);
v___x_157_ = lean_box(0);
return v___x_157_;
}
v___jp_139_:
{
lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; 
v___x_141_ = lean_box(0);
v___x_142_ = l_String_Slice_toString(v_val_140_);
lean_dec_ref(v_val_140_);
v___x_143_ = l_System_FilePath_components(v___x_142_);
v___x_144_ = l_List_foldl___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__0(v___x_141_, v___x_143_);
v___x_145_ = l_Lake_LeanLib_findModule_x3f(v___x_144_, v_self_138_);
return v___x_145_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1(lean_object* v_self_185_, lean_object* v_as_186_, size_t v_i_187_, size_t v_stop_188_, lean_object* v_b_189_){
_start:
{
lean_object* v___y_191_; uint8_t v___x_195_; 
v___x_195_ = lean_usize_dec_eq(v_i_187_, v_stop_188_);
if (v___x_195_ == 0)
{
lean_object* v_toConfigDecl_196_; lean_object* v_name_197_; lean_object* v_kind_198_; lean_object* v_config_199_; lean_object* v___x_200_; uint8_t v___x_201_; 
v_toConfigDecl_196_ = lean_array_uget_borrowed(v_as_186_, v_i_187_);
v_name_197_ = lean_ctor_get(v_toConfigDecl_196_, 1);
v_kind_198_ = lean_ctor_get(v_toConfigDecl_196_, 2);
v_config_199_ = lean_ctor_get(v_toConfigDecl_196_, 3);
v___x_200_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___closed__1));
v___x_201_ = lean_name_eq(v_kind_198_, v___x_200_);
if (v___x_201_ == 0)
{
v___y_191_ = v_b_189_;
goto v___jp_190_;
}
else
{
lean_object* v___x_202_; lean_object* v___x_203_; 
lean_inc(v_config_199_);
lean_inc(v_name_197_);
lean_inc_ref(v_self_185_);
v___x_202_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_202_, 0, v_self_185_);
lean_ctor_set(v___x_202_, 1, v_name_197_);
lean_ctor_set(v___x_202_, 2, v_config_199_);
v___x_203_ = lean_array_push(v_b_189_, v___x_202_);
v___y_191_ = v___x_203_;
goto v___jp_190_;
}
}
else
{
lean_dec_ref(v_self_185_);
return v_b_189_;
}
v___jp_190_:
{
size_t v___x_192_; size_t v___x_193_; 
v___x_192_ = ((size_t)1ULL);
v___x_193_ = lean_usize_add(v_i_187_, v___x_192_);
v_i_187_ = v___x_193_;
v_b_189_ = v___y_191_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1___boxed(lean_object* v_self_204_, lean_object* v_as_205_, lean_object* v_i_206_, lean_object* v_stop_207_, lean_object* v_b_208_){
_start:
{
size_t v_i_boxed_209_; size_t v_stop_boxed_210_; lean_object* v_res_211_; 
v_i_boxed_209_ = lean_unbox_usize(v_i_206_);
lean_dec(v_i_206_);
v_stop_boxed_210_ = lean_unbox_usize(v_stop_207_);
lean_dec(v_stop_207_);
v_res_211_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1(v_self_204_, v_as_205_, v_i_boxed_209_, v_stop_boxed_210_, v_b_208_);
lean_dec_ref(v_as_205_);
return v_res_211_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg(lean_object* v_mod_212_, lean_object* v_as_213_, lean_object* v_i_214_){
_start:
{
lean_object* v_zero_215_; uint8_t v_isZero_216_; 
v_zero_215_ = lean_unsigned_to_nat(0u);
v_isZero_216_ = lean_nat_dec_eq(v_i_214_, v_zero_215_);
if (v_isZero_216_ == 1)
{
lean_object* v___x_217_; 
lean_dec(v_i_214_);
lean_dec(v_mod_212_);
v___x_217_ = lean_box(0);
return v___x_217_;
}
else
{
lean_object* v_one_218_; lean_object* v_n_219_; lean_object* v___x_220_; lean_object* v___x_221_; 
v_one_218_ = lean_unsigned_to_nat(1u);
v_n_219_ = lean_nat_sub(v_i_214_, v_one_218_);
lean_dec(v_i_214_);
v___x_220_ = lean_array_fget_borrowed(v_as_213_, v_n_219_);
lean_inc(v___x_220_);
lean_inc(v_mod_212_);
v___x_221_ = l_Lake_LeanLib_findModule_x3f(v_mod_212_, v___x_220_);
if (!lean_is_scalar(v___x_221_))
{
lean_dec(v_n_219_);
lean_dec(v_mod_212_);
return v___x_221_;
}
else
{
v_i_214_ = v_n_219_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg___boxed(lean_object* v_mod_223_, lean_object* v_as_224_, lean_object* v_i_225_){
_start:
{
lean_object* v_res_226_; 
v_res_226_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg(v_mod_223_, v_as_224_, v_i_225_);
lean_dec_ref(v_as_224_);
return v_res_226_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_findModule_x3f(lean_object* v_mod_229_, lean_object* v_self_230_){
_start:
{
lean_object* v___y_232_; lean_object* v_targetDecls_235_; lean_object* v___x_236_; lean_object* v___x_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v_targetDecls_235_ = lean_ctor_get(v_self_230_, 15);
lean_inc_ref(v_targetDecls_235_);
v___x_236_ = lean_unsigned_to_nat(0u);
v___x_237_ = ((lean_object*)(l_Lake_Package_findModule_x3f___closed__0));
v___x_238_ = lean_array_get_size(v_targetDecls_235_);
v___x_239_ = lean_nat_dec_lt(v___x_236_, v___x_238_);
if (v___x_239_ == 0)
{
lean_dec_ref(v_targetDecls_235_);
lean_dec_ref(v_self_230_);
v___y_232_ = v___x_237_;
goto v___jp_231_;
}
else
{
size_t v___x_240_; size_t v___x_241_; lean_object* v___x_242_; 
v___x_240_ = ((size_t)0ULL);
v___x_241_ = lean_usize_of_nat(v___x_238_);
v___x_242_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_Package_findModule_x3f_spec__1(v_self_230_, v_targetDecls_235_, v___x_240_, v___x_241_, v___x_237_);
lean_dec_ref(v_targetDecls_235_);
v___y_232_ = v___x_242_;
goto v___jp_231_;
}
v___jp_231_:
{
lean_object* v___x_233_; lean_object* v___x_234_; 
v___x_233_ = lean_array_get_size(v___y_232_);
v___x_234_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg(v_mod_229_, v___y_232_, v___x_233_);
lean_dec_ref(v___y_232_);
return v___x_234_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0(lean_object* v_mod_243_, lean_object* v_as_244_, lean_object* v_i_245_, lean_object* v_a_246_){
_start:
{
lean_object* v___x_247_; 
v___x_247_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___redArg(v_mod_243_, v_as_244_, v_i_245_);
return v___x_247_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0___boxed(lean_object* v_mod_248_, lean_object* v_as_249_, lean_object* v_i_250_, lean_object* v_a_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l___private_Init_Data_Array_Basic_0__Array_findSomeRevM_x3f_find___at___00Lake_Package_findModule_x3f_spec__0(v_mod_248_, v_as_249_, v_i_250_, v_a_251_);
lean_dec_ref(v_as_249_);
return v_res_252_;
}
}
LEAN_EXPORT uint8_t l_Lake_LeanLib_getModuleArray___lam__0(lean_object* v_x1_253_, lean_object* v_x2_254_){
_start:
{
lean_object* v_name_255_; lean_object* v_name_256_; uint8_t v___x_257_; 
v_name_255_ = lean_ctor_get(v_x1_253_, 1);
v_name_256_ = lean_ctor_get(v_x2_254_, 1);
v___x_257_ = l_Lean_Name_lt(v_name_255_, v_name_256_);
return v___x_257_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray___lam__0___boxed(lean_object* v_x1_258_, lean_object* v_x2_259_){
_start:
{
uint8_t v_res_260_; lean_object* v_r_261_; 
v_res_260_ = l_Lake_LeanLib_getModuleArray___lam__0(v_x1_258_, v_x2_259_);
lean_dec_ref(v_x2_259_);
lean_dec_ref(v_x1_258_);
v_r_261_ = lean_box(v_res_260_);
return v_r_261_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(lean_object* v_x_262_, lean_object* v_x_263_){
_start:
{
if (!lean_is_scalar(v_x_262_))
{
if (!lean_is_scalar(v_x_263_))
{
lean_object* v_val_267_; lean_object* v_val_268_; uint8_t v___x_269_; 
v_val_267_ = lean_ctor_get(v_x_262_, 0);
v_val_268_ = lean_ctor_get(v_x_263_, 0);
v___x_269_ = lean_string_dec_eq(v_val_267_, v_val_268_);
return v___x_269_;
}
else
{
uint8_t v___x_266_; 
v___x_266_ = 0;
return v___x_266_;
}
}
else
{
if (!lean_is_scalar(v_x_263_))
{
uint8_t v___x_265_; 
v___x_265_ = 0;
return v___x_265_;
}
else
{
uint8_t v___x_264_; 
v___x_264_ = 1;
return v___x_264_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0___boxed(lean_object* v_x_270_, lean_object* v_x_271_){
_start:
{
uint8_t v_res_272_; lean_object* v_r_273_; 
v_res_272_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(v_x_270_, v_x_271_);
lean_dec(v_x_271_);
lean_dec(v_x_270_);
v_r_273_ = lean_box(v_res_272_);
return v_r_273_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(lean_object* v___x_274_, lean_object* v_f_275_, lean_object* v_x_276_, lean_object* v___y_277_){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = l_Lean_Name_append(v___x_274_, v_x_276_);
v___x_280_ = lean_apply_3(v_f_275_, v___x_279_, v___y_277_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_280_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_280_);
lean_dec_ref(v___x_280_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed(lean_object* v___x_281_, lean_object* v_f_282_, lean_object* v_x_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
lean_object* v_res_286_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(v___x_281_, v_f_282_, v_x_283_, v___y_284_);
v_res_286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_286_, 0, _res.v0);
}
return v_res_286_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(lean_object* v_f_290_, lean_object* v_as_291_, size_t v_sz_292_, size_t v_i_293_, lean_object* v_b_294_, lean_object* v___y_295_){
_start:
{
lean_object* v_a_298_; lean_object* v_snd_299_; uint8_t v___x_304_; 
v___x_304_ = lean_usize_dec_lt(v_i_293_, v_sz_292_);
if (v___x_304_ == 0)
{
lean_object* v___x_305_; uint8_t v_tag_306_; 
lean_dec_ref(v_f_290_);
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v_b_294_);
lean_ctor_set(v___x_305_, 1, v___y_295_);
v_tag_306_ = 0;
struct lean_results_1 _res = {v___x_305_, v_tag_306_};
return _res;
}
else
{
lean_object* v___x_307_; lean_object* v_a_308_; lean_object* v___x_309_; uint8_t v___x_310_; 
v___x_307_ = lean_box(0);
v_a_308_ = lean_array_uget_borrowed(v_as_291_, v_i_293_);
lean_inc(v_a_308_);
v___x_309_ = l_IO_FS_DirEntry_path(v_a_308_);
v___x_310_ = l_System_FilePath_isDir(v___x_309_);
if (v___x_310_ == 0)
{
lean_object* v___x_311_; lean_object* v___x_312_; uint8_t v___x_313_; 
v___x_311_ = l_System_FilePath_extension(v___x_309_);
v___x_312_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1));
v___x_313_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(v___x_311_, v___x_312_);
lean_dec(v___x_311_);
if (v___x_313_ == 0)
{
v_a_298_ = v___x_307_;
v_snd_299_ = v___y_295_;
goto v___jp_297_;
}
else
{
lean_object* v_fileName_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; 
v_fileName_314_ = lean_ctor_get(v_a_308_, 1);
v___x_315_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
lean_inc_ref(v_fileName_314_);
v___x_316_ = l_System_FilePath_withExtension(v_fileName_314_, v___x_315_);
v___x_317_ = lean_box(0);
v___x_318_ = l_Lean_Name_str___override(v___x_317_, v___x_316_);
lean_inc_ref(v_f_290_);
v___x_319_ = lean_apply_3(v_f_290_, v___x_318_, v___y_295_, lean_box(0));
if (lean_ptr_tag(v___x_319_) == 0)
{
lean_object* v_a_320_; lean_object* v_snd_321_; 
v_a_320_ = lean_ctor_get(v___x_319_, 0);
lean_inc(v_a_320_);
lean_dec_ref_known(v___x_319_, 1);
v_snd_321_ = lean_ctor_get(v_a_320_, 1);
lean_inc(v_snd_321_);
lean_dec(v_a_320_);
v_a_298_ = v___x_307_;
v_snd_299_ = v_snd_321_;
goto v___jp_297_;
}
else
{
lean_dec_ref(v_f_290_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_319_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_319_);
lean_dec_ref(v___x_319_);
return _res;
}
}
}
else
{
lean_object* v_fileName_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___f_325_; lean_object* v___y_326_; uint8_t v___y_327_; 
v_fileName_322_ = lean_ctor_get(v_a_308_, 1);
v___x_323_ = lean_box(0);
lean_inc_ref(v_fileName_322_);
v___x_324_ = l_Lean_Name_str___override(v___x_323_, v_fileName_322_);
lean_inc_ref(v_f_290_);
v___f_325_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed), 5, 2);
lean_closure_set(v___f_325_, 0, v___x_324_);
lean_closure_set(v___f_325_, 1, v_f_290_);
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_309_, v___f_325_, v___y_295_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
lean_dec_ref(v___x_309_);
if (v___y_327_ == 0)
{
lean_object* v_snd_328_; 
v_snd_328_ = lean_ctor_get(v___y_326_, 1);
lean_inc(v_snd_328_);
lean_dec(v___y_326_);
v_a_298_ = v___x_307_;
v_snd_299_ = v_snd_328_;
goto v___jp_297_;
}
else
{
lean_dec_ref(v_f_290_);
struct lean_results_1 _res = {v___y_326_, v___y_327_};
return _res;
}
}
}
v___jp_297_:
{
size_t v___x_300_; size_t v___x_301_; 
v___x_300_ = ((size_t)1ULL);
v___x_301_ = lean_usize_add(v_i_293_, v___x_300_);
v_i_293_ = v___x_301_;
v_b_294_ = v_a_298_;
v___y_295_ = v_snd_299_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(lean_object* v_dir_329_, lean_object* v_f_330_, lean_object* v___y_331_){
_start:
{
lean_object* v___x_333_; 
v___x_333_ = lean_io_read_dir(v_dir_329_);
if (lean_ptr_tag(v___x_333_) == 0)
{
lean_object* v_a_334_; lean_object* v___x_335_; size_t v_sz_336_; size_t v___x_337_; lean_object* v___y_338_; uint8_t v___y_339_; 
v_a_334_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_a_334_);
lean_dec_ref_known(v___x_333_, 1);
v___x_335_ = lean_box(0);
v_sz_336_ = lean_array_size(v_a_334_);
v___x_337_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(v_f_330_, v_a_334_, v_sz_336_, v___x_337_, v___x_335_, v___y_331_);
v___y_338_ = _res.v0;
v___y_339_ = _res.v1;
}
lean_dec(v_a_334_);
if (v___y_339_ == 0)
{
lean_object* v_snd_340_; lean_object* v___x_342_; uint8_t v_isShared_343_; uint8_t v_isSharedCheck_348_; 
v_snd_340_ = lean_ctor_get(v___y_338_, 1);
v_isSharedCheck_348_ = !lean_is_exclusive(v___y_338_);
if (v_isSharedCheck_348_ == 0)
{
lean_object* v_unused_349_; 
v_unused_349_ = lean_ctor_get(v___y_338_, 0);
lean_dec(v_unused_349_);
v___x_342_ = v___y_338_;
v_isShared_343_ = v_isSharedCheck_348_;
goto v_resetjp_341_;
}
else
{
lean_inc(v_snd_340_);
lean_dec(v___y_338_);
v___x_342_ = lean_box(0);
v_isShared_343_ = v_isSharedCheck_348_;
goto v_resetjp_341_;
}
v_resetjp_341_:
{
lean_object* v___x_345_; 
if (v_isShared_343_ == 0)
{
lean_ctor_set(v___x_342_, 0, v___x_335_);
v___x_345_ = v___x_342_;
goto v_reusejp_344_;
}
else
{
lean_object* v_reuseFailAlloc_347_; 
v_reuseFailAlloc_347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_347_, 0, v___x_335_);
lean_ctor_set(v_reuseFailAlloc_347_, 1, v_snd_340_);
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
}
else
{
struct lean_results_1 _res = {v___y_338_, v___y_339_};
return _res;
}
}
else
{
lean_object* v_a_350_; uint8_t v_tag_351_; 
lean_dec_ref(v___y_331_);
lean_dec_ref(v_f_330_);
v_a_350_ = lean_ctor_get(v___x_333_, 0);
lean_inc(v_a_350_);
lean_dec_ref_known(v___x_333_, 1);
v_tag_351_ = 1;
struct lean_results_1 _res = {v_a_350_, v_tag_351_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0___boxed(lean_object* v_dir_352_, lean_object* v_f_353_, lean_object* v___y_354_, lean_object* v___y_355_){
_start:
{
lean_object* v_res_356_; 
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v_dir_352_, v_f_353_, v___y_354_);
v_res_356_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_356_, 0, _res.v0);
}
lean_dec_ref(v_dir_352_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___boxed(lean_object* v_f_357_, lean_object* v_as_358_, lean_object* v_sz_359_, lean_object* v_i_360_, lean_object* v_b_361_, lean_object* v___y_362_, lean_object* v___y_363_){
_start:
{
size_t v_sz_boxed_364_; size_t v_i_boxed_365_; lean_object* v_res_366_; 
v_sz_boxed_364_ = lean_unbox_usize(v_sz_359_);
lean_dec(v_sz_359_);
v_i_boxed_365_ = lean_unbox_usize(v_i_360_);
lean_dec(v_i_360_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(v_f_357_, v_as_358_, v_sz_boxed_364_, v_i_boxed_365_, v_b_361_, v___y_362_);
v_res_366_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_366_, 0, _res.v0);
}
lean_dec_ref(v_as_358_);
return v_res_366_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(lean_object* v_a_367_, lean_object* v___f_368_, lean_object* v_x_369_, lean_object* v___y_370_){
_start:
{
lean_object* v___x_372_; lean_object* v___x_373_; 
v___x_372_ = l_Lean_Name_append(v_a_367_, v_x_369_);
v___x_373_ = lean_apply_3(v___f_368_, v___x_372_, v___y_370_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_373_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_373_);
lean_dec_ref(v___x_373_);
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed(lean_object* v_a_374_, lean_object* v___f_375_, lean_object* v_x_376_, lean_object* v___y_377_, lean_object* v___y_378_){
_start:
{
lean_object* v_res_379_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(v_a_374_, v___f_375_, v_x_376_, v___y_377_);
v_res_379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_379_, 0, _res.v0);
}
return v_res_379_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(lean_object* v_self_380_, lean_object* v_mod_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v_tag_388_; 
v___x_384_ = lean_box(0);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v_self_380_);
lean_ctor_set(v___x_385_, 1, v_mod_381_);
v___x_386_ = lean_array_push(v___y_382_, v___x_385_);
v___x_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_387_, 0, v___x_384_);
lean_ctor_set(v___x_387_, 1, v___x_386_);
v_tag_388_ = 0;
struct lean_results_1 _res = {v___x_387_, v_tag_388_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed(lean_object* v_self_389_, lean_object* v_mod_390_, lean_object* v___y_391_, lean_object* v___y_392_){
_start:
{
lean_object* v_res_393_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_389_, v_mod_390_, v___y_391_);
v_res_393_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_393_, 0, _res.v0);
}
return v_res_393_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(lean_object* v_self_394_, lean_object* v_as_395_, size_t v_i_396_, size_t v_stop_397_, lean_object* v_b_398_, lean_object* v___y_399_){
_start:
{
lean_object* v___y_402_; uint8_t v___x_410_; 
v___x_410_ = lean_usize_dec_eq(v_i_396_, v_stop_397_);
if (v___x_410_ == 0)
{
lean_object* v_pkg_411_; lean_object* v_config_412_; lean_object* v_config_413_; lean_object* v_dir_414_; lean_object* v_srcDir_415_; lean_object* v_srcDir_416_; lean_object* v___f_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; 
v_pkg_411_ = lean_ctor_get(v_self_394_, 0);
v_config_412_ = lean_ctor_get(v_pkg_411_, 6);
v_config_413_ = lean_ctor_get(v_self_394_, 2);
v_dir_414_ = lean_ctor_get(v_pkg_411_, 4);
v_srcDir_415_ = lean_ctor_get(v_config_412_, 4);
v_srcDir_416_ = lean_ctor_get(v_config_413_, 1);
lean_inc_ref(v_self_394_);
v___f_417_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed), 4, 1);
lean_closure_set(v___f_417_, 0, v_self_394_);
v___x_418_ = lean_array_uget_borrowed(v_as_395_, v_i_396_);
lean_inc_ref(v_srcDir_415_);
v___x_419_ = l_System_FilePath_normalize(v_srcDir_415_);
lean_inc_ref(v_dir_414_);
v___x_420_ = l_Lake_joinRelative(v_dir_414_, v___x_419_);
lean_inc_ref(v_srcDir_416_);
v___x_421_ = l_System_FilePath_normalize(v_srcDir_416_);
v___x_422_ = l_Lake_joinRelative(v___x_420_, v___x_421_);
switch(lean_obj_tag(v___x_418_))
{
case 0:
{
lean_object* v_a_423_; lean_object* v___x_424_; 
lean_dec_ref(v___x_422_);
lean_dec_ref(v___f_417_);
v_a_423_ = lean_ctor_get(v___x_418_, 0);
lean_inc(v_a_423_);
lean_inc_ref(v_self_394_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_394_, v_a_423_, v___y_399_);
v___x_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_424_, 0, _res.v0);
}
v___y_402_ = v___x_424_;
goto v___jp_401_;
}
case 1:
{
lean_object* v_a_425_; lean_object* v___f_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v_a_425_ = lean_ctor_get(v___x_418_, 0);
lean_inc_n(v_a_425_, 2);
v___f_426_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed), 5, 2);
lean_closure_set(v___f_426_, 0, v_a_425_);
lean_closure_set(v___f_426_, 1, v___f_417_);
v___x_427_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_428_ = l_Lean_modToFilePath(v___x_422_, v_a_425_, v___x_427_);
lean_dec_ref(v___x_422_);
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_428_, v___f_426_, v___y_399_);
v___x_429_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_429_, 0, _res.v0);
}
lean_dec_ref(v___x_428_);
v___y_402_ = v___x_429_;
goto v___jp_401_;
}
case 2:
{
lean_object* v_a_430_; lean_object* v___f_431_; lean_object* v___y_432_; uint8_t v___y_433_; 
v_a_430_ = lean_ctor_get(v___x_418_, 0);
lean_inc_n(v_a_430_, 2);
v___f_431_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed), 5, 2);
lean_closure_set(v___f_431_, 0, v_a_430_);
lean_closure_set(v___f_431_, 1, v___f_417_);
lean_inc_ref(v_self_394_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_394_, v_a_430_, v___y_399_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
if (v___y_433_ == 0)
{
lean_object* v_snd_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; 
v_snd_434_ = lean_ctor_get(v___y_432_, 1);
lean_inc(v_snd_434_);
lean_dec(v___y_432_);
v___x_435_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
lean_inc(v_a_430_);
v___x_436_ = l_Lean_modToFilePath(v___x_422_, v_a_430_, v___x_435_);
lean_dec_ref(v___x_422_);
{
struct lean_results_1 _res = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_436_, v___f_431_, v_snd_434_);
v___x_437_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_437_, 0, _res.v0);
}
lean_dec_ref(v___x_436_);
v___y_402_ = v___x_437_;
goto v___jp_401_;
}
else
{
lean_dec_ref(v___f_431_);
lean_dec_ref(v___x_422_);
lean_dec_ref(v_self_394_);
struct lean_results_1 _res = {v___y_432_, v___y_433_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_438_; uint8_t v_tag_439_; 
lean_dec_ref(v_self_394_);
v___x_438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_438_, 0, v_b_398_);
lean_ctor_set(v___x_438_, 1, v___y_399_);
v_tag_439_ = 0;
struct lean_results_1 _res = {v___x_438_, v_tag_439_};
return _res;
}
v___jp_401_:
{
if (lean_ptr_tag(v___y_402_) == 0)
{
lean_object* v_a_403_; lean_object* v_fst_404_; lean_object* v_snd_405_; size_t v___x_406_; size_t v___x_407_; 
v_a_403_ = lean_ctor_get(v___y_402_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v___y_402_, 1);
v_fst_404_ = lean_ctor_get(v_a_403_, 0);
lean_inc(v_fst_404_);
v_snd_405_ = lean_ctor_get(v_a_403_, 1);
lean_inc(v_snd_405_);
lean_dec(v_a_403_);
v___x_406_ = ((size_t)1ULL);
v___x_407_ = lean_usize_add(v_i_396_, v___x_406_);
v_i_396_ = v___x_407_;
v_b_398_ = v_fst_404_;
v___y_399_ = v_snd_405_;
goto _start;
}
else
{
lean_dec_ref(v_self_394_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_402_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_402_);
lean_dec_ref(v___y_402_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___boxed(lean_object* v_self_440_, lean_object* v_as_441_, lean_object* v_i_442_, lean_object* v_stop_443_, lean_object* v_b_444_, lean_object* v___y_445_, lean_object* v___y_446_){
_start:
{
size_t v_i_boxed_447_; size_t v_stop_boxed_448_; lean_object* v_res_449_; 
v_i_boxed_447_ = lean_unbox_usize(v_i_442_);
lean_dec(v_i_442_);
v_stop_boxed_448_ = lean_unbox_usize(v_stop_443_);
lean_dec(v_stop_443_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(v_self_440_, v_as_441_, v_i_boxed_447_, v_stop_boxed_448_, v_b_444_, v___y_445_);
v_res_449_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_449_, 0, _res.v0);
}
lean_dec_ref(v_as_441_);
return v_res_449_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(lean_object* v_as_450_, size_t v_lo_451_, size_t v_hi_452_, size_t v_i_453_, size_t v_k_454_){
_start:
{
uint8_t v___x_455_; 
v___x_455_ = lean_usize_dec_lt(v_k_454_, v_hi_452_);
if (v___x_455_ == 0)
{
uint8_t v___x_456_; 
v___x_456_ = lean_usize_dec_eq(v_lo_451_, v_hi_452_);
if (v___x_456_ == 0)
{
lean_object* v_as_457_; uint8_t v___x_458_; 
v_as_457_ = lean_array_uswap(v_as_450_, v_i_453_, v_hi_452_);
v___x_458_ = lean_usize_dec_le(v_hi_452_, v_i_453_);
if (v___x_458_ == 0)
{
lean_object* v___x_459_; size_t v___x_460_; size_t v___x_461_; 
v___x_459_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_as_457_, v_lo_451_, v_i_453_, v_lo_451_, v_lo_451_);
v___x_460_ = ((size_t)1ULL);
v___x_461_ = lean_usize_add(v_i_453_, v___x_460_);
v_as_450_ = v___x_459_;
v_lo_451_ = v___x_461_;
v_i_453_ = v___x_461_;
v_k_454_ = v___x_461_;
goto _start;
}
else
{
return v_as_457_;
}
}
else
{
return v_as_450_;
}
}
else
{
lean_object* v___y_464_; uint8_t v___x_476_; 
v___x_476_ = lean_usize_dec_eq(v_k_454_, v_lo_451_);
if (v___x_476_ == 0)
{
v___y_464_ = v_as_450_;
goto v___jp_463_;
}
else
{
size_t v___x_477_; size_t v___x_478_; size_t v___x_479_; size_t v_mid_480_; lean_object* v___y_482_; lean_object* v___y_488_; lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_477_ = lean_usize_sub(v_hi_452_, v_lo_451_);
v___x_478_ = ((size_t)1ULL);
v___x_479_ = lean_usize_shift_right(v___x_477_, v___x_478_);
v_mid_480_ = lean_usize_add(v_lo_451_, v___x_479_);
v___x_493_ = lean_array_uget_borrowed(v_as_450_, v_mid_480_);
v___x_494_ = lean_array_uget_borrowed(v_as_450_, v_lo_451_);
v___x_495_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
v___y_488_ = v_as_450_;
goto v___jp_487_;
}
else
{
lean_object* v___x_496_; 
v___x_496_ = lean_array_uswap(v_as_450_, v_lo_451_, v_mid_480_);
v___y_488_ = v___x_496_;
goto v___jp_487_;
}
v___jp_481_:
{
lean_object* v___x_483_; lean_object* v___x_484_; uint8_t v___x_485_; 
v___x_483_ = lean_array_uget_borrowed(v___y_482_, v_mid_480_);
v___x_484_ = lean_array_uget_borrowed(v___y_482_, v_hi_452_);
v___x_485_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_483_, v___x_484_);
if (v___x_485_ == 0)
{
v___y_464_ = v___y_482_;
goto v___jp_463_;
}
else
{
lean_object* v___x_486_; 
v___x_486_ = lean_array_uswap(v___y_482_, v_mid_480_, v_hi_452_);
v___y_464_ = v___x_486_;
goto v___jp_463_;
}
}
v___jp_487_:
{
lean_object* v___x_489_; lean_object* v___x_490_; uint8_t v___x_491_; 
v___x_489_ = lean_array_uget_borrowed(v___y_488_, v_hi_452_);
v___x_490_ = lean_array_uget_borrowed(v___y_488_, v_lo_451_);
v___x_491_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_489_, v___x_490_);
if (v___x_491_ == 0)
{
v___y_482_ = v___y_488_;
goto v___jp_481_;
}
else
{
lean_object* v___x_492_; 
v___x_492_ = lean_array_uswap(v___y_488_, v_lo_451_, v_hi_452_);
v___y_482_ = v___x_492_;
goto v___jp_481_;
}
}
}
v___jp_463_:
{
lean_object* v___x_465_; lean_object* v___x_466_; uint8_t v___x_467_; 
v___x_465_ = lean_array_uget_borrowed(v___y_464_, v_k_454_);
v___x_466_ = lean_array_uget_borrowed(v___y_464_, v_hi_452_);
v___x_467_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_465_, v___x_466_);
if (v___x_467_ == 0)
{
size_t v___x_468_; size_t v___x_469_; 
v___x_468_ = ((size_t)1ULL);
v___x_469_ = lean_usize_add(v_k_454_, v___x_468_);
v_as_450_ = v___y_464_;
v_k_454_ = v___x_469_;
goto _start;
}
else
{
lean_object* v___x_471_; size_t v___x_472_; size_t v___x_473_; size_t v___x_474_; 
v___x_471_ = lean_array_uswap(v___y_464_, v_i_453_, v_k_454_);
v___x_472_ = ((size_t)1ULL);
v___x_473_ = lean_usize_add(v_i_453_, v___x_472_);
v___x_474_ = lean_usize_add(v_k_454_, v___x_472_);
v_as_450_ = v___x_471_;
v_i_453_ = v___x_473_;
v_k_454_ = v___x_474_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___boxed(lean_object* v_as_497_, lean_object* v_lo_498_, lean_object* v_hi_499_, lean_object* v_i_500_, lean_object* v_k_501_){
_start:
{
size_t v_lo_boxed_502_; size_t v_hi_boxed_503_; size_t v_i_boxed_504_; size_t v_k_boxed_505_; lean_object* v_res_506_; 
v_lo_boxed_502_ = lean_unbox_usize(v_lo_498_);
lean_dec(v_lo_498_);
v_hi_boxed_503_ = lean_unbox_usize(v_hi_499_);
lean_dec(v_hi_499_);
v_i_boxed_504_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_k_boxed_505_ = lean_unbox_usize(v_k_501_);
lean_dec(v_k_501_);
v_res_506_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_as_497_, v_lo_boxed_502_, v_hi_boxed_503_, v_i_boxed_504_, v_k_boxed_505_);
return v_res_506_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lake_LeanLib_getModuleArray(lean_object* v_self_510_){
_start:
{
lean_object* v_config_512_; lean_object* v_globs_513_; lean_object* v___f_514_; lean_object* v___y_516_; lean_object* v___y_517_; lean_object* v___y_518_; lean_object* v___y_519_; lean_object* v___y_530_; lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___x_535_; lean_object* v_snd_537_; lean_object* v___x_544_; lean_object* v___x_545_; uint8_t v___x_546_; 
v_config_512_ = lean_ctor_get(v_self_510_, 2);
v_globs_513_ = lean_ctor_get(v_config_512_, 3);
lean_inc_ref(v_globs_513_);
v___f_514_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__0));
v___x_535_ = lean_unsigned_to_nat(0u);
v___x_544_ = lean_array_get_size(v_globs_513_);
v___x_545_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__1));
v___x_546_ = lean_nat_dec_lt(v___x_535_, v___x_544_);
if (v___x_546_ == 0)
{
lean_dec_ref(v_globs_513_);
lean_dec_ref(v_self_510_);
v_snd_537_ = v___x_545_;
goto v___jp_536_;
}
else
{
lean_object* v___x_547_; size_t v___x_548_; size_t v___x_549_; lean_object* v___y_550_; uint8_t v___y_551_; 
v___x_547_ = lean_box(0);
v___x_548_ = ((size_t)0ULL);
v___x_549_ = lean_usize_of_nat(v___x_544_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(v_self_510_, v_globs_513_, v___x_548_, v___x_549_, v___x_547_, v___x_545_);
v___y_550_ = _res.v0;
v___y_551_ = _res.v1;
}
lean_dec_ref(v_globs_513_);
if (v___y_551_ == 0)
{
lean_object* v_snd_552_; 
v_snd_552_ = lean_ctor_get(v___y_550_, 1);
lean_inc(v_snd_552_);
lean_dec(v___y_550_);
v_snd_537_ = v_snd_552_;
goto v___jp_536_;
}
else
{
uint8_t v_tag_553_; 
v_tag_553_ = 1;
struct lean_results_1 _res = {v___y_550_, v_tag_553_};
return _res;
}
}
v___jp_515_:
{
size_t v___x_520_; lean_object* v___x_521_; uint8_t v___x_522_; 
v___x_520_ = lean_usize_of_nat(v___y_517_);
v___x_521_ = lean_usize_to_nat(v___x_520_);
v___x_522_ = lean_nat_dec_eq(v___x_521_, v___y_517_);
lean_dec(v___x_521_);
if (v___x_522_ == 0)
{
lean_object* v___x_523_; uint8_t v_tag_524_; 
v___x_523_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_514_, v___y_517_, v___y_516_, v___y_518_, v___y_519_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_519_);
lean_dec(v___y_517_);
v_tag_524_ = 0;
struct lean_results_1 _res = {v___x_523_, v_tag_524_};
return _res;
}
else
{
size_t v_lo_525_; size_t v_hi_526_; lean_object* v___x_527_; uint8_t v_tag_528_; 
lean_dec(v___y_517_);
v_lo_525_ = lean_usize_of_nat(v___y_518_);
lean_dec(v___y_518_);
v_hi_526_ = lean_usize_of_nat(v___y_519_);
lean_dec(v___y_519_);
v___x_527_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v___y_516_, v_lo_525_, v_hi_526_, v_lo_525_, v_lo_525_);
v_tag_528_ = 0;
struct lean_results_1 _res = {v___x_527_, v_tag_528_};
return _res;
}
}
v___jp_529_:
{
uint8_t v___x_534_; 
v___x_534_ = lean_nat_dec_le(v___y_533_, v___y_531_);
if (v___x_534_ == 0)
{
lean_dec(v___y_531_);
lean_inc(v___y_533_);
v___y_516_ = v___y_530_;
v___y_517_ = v___y_532_;
v___y_518_ = v___y_533_;
v___y_519_ = v___y_533_;
goto v___jp_515_;
}
else
{
v___y_516_ = v___y_530_;
v___y_517_ = v___y_532_;
v___y_518_ = v___y_533_;
v___y_519_ = v___y_531_;
goto v___jp_515_;
}
}
v___jp_536_:
{
lean_object* v___x_538_; uint8_t v___x_539_; 
v___x_538_ = lean_array_get_size(v_snd_537_);
v___x_539_ = lean_nat_dec_eq(v___x_538_, v___x_535_);
if (v___x_539_ == 0)
{
lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v___x_542_; 
v___x_540_ = lean_unsigned_to_nat(1u);
v___x_541_ = lean_nat_sub(v___x_538_, v___x_540_);
v___x_542_ = lean_nat_dec_le(v___x_535_, v___x_541_);
if (v___x_542_ == 0)
{
lean_inc(v___x_541_);
v___y_530_ = v_snd_537_;
v___y_531_ = v___x_541_;
v___y_532_ = v___x_538_;
v___y_533_ = v___x_541_;
goto v___jp_529_;
}
else
{
v___y_530_ = v_snd_537_;
v___y_531_ = v___x_541_;
v___y_532_ = v___x_538_;
v___y_533_ = v___x_535_;
goto v___jp_529_;
}
}
else
{
uint8_t v_tag_543_; 
v_tag_543_ = 0;
struct lean_results_1 _res = {v_snd_537_, v_tag_543_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray___boxed(lean_object* v_self_554_, lean_object* v_a_555_){
_start:
{
lean_object* v_res_556_; 
{
struct lean_results_1 _res = l_Lake_LeanLib_getModuleArray(v_self_554_);
v_res_556_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_556_, 0, _res.v0);
}
return v_res_556_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1(lean_object* v_n_557_, lean_object* v_as_558_, size_t v_lo_559_, size_t v_hi_560_, size_t v_i_561_, size_t v_k_562_, lean_object* v_hli_563_, lean_object* v_hik_564_, lean_object* v_hkh_565_, lean_object* v_hhn_566_){
_start:
{
lean_object* v___x_567_; 
v___x_567_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_as_558_, v_lo_559_, v_hi_560_, v_i_561_, v_k_562_);
return v___x_567_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___boxed(lean_object* v_n_568_, lean_object* v_as_569_, lean_object* v_lo_570_, lean_object* v_hi_571_, lean_object* v_i_572_, lean_object* v_k_573_, lean_object* v_hli_574_, lean_object* v_hik_575_, lean_object* v_hkh_576_, lean_object* v_hhn_577_){
_start:
{
size_t v_lo_boxed_578_; size_t v_hi_boxed_579_; size_t v_i_boxed_580_; size_t v_k_boxed_581_; lean_object* v_res_582_; 
v_lo_boxed_578_ = lean_unbox_usize(v_lo_570_);
lean_dec(v_lo_570_);
v_hi_boxed_579_ = lean_unbox_usize(v_hi_571_);
lean_dec(v_hi_571_);
v_i_boxed_580_ = lean_unbox_usize(v_i_572_);
lean_dec(v_i_572_);
v_k_boxed_581_ = lean_unbox_usize(v_k_573_);
lean_dec(v_k_573_);
v_res_582_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1(v_n_568_, v_as_569_, v_lo_boxed_578_, v_hi_boxed_579_, v_i_boxed_580_, v_k_boxed_581_, v_hli_574_, v_hik_575_, v_hkh_576_, v_hhn_577_);
lean_dec(v_n_568_);
return v_res_582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(lean_object* v_self_583_, lean_object* v_as_584_, size_t v_i_585_, size_t v_stop_586_, lean_object* v_b_587_){
_start:
{
lean_object* v___y_589_; uint8_t v___x_593_; 
v___x_593_ = lean_usize_dec_eq(v_i_585_, v_stop_586_);
if (v___x_593_ == 0)
{
lean_object* v___x_594_; lean_object* v___x_595_; 
v___x_594_ = lean_array_uget_borrowed(v_as_584_, v_i_585_);
lean_inc_ref(v_self_583_);
lean_inc(v___x_594_);
v___x_595_ = l_Lake_LeanLib_findModule_x3f(v___x_594_, v_self_583_);
if (!lean_is_scalar(v___x_595_))
{
lean_object* v_val_596_; lean_object* v___x_597_; 
v_val_596_ = lean_ctor_get(v___x_595_, 0);
lean_inc(v_val_596_);
lean_dec_ref_known(v___x_595_, 1);
v___x_597_ = lean_array_push(v_b_587_, v_val_596_);
v___y_589_ = v___x_597_;
goto v___jp_588_;
}
else
{
v___y_589_ = v_b_587_;
goto v___jp_588_;
}
}
else
{
lean_dec_ref(v_self_583_);
return v_b_587_;
}
v___jp_588_:
{
size_t v___x_590_; size_t v___x_591_; 
v___x_590_ = ((size_t)1ULL);
v___x_591_ = lean_usize_add(v_i_585_, v___x_590_);
v_i_585_ = v___x_591_;
v_b_587_ = v___y_589_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0___boxed(lean_object* v_self_598_, lean_object* v_as_599_, lean_object* v_i_600_, lean_object* v_stop_601_, lean_object* v_b_602_){
_start:
{
size_t v_i_boxed_603_; size_t v_stop_boxed_604_; lean_object* v_res_605_; 
v_i_boxed_603_ = lean_unbox_usize(v_i_600_);
lean_dec(v_i_600_);
v_stop_boxed_604_ = lean_unbox_usize(v_stop_601_);
lean_dec(v_stop_601_);
v_res_605_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_598_, v_as_599_, v_i_boxed_603_, v_stop_boxed_604_, v_b_602_);
lean_dec_ref(v_as_599_);
return v_res_605_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(lean_object* v_self_606_, lean_object* v_as_607_, lean_object* v_start_608_, lean_object* v_stop_609_){
_start:
{
lean_object* v___x_610_; uint8_t v___x_611_; 
v___x_610_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__1));
v___x_611_ = lean_nat_dec_lt(v_start_608_, v_stop_609_);
if (v___x_611_ == 0)
{
lean_dec_ref(v_self_606_);
return v___x_610_;
}
else
{
lean_object* v___x_612_; uint8_t v___x_613_; 
v___x_612_ = lean_array_get_size(v_as_607_);
v___x_613_ = lean_nat_dec_le(v_stop_609_, v___x_612_);
if (v___x_613_ == 0)
{
uint8_t v___x_614_; 
v___x_614_ = lean_nat_dec_lt(v_start_608_, v___x_612_);
if (v___x_614_ == 0)
{
lean_dec_ref(v_self_606_);
return v___x_610_;
}
else
{
size_t v___x_615_; size_t v___x_616_; lean_object* v___x_617_; 
v___x_615_ = lean_usize_of_nat(v_start_608_);
v___x_616_ = lean_usize_of_nat(v___x_612_);
v___x_617_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_606_, v_as_607_, v___x_615_, v___x_616_, v___x_610_);
return v___x_617_;
}
}
else
{
size_t v___x_618_; size_t v___x_619_; lean_object* v___x_620_; 
v___x_618_ = lean_usize_of_nat(v_start_608_);
v___x_619_ = lean_usize_of_nat(v_stop_609_);
v___x_620_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_606_, v_as_607_, v___x_618_, v___x_619_, v___x_610_);
return v___x_620_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0___boxed(lean_object* v_self_621_, lean_object* v_as_622_, lean_object* v_start_623_, lean_object* v_stop_624_){
_start:
{
lean_object* v_res_625_; 
v_res_625_ = l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(v_self_621_, v_as_622_, v_start_623_, v_stop_624_);
lean_dec(v_stop_624_);
lean_dec(v_start_623_);
lean_dec_ref(v_as_622_);
return v_res_625_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_rootModules(lean_object* v_self_626_){
_start:
{
lean_object* v_config_627_; lean_object* v_roots_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; 
v_config_627_ = lean_ctor_get(v_self_626_, 2);
v_roots_628_ = lean_ctor_get(v_config_627_, 2);
lean_inc_ref(v_roots_628_);
v___x_629_ = lean_unsigned_to_nat(0u);
v___x_630_ = lean_array_get_size(v_roots_628_);
v___x_631_ = l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(v_self_626_, v_roots_628_, v___x_629_, v___x_630_);
lean_dec_ref(v_roots_628_);
return v___x_631_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_pkg(lean_object* v_self_632_){
_start:
{
lean_object* v_lib_633_; lean_object* v_pkg_634_; 
v_lib_633_ = lean_ctor_get(v_self_632_, 0);
v_pkg_634_ = lean_ctor_get(v_lib_633_, 0);
lean_inc_ref(v_pkg_634_);
return v_pkg_634_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_pkg___boxed(lean_object* v_self_635_){
_start:
{
lean_object* v_res_636_; 
v_res_636_ = l_Lake_Module_pkg(v_self_635_);
lean_dec_ref(v_self_635_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_rootDir(lean_object* v_self_637_){
_start:
{
lean_object* v_lib_638_; lean_object* v_pkg_639_; lean_object* v_config_640_; lean_object* v_config_641_; lean_object* v_dir_642_; lean_object* v_srcDir_643_; lean_object* v_srcDir_644_; lean_object* v___x_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v_lib_638_ = lean_ctor_get(v_self_637_, 0);
lean_inc_ref(v_lib_638_);
lean_dec_ref(v_self_637_);
v_pkg_639_ = lean_ctor_get(v_lib_638_, 0);
lean_inc_ref(v_pkg_639_);
v_config_640_ = lean_ctor_get(v_pkg_639_, 6);
lean_inc_ref(v_config_640_);
v_config_641_ = lean_ctor_get(v_lib_638_, 2);
lean_inc(v_config_641_);
lean_dec_ref(v_lib_638_);
v_dir_642_ = lean_ctor_get(v_pkg_639_, 4);
lean_inc_ref(v_dir_642_);
lean_dec_ref(v_pkg_639_);
v_srcDir_643_ = lean_ctor_get(v_config_640_, 4);
lean_inc_ref(v_srcDir_643_);
lean_dec_ref(v_config_640_);
v_srcDir_644_ = lean_ctor_get(v_config_641_, 1);
lean_inc_ref(v_srcDir_644_);
lean_dec(v_config_641_);
v___x_645_ = l_System_FilePath_normalize(v_srcDir_643_);
v___x_646_ = l_Lake_joinRelative(v_dir_642_, v___x_645_);
v___x_647_ = l_System_FilePath_normalize(v_srcDir_644_);
v___x_648_ = l_Lake_joinRelative(v___x_646_, v___x_647_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_fileName(lean_object* v_ext_649_, lean_object* v_self_650_){
_start:
{
lean_object* v_name_651_; lean_object* v___x_652_; lean_object* v___x_653_; 
v_name_651_ = lean_ctor_get(v_self_650_, 1);
v___x_652_ = l_Lean_Name_getString_x21(v_name_651_);
v___x_653_ = l_System_FilePath_addExtension(v___x_652_, v_ext_649_);
return v___x_653_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_fileName___boxed(lean_object* v_ext_654_, lean_object* v_self_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Lake_Module_fileName(v_ext_654_, v_self_655_);
lean_dec_ref(v_self_655_);
lean_dec_ref(v_ext_654_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_filePath(lean_object* v_dir_657_, lean_object* v_ext_658_, lean_object* v_self_659_){
_start:
{
lean_object* v_name_660_; lean_object* v___x_661_; 
v_name_660_ = lean_ctor_get(v_self_659_, 1);
lean_inc(v_name_660_);
lean_dec_ref(v_self_659_);
v___x_661_ = l_Lean_modToFilePath(v_dir_657_, v_name_660_, v_ext_658_);
return v___x_661_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_filePath___boxed(lean_object* v_dir_662_, lean_object* v_ext_663_, lean_object* v_self_664_){
_start:
{
lean_object* v_res_665_; 
v_res_665_ = l_Lake_Module_filePath(v_dir_662_, v_ext_663_, v_self_664_);
lean_dec_ref(v_ext_663_);
lean_dec_ref(v_dir_662_);
return v_res_665_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_srcPath(lean_object* v_ext_666_, lean_object* v_self_667_){
_start:
{
lean_object* v_lib_668_; lean_object* v_pkg_669_; lean_object* v_config_670_; lean_object* v_config_671_; lean_object* v_name_672_; lean_object* v_dir_673_; lean_object* v_srcDir_674_; lean_object* v_srcDir_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___x_680_; 
v_lib_668_ = lean_ctor_get(v_self_667_, 0);
v_pkg_669_ = lean_ctor_get(v_lib_668_, 0);
lean_inc_ref(v_pkg_669_);
v_config_670_ = lean_ctor_get(v_pkg_669_, 6);
lean_inc_ref(v_config_670_);
v_config_671_ = lean_ctor_get(v_lib_668_, 2);
lean_inc(v_config_671_);
v_name_672_ = lean_ctor_get(v_self_667_, 1);
lean_inc(v_name_672_);
lean_dec_ref(v_self_667_);
v_dir_673_ = lean_ctor_get(v_pkg_669_, 4);
lean_inc_ref(v_dir_673_);
lean_dec_ref(v_pkg_669_);
v_srcDir_674_ = lean_ctor_get(v_config_670_, 4);
lean_inc_ref(v_srcDir_674_);
lean_dec_ref(v_config_670_);
v_srcDir_675_ = lean_ctor_get(v_config_671_, 1);
lean_inc_ref(v_srcDir_675_);
lean_dec(v_config_671_);
v___x_676_ = l_System_FilePath_normalize(v_srcDir_674_);
v___x_677_ = l_Lake_joinRelative(v_dir_673_, v___x_676_);
v___x_678_ = l_System_FilePath_normalize(v_srcDir_675_);
v___x_679_ = l_Lake_joinRelative(v___x_677_, v___x_678_);
v___x_680_ = l_Lean_modToFilePath(v___x_679_, v_name_672_, v_ext_666_);
lean_dec_ref(v___x_679_);
return v___x_680_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_srcPath___boxed(lean_object* v_ext_681_, lean_object* v_self_682_){
_start:
{
lean_object* v_res_683_; 
v_res_683_ = l_Lake_Module_srcPath(v_ext_681_, v_self_682_);
lean_dec_ref(v_ext_681_);
return v_res_683_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanFile(lean_object* v_self_684_){
_start:
{
lean_object* v_lib_685_; lean_object* v_pkg_686_; lean_object* v_config_687_; lean_object* v_config_688_; lean_object* v_name_689_; lean_object* v_dir_690_; lean_object* v_srcDir_691_; lean_object* v_srcDir_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; 
v_lib_685_ = lean_ctor_get(v_self_684_, 0);
v_pkg_686_ = lean_ctor_get(v_lib_685_, 0);
lean_inc_ref(v_pkg_686_);
v_config_687_ = lean_ctor_get(v_pkg_686_, 6);
lean_inc_ref(v_config_687_);
v_config_688_ = lean_ctor_get(v_lib_685_, 2);
lean_inc(v_config_688_);
v_name_689_ = lean_ctor_get(v_self_684_, 1);
lean_inc(v_name_689_);
lean_dec_ref(v_self_684_);
v_dir_690_ = lean_ctor_get(v_pkg_686_, 4);
lean_inc_ref(v_dir_690_);
lean_dec_ref(v_pkg_686_);
v_srcDir_691_ = lean_ctor_get(v_config_687_, 4);
lean_inc_ref(v_srcDir_691_);
lean_dec_ref(v_config_687_);
v_srcDir_692_ = lean_ctor_get(v_config_688_, 1);
lean_inc_ref(v_srcDir_692_);
lean_dec(v_config_688_);
v___x_693_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0));
v___x_694_ = l_System_FilePath_normalize(v_srcDir_691_);
v___x_695_ = l_Lake_joinRelative(v_dir_690_, v___x_694_);
v___x_696_ = l_System_FilePath_normalize(v_srcDir_692_);
v___x_697_ = l_Lake_joinRelative(v___x_695_, v___x_696_);
v___x_698_ = l_Lean_modToFilePath(v___x_697_, v_name_689_, v___x_693_);
lean_dec_ref(v___x_697_);
return v___x_698_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_relLeanFile(lean_object* v_self_699_){
_start:
{
lean_object* v_lib_700_; lean_object* v_pkg_701_; lean_object* v_config_702_; lean_object* v_config_703_; lean_object* v_name_704_; lean_object* v_dir_705_; lean_object* v_srcDir_706_; lean_object* v_srcDir_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; 
v_lib_700_ = lean_ctor_get(v_self_699_, 0);
v_pkg_701_ = lean_ctor_get(v_lib_700_, 0);
lean_inc_ref(v_pkg_701_);
v_config_702_ = lean_ctor_get(v_pkg_701_, 6);
lean_inc_ref(v_config_702_);
v_config_703_ = lean_ctor_get(v_lib_700_, 2);
lean_inc(v_config_703_);
v_name_704_ = lean_ctor_get(v_self_699_, 1);
lean_inc(v_name_704_);
lean_dec_ref(v_self_699_);
v_dir_705_ = lean_ctor_get(v_pkg_701_, 4);
lean_inc_ref_n(v_dir_705_, 2);
lean_dec_ref(v_pkg_701_);
v_srcDir_706_ = lean_ctor_get(v_config_702_, 4);
lean_inc_ref(v_srcDir_706_);
lean_dec_ref(v_config_702_);
v_srcDir_707_ = lean_ctor_get(v_config_703_, 1);
lean_inc_ref(v_srcDir_707_);
lean_dec(v_config_703_);
v___x_708_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0));
v___x_709_ = l_System_FilePath_normalize(v_srcDir_706_);
v___x_710_ = l_Lake_joinRelative(v_dir_705_, v___x_709_);
v___x_711_ = l_System_FilePath_normalize(v_srcDir_707_);
v___x_712_ = l_Lake_joinRelative(v___x_710_, v___x_711_);
v___x_713_ = l_Lean_modToFilePath(v___x_712_, v_name_704_, v___x_708_);
lean_dec_ref(v___x_712_);
v___x_714_ = l_Lake_relPathFrom(v_dir_705_, v___x_713_);
lean_dec_ref(v_dir_705_);
return v___x_714_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath(lean_object* v_ext_715_, lean_object* v_self_716_){
_start:
{
lean_object* v_lib_717_; lean_object* v_pkg_718_; lean_object* v_config_719_; lean_object* v_name_720_; lean_object* v_dir_721_; lean_object* v_buildDir_722_; lean_object* v_leanLibDir_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; 
v_lib_717_ = lean_ctor_get(v_self_716_, 0);
v_pkg_718_ = lean_ctor_get(v_lib_717_, 0);
lean_inc_ref(v_pkg_718_);
v_config_719_ = lean_ctor_get(v_pkg_718_, 6);
lean_inc_ref(v_config_719_);
v_name_720_ = lean_ctor_get(v_self_716_, 1);
lean_inc(v_name_720_);
lean_dec_ref(v_self_716_);
v_dir_721_ = lean_ctor_get(v_pkg_718_, 4);
lean_inc_ref(v_dir_721_);
lean_dec_ref(v_pkg_718_);
v_buildDir_722_ = lean_ctor_get(v_config_719_, 5);
lean_inc_ref(v_buildDir_722_);
v_leanLibDir_723_ = lean_ctor_get(v_config_719_, 6);
lean_inc_ref(v_leanLibDir_723_);
lean_dec_ref(v_config_719_);
v___x_724_ = l_System_FilePath_normalize(v_buildDir_722_);
v___x_725_ = l_Lake_joinRelative(v_dir_721_, v___x_724_);
v___x_726_ = l_System_FilePath_normalize(v_leanLibDir_723_);
v___x_727_ = l_Lake_joinRelative(v___x_725_, v___x_726_);
v___x_728_ = l_Lean_modToFilePath(v___x_727_, v_name_720_, v_ext_715_);
lean_dec_ref(v___x_727_);
return v___x_728_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath___boxed(lean_object* v_ext_729_, lean_object* v_self_730_){
_start:
{
lean_object* v_res_731_; 
v_res_731_ = l_Lake_Module_leanLibPath(v_ext_729_, v_self_730_);
lean_dec_ref(v_ext_729_);
return v_res_731_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibDir(lean_object* v_self_732_){
_start:
{
lean_object* v_lib_733_; lean_object* v_pkg_734_; lean_object* v_config_735_; lean_object* v_name_736_; lean_object* v_dir_737_; lean_object* v_buildDir_738_; lean_object* v_leanLibDir_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; 
v_lib_733_ = lean_ctor_get(v_self_732_, 0);
v_pkg_734_ = lean_ctor_get(v_lib_733_, 0);
lean_inc_ref(v_pkg_734_);
v_config_735_ = lean_ctor_get(v_pkg_734_, 6);
lean_inc_ref(v_config_735_);
v_name_736_ = lean_ctor_get(v_self_732_, 1);
lean_inc(v_name_736_);
lean_dec_ref(v_self_732_);
v_dir_737_ = lean_ctor_get(v_pkg_734_, 4);
lean_inc_ref(v_dir_737_);
lean_dec_ref(v_pkg_734_);
v_buildDir_738_ = lean_ctor_get(v_config_735_, 5);
lean_inc_ref(v_buildDir_738_);
v_leanLibDir_739_ = lean_ctor_get(v_config_735_, 6);
lean_inc_ref(v_leanLibDir_739_);
lean_dec_ref(v_config_735_);
v___x_740_ = l_System_FilePath_normalize(v_buildDir_738_);
v___x_741_ = l_Lake_joinRelative(v_dir_737_, v___x_740_);
v___x_742_ = l_System_FilePath_normalize(v_leanLibDir_739_);
v___x_743_ = l_Lake_joinRelative(v___x_741_, v___x_742_);
v___x_744_ = l_Lean_Name_getPrefix(v_name_736_);
lean_dec(v_name_736_);
v___x_745_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_746_ = l_Lean_modToFilePath(v___x_743_, v___x_744_, v___x_745_);
lean_dec_ref(v___x_743_);
return v___x_746_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanFile(lean_object* v_self_748_){
_start:
{
lean_object* v_lib_749_; lean_object* v_pkg_750_; lean_object* v_config_751_; lean_object* v_name_752_; lean_object* v_dir_753_; lean_object* v_buildDir_754_; lean_object* v_leanLibDir_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; 
v_lib_749_ = lean_ctor_get(v_self_748_, 0);
v_pkg_750_ = lean_ctor_get(v_lib_749_, 0);
lean_inc_ref(v_pkg_750_);
v_config_751_ = lean_ctor_get(v_pkg_750_, 6);
lean_inc_ref(v_config_751_);
v_name_752_ = lean_ctor_get(v_self_748_, 1);
lean_inc(v_name_752_);
lean_dec_ref(v_self_748_);
v_dir_753_ = lean_ctor_get(v_pkg_750_, 4);
lean_inc_ref(v_dir_753_);
lean_dec_ref(v_pkg_750_);
v_buildDir_754_ = lean_ctor_get(v_config_751_, 5);
lean_inc_ref(v_buildDir_754_);
v_leanLibDir_755_ = lean_ctor_get(v_config_751_, 6);
lean_inc_ref(v_leanLibDir_755_);
lean_dec_ref(v_config_751_);
v___x_756_ = ((lean_object*)(l_Lake_Module_oleanFile___closed__0));
v___x_757_ = l_System_FilePath_normalize(v_buildDir_754_);
v___x_758_ = l_Lake_joinRelative(v_dir_753_, v___x_757_);
v___x_759_ = l_System_FilePath_normalize(v_leanLibDir_755_);
v___x_760_ = l_Lake_joinRelative(v___x_758_, v___x_759_);
v___x_761_ = l_Lean_modToFilePath(v___x_760_, v_name_752_, v___x_756_);
lean_dec_ref(v___x_760_);
return v___x_761_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanServerFile(lean_object* v_self_763_){
_start:
{
lean_object* v_lib_764_; lean_object* v_pkg_765_; lean_object* v_config_766_; lean_object* v_name_767_; lean_object* v_dir_768_; lean_object* v_buildDir_769_; lean_object* v_leanLibDir_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; 
v_lib_764_ = lean_ctor_get(v_self_763_, 0);
v_pkg_765_ = lean_ctor_get(v_lib_764_, 0);
lean_inc_ref(v_pkg_765_);
v_config_766_ = lean_ctor_get(v_pkg_765_, 6);
lean_inc_ref(v_config_766_);
v_name_767_ = lean_ctor_get(v_self_763_, 1);
lean_inc(v_name_767_);
lean_dec_ref(v_self_763_);
v_dir_768_ = lean_ctor_get(v_pkg_765_, 4);
lean_inc_ref(v_dir_768_);
lean_dec_ref(v_pkg_765_);
v_buildDir_769_ = lean_ctor_get(v_config_766_, 5);
lean_inc_ref(v_buildDir_769_);
v_leanLibDir_770_ = lean_ctor_get(v_config_766_, 6);
lean_inc_ref(v_leanLibDir_770_);
lean_dec_ref(v_config_766_);
v___x_771_ = ((lean_object*)(l_Lake_Module_oleanServerFile___closed__0));
v___x_772_ = l_System_FilePath_normalize(v_buildDir_769_);
v___x_773_ = l_Lake_joinRelative(v_dir_768_, v___x_772_);
v___x_774_ = l_System_FilePath_normalize(v_leanLibDir_770_);
v___x_775_ = l_Lake_joinRelative(v___x_773_, v___x_774_);
v___x_776_ = l_Lean_modToFilePath(v___x_775_, v_name_767_, v___x_771_);
lean_dec_ref(v___x_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanPrivateFile(lean_object* v_self_778_){
_start:
{
lean_object* v_lib_779_; lean_object* v_pkg_780_; lean_object* v_config_781_; lean_object* v_name_782_; lean_object* v_dir_783_; lean_object* v_buildDir_784_; lean_object* v_leanLibDir_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; 
v_lib_779_ = lean_ctor_get(v_self_778_, 0);
v_pkg_780_ = lean_ctor_get(v_lib_779_, 0);
lean_inc_ref(v_pkg_780_);
v_config_781_ = lean_ctor_get(v_pkg_780_, 6);
lean_inc_ref(v_config_781_);
v_name_782_ = lean_ctor_get(v_self_778_, 1);
lean_inc(v_name_782_);
lean_dec_ref(v_self_778_);
v_dir_783_ = lean_ctor_get(v_pkg_780_, 4);
lean_inc_ref(v_dir_783_);
lean_dec_ref(v_pkg_780_);
v_buildDir_784_ = lean_ctor_get(v_config_781_, 5);
lean_inc_ref(v_buildDir_784_);
v_leanLibDir_785_ = lean_ctor_get(v_config_781_, 6);
lean_inc_ref(v_leanLibDir_785_);
lean_dec_ref(v_config_781_);
v___x_786_ = ((lean_object*)(l_Lake_Module_oleanPrivateFile___closed__0));
v___x_787_ = l_System_FilePath_normalize(v_buildDir_784_);
v___x_788_ = l_Lake_joinRelative(v_dir_783_, v___x_787_);
v___x_789_ = l_System_FilePath_normalize(v_leanLibDir_785_);
v___x_790_ = l_Lake_joinRelative(v___x_788_, v___x_789_);
v___x_791_ = l_Lean_modToFilePath(v___x_790_, v_name_782_, v___x_786_);
lean_dec_ref(v___x_790_);
return v___x_791_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_ileanFile(lean_object* v_self_793_){
_start:
{
lean_object* v_lib_794_; lean_object* v_pkg_795_; lean_object* v_config_796_; lean_object* v_name_797_; lean_object* v_dir_798_; lean_object* v_buildDir_799_; lean_object* v_leanLibDir_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v_lib_794_ = lean_ctor_get(v_self_793_, 0);
v_pkg_795_ = lean_ctor_get(v_lib_794_, 0);
lean_inc_ref(v_pkg_795_);
v_config_796_ = lean_ctor_get(v_pkg_795_, 6);
lean_inc_ref(v_config_796_);
v_name_797_ = lean_ctor_get(v_self_793_, 1);
lean_inc(v_name_797_);
lean_dec_ref(v_self_793_);
v_dir_798_ = lean_ctor_get(v_pkg_795_, 4);
lean_inc_ref(v_dir_798_);
lean_dec_ref(v_pkg_795_);
v_buildDir_799_ = lean_ctor_get(v_config_796_, 5);
lean_inc_ref(v_buildDir_799_);
v_leanLibDir_800_ = lean_ctor_get(v_config_796_, 6);
lean_inc_ref(v_leanLibDir_800_);
lean_dec_ref(v_config_796_);
v___x_801_ = ((lean_object*)(l_Lake_Module_ileanFile___closed__0));
v___x_802_ = l_System_FilePath_normalize(v_buildDir_799_);
v___x_803_ = l_Lake_joinRelative(v_dir_798_, v___x_802_);
v___x_804_ = l_System_FilePath_normalize(v_leanLibDir_800_);
v___x_805_ = l_Lake_joinRelative(v___x_803_, v___x_804_);
v___x_806_ = l_Lean_modToFilePath(v___x_805_, v_name_797_, v___x_801_);
lean_dec_ref(v___x_805_);
return v___x_806_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irSigFile(lean_object* v_self_808_){
_start:
{
lean_object* v_lib_809_; lean_object* v_pkg_810_; lean_object* v_config_811_; lean_object* v_name_812_; lean_object* v_dir_813_; lean_object* v_buildDir_814_; lean_object* v_leanLibDir_815_; lean_object* v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; 
v_lib_809_ = lean_ctor_get(v_self_808_, 0);
v_pkg_810_ = lean_ctor_get(v_lib_809_, 0);
lean_inc_ref(v_pkg_810_);
v_config_811_ = lean_ctor_get(v_pkg_810_, 6);
lean_inc_ref(v_config_811_);
v_name_812_ = lean_ctor_get(v_self_808_, 1);
lean_inc(v_name_812_);
lean_dec_ref(v_self_808_);
v_dir_813_ = lean_ctor_get(v_pkg_810_, 4);
lean_inc_ref(v_dir_813_);
lean_dec_ref(v_pkg_810_);
v_buildDir_814_ = lean_ctor_get(v_config_811_, 5);
lean_inc_ref(v_buildDir_814_);
v_leanLibDir_815_ = lean_ctor_get(v_config_811_, 6);
lean_inc_ref(v_leanLibDir_815_);
lean_dec_ref(v_config_811_);
v___x_816_ = ((lean_object*)(l_Lake_Module_irSigFile___closed__0));
v___x_817_ = l_System_FilePath_normalize(v_buildDir_814_);
v___x_818_ = l_Lake_joinRelative(v_dir_813_, v___x_817_);
v___x_819_ = l_System_FilePath_normalize(v_leanLibDir_815_);
v___x_820_ = l_Lake_joinRelative(v___x_818_, v___x_819_);
v___x_821_ = l_Lean_modToFilePath(v___x_820_, v_name_812_, v___x_816_);
lean_dec_ref(v___x_820_);
return v___x_821_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irFile(lean_object* v_self_823_){
_start:
{
lean_object* v_lib_824_; lean_object* v_pkg_825_; lean_object* v_config_826_; lean_object* v_name_827_; lean_object* v_dir_828_; lean_object* v_buildDir_829_; lean_object* v_leanLibDir_830_; lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; 
v_lib_824_ = lean_ctor_get(v_self_823_, 0);
v_pkg_825_ = lean_ctor_get(v_lib_824_, 0);
lean_inc_ref(v_pkg_825_);
v_config_826_ = lean_ctor_get(v_pkg_825_, 6);
lean_inc_ref(v_config_826_);
v_name_827_ = lean_ctor_get(v_self_823_, 1);
lean_inc(v_name_827_);
lean_dec_ref(v_self_823_);
v_dir_828_ = lean_ctor_get(v_pkg_825_, 4);
lean_inc_ref(v_dir_828_);
lean_dec_ref(v_pkg_825_);
v_buildDir_829_ = lean_ctor_get(v_config_826_, 5);
lean_inc_ref(v_buildDir_829_);
v_leanLibDir_830_ = lean_ctor_get(v_config_826_, 6);
lean_inc_ref(v_leanLibDir_830_);
lean_dec_ref(v_config_826_);
v___x_831_ = ((lean_object*)(l_Lake_Module_irFile___closed__0));
v___x_832_ = l_System_FilePath_normalize(v_buildDir_829_);
v___x_833_ = l_Lake_joinRelative(v_dir_828_, v___x_832_);
v___x_834_ = l_System_FilePath_normalize(v_leanLibDir_830_);
v___x_835_ = l_Lake_joinRelative(v___x_833_, v___x_834_);
v___x_836_ = l_Lean_modToFilePath(v___x_835_, v_name_827_, v___x_831_);
lean_dec_ref(v___x_835_);
return v___x_836_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_traceFile(lean_object* v_self_838_){
_start:
{
lean_object* v_lib_839_; lean_object* v_pkg_840_; lean_object* v_config_841_; lean_object* v_name_842_; lean_object* v_dir_843_; lean_object* v_buildDir_844_; lean_object* v_leanLibDir_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; 
v_lib_839_ = lean_ctor_get(v_self_838_, 0);
v_pkg_840_ = lean_ctor_get(v_lib_839_, 0);
lean_inc_ref(v_pkg_840_);
v_config_841_ = lean_ctor_get(v_pkg_840_, 6);
lean_inc_ref(v_config_841_);
v_name_842_ = lean_ctor_get(v_self_838_, 1);
lean_inc(v_name_842_);
lean_dec_ref(v_self_838_);
v_dir_843_ = lean_ctor_get(v_pkg_840_, 4);
lean_inc_ref(v_dir_843_);
lean_dec_ref(v_pkg_840_);
v_buildDir_844_ = lean_ctor_get(v_config_841_, 5);
lean_inc_ref(v_buildDir_844_);
v_leanLibDir_845_ = lean_ctor_get(v_config_841_, 6);
lean_inc_ref(v_leanLibDir_845_);
lean_dec_ref(v_config_841_);
v___x_846_ = ((lean_object*)(l_Lake_Module_traceFile___closed__0));
v___x_847_ = l_System_FilePath_normalize(v_buildDir_844_);
v___x_848_ = l_Lake_joinRelative(v_dir_843_, v___x_847_);
v___x_849_ = l_System_FilePath_normalize(v_leanLibDir_845_);
v___x_850_ = l_Lake_joinRelative(v___x_848_, v___x_849_);
v___x_851_ = l_Lean_modToFilePath(v___x_850_, v_name_842_, v___x_846_);
lean_dec_ref(v___x_850_);
return v___x_851_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irTraceFile(lean_object* v_self_853_){
_start:
{
lean_object* v_lib_854_; lean_object* v_pkg_855_; lean_object* v_config_856_; lean_object* v_name_857_; lean_object* v_dir_858_; lean_object* v_buildDir_859_; lean_object* v_leanLibDir_860_; lean_object* v___x_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; 
v_lib_854_ = lean_ctor_get(v_self_853_, 0);
v_pkg_855_ = lean_ctor_get(v_lib_854_, 0);
lean_inc_ref(v_pkg_855_);
v_config_856_ = lean_ctor_get(v_pkg_855_, 6);
lean_inc_ref(v_config_856_);
v_name_857_ = lean_ctor_get(v_self_853_, 1);
lean_inc(v_name_857_);
lean_dec_ref(v_self_853_);
v_dir_858_ = lean_ctor_get(v_pkg_855_, 4);
lean_inc_ref(v_dir_858_);
lean_dec_ref(v_pkg_855_);
v_buildDir_859_ = lean_ctor_get(v_config_856_, 5);
lean_inc_ref(v_buildDir_859_);
v_leanLibDir_860_ = lean_ctor_get(v_config_856_, 6);
lean_inc_ref(v_leanLibDir_860_);
lean_dec_ref(v_config_856_);
v___x_861_ = ((lean_object*)(l_Lake_Module_irTraceFile___closed__0));
v___x_862_ = l_System_FilePath_normalize(v_buildDir_859_);
v___x_863_ = l_Lake_joinRelative(v_dir_858_, v___x_862_);
v___x_864_ = l_System_FilePath_normalize(v_leanLibDir_860_);
v___x_865_ = l_Lake_joinRelative(v___x_863_, v___x_864_);
v___x_866_ = l_Lean_modToFilePath(v___x_865_, v_name_857_, v___x_861_);
lean_dec_ref(v___x_865_);
return v___x_866_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irPath(lean_object* v_ext_867_, lean_object* v_self_868_){
_start:
{
lean_object* v_lib_869_; lean_object* v_pkg_870_; lean_object* v_config_871_; lean_object* v_name_872_; lean_object* v_dir_873_; lean_object* v_buildDir_874_; lean_object* v_irDir_875_; lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; 
v_lib_869_ = lean_ctor_get(v_self_868_, 0);
v_pkg_870_ = lean_ctor_get(v_lib_869_, 0);
lean_inc_ref(v_pkg_870_);
v_config_871_ = lean_ctor_get(v_pkg_870_, 6);
lean_inc_ref(v_config_871_);
v_name_872_ = lean_ctor_get(v_self_868_, 1);
lean_inc(v_name_872_);
lean_dec_ref(v_self_868_);
v_dir_873_ = lean_ctor_get(v_pkg_870_, 4);
lean_inc_ref(v_dir_873_);
lean_dec_ref(v_pkg_870_);
v_buildDir_874_ = lean_ctor_get(v_config_871_, 5);
lean_inc_ref(v_buildDir_874_);
v_irDir_875_ = lean_ctor_get(v_config_871_, 9);
lean_inc_ref(v_irDir_875_);
lean_dec_ref(v_config_871_);
v___x_876_ = l_System_FilePath_normalize(v_buildDir_874_);
v___x_877_ = l_Lake_joinRelative(v_dir_873_, v___x_876_);
v___x_878_ = l_System_FilePath_normalize(v_irDir_875_);
v___x_879_ = l_Lake_joinRelative(v___x_877_, v___x_878_);
v___x_880_ = l_Lean_modToFilePath(v___x_879_, v_name_872_, v_ext_867_);
lean_dec_ref(v___x_879_);
return v___x_880_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irPath___boxed(lean_object* v_ext_881_, lean_object* v_self_882_){
_start:
{
lean_object* v_res_883_; 
v_res_883_ = l_Lake_Module_irPath(v_ext_881_, v_self_882_);
lean_dec_ref(v_ext_881_);
return v_res_883_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irDir(lean_object* v_self_884_){
_start:
{
lean_object* v_lib_885_; lean_object* v_pkg_886_; lean_object* v_config_887_; lean_object* v_name_888_; lean_object* v_dir_889_; lean_object* v_buildDir_890_; lean_object* v_irDir_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; lean_object* v___x_898_; 
v_lib_885_ = lean_ctor_get(v_self_884_, 0);
v_pkg_886_ = lean_ctor_get(v_lib_885_, 0);
lean_inc_ref(v_pkg_886_);
v_config_887_ = lean_ctor_get(v_pkg_886_, 6);
lean_inc_ref(v_config_887_);
v_name_888_ = lean_ctor_get(v_self_884_, 1);
lean_inc(v_name_888_);
lean_dec_ref(v_self_884_);
v_dir_889_ = lean_ctor_get(v_pkg_886_, 4);
lean_inc_ref(v_dir_889_);
lean_dec_ref(v_pkg_886_);
v_buildDir_890_ = lean_ctor_get(v_config_887_, 5);
lean_inc_ref(v_buildDir_890_);
v_irDir_891_ = lean_ctor_get(v_config_887_, 9);
lean_inc_ref(v_irDir_891_);
lean_dec_ref(v_config_887_);
v___x_892_ = l_System_FilePath_normalize(v_buildDir_890_);
v___x_893_ = l_Lake_joinRelative(v_dir_889_, v___x_892_);
v___x_894_ = l_System_FilePath_normalize(v_irDir_891_);
v___x_895_ = l_Lake_joinRelative(v___x_893_, v___x_894_);
v___x_896_ = l_Lean_Name_getPrefix(v_name_888_);
lean_dec(v_name_888_);
v___x_897_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_898_ = l_Lean_modToFilePath(v___x_895_, v___x_896_, v___x_897_);
lean_dec_ref(v___x_895_);
return v___x_898_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_setupFile(lean_object* v_self_900_){
_start:
{
lean_object* v_lib_901_; lean_object* v_pkg_902_; lean_object* v_config_903_; lean_object* v_name_904_; lean_object* v_dir_905_; lean_object* v_buildDir_906_; lean_object* v_irDir_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; 
v_lib_901_ = lean_ctor_get(v_self_900_, 0);
v_pkg_902_ = lean_ctor_get(v_lib_901_, 0);
lean_inc_ref(v_pkg_902_);
v_config_903_ = lean_ctor_get(v_pkg_902_, 6);
lean_inc_ref(v_config_903_);
v_name_904_ = lean_ctor_get(v_self_900_, 1);
lean_inc(v_name_904_);
lean_dec_ref(v_self_900_);
v_dir_905_ = lean_ctor_get(v_pkg_902_, 4);
lean_inc_ref(v_dir_905_);
lean_dec_ref(v_pkg_902_);
v_buildDir_906_ = lean_ctor_get(v_config_903_, 5);
lean_inc_ref(v_buildDir_906_);
v_irDir_907_ = lean_ctor_get(v_config_903_, 9);
lean_inc_ref(v_irDir_907_);
lean_dec_ref(v_config_903_);
v___x_908_ = ((lean_object*)(l_Lake_Module_setupFile___closed__0));
v___x_909_ = l_System_FilePath_normalize(v_buildDir_906_);
v___x_910_ = l_Lake_joinRelative(v_dir_905_, v___x_909_);
v___x_911_ = l_System_FilePath_normalize(v_irDir_907_);
v___x_912_ = l_Lake_joinRelative(v___x_910_, v___x_911_);
v___x_913_ = l_Lean_modToFilePath(v___x_912_, v_name_904_, v___x_908_);
lean_dec_ref(v___x_912_);
return v___x_913_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irSetupFile(lean_object* v_self_915_){
_start:
{
lean_object* v_lib_916_; lean_object* v_pkg_917_; lean_object* v_config_918_; lean_object* v_name_919_; lean_object* v_dir_920_; lean_object* v_buildDir_921_; lean_object* v_irDir_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; 
v_lib_916_ = lean_ctor_get(v_self_915_, 0);
v_pkg_917_ = lean_ctor_get(v_lib_916_, 0);
lean_inc_ref(v_pkg_917_);
v_config_918_ = lean_ctor_get(v_pkg_917_, 6);
lean_inc_ref(v_config_918_);
v_name_919_ = lean_ctor_get(v_self_915_, 1);
lean_inc(v_name_919_);
lean_dec_ref(v_self_915_);
v_dir_920_ = lean_ctor_get(v_pkg_917_, 4);
lean_inc_ref(v_dir_920_);
lean_dec_ref(v_pkg_917_);
v_buildDir_921_ = lean_ctor_get(v_config_918_, 5);
lean_inc_ref(v_buildDir_921_);
v_irDir_922_ = lean_ctor_get(v_config_918_, 9);
lean_inc_ref(v_irDir_922_);
lean_dec_ref(v_config_918_);
v___x_923_ = ((lean_object*)(l_Lake_Module_irSetupFile___closed__0));
v___x_924_ = l_System_FilePath_normalize(v_buildDir_921_);
v___x_925_ = l_Lake_joinRelative(v_dir_920_, v___x_924_);
v___x_926_ = l_System_FilePath_normalize(v_irDir_922_);
v___x_927_ = l_Lake_joinRelative(v___x_925_, v___x_926_);
v___x_928_ = l_Lean_modToFilePath(v___x_927_, v_name_919_, v___x_923_);
lean_dec_ref(v___x_927_);
return v___x_928_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_cFile(lean_object* v_self_930_){
_start:
{
lean_object* v_lib_931_; lean_object* v_pkg_932_; lean_object* v_config_933_; lean_object* v_name_934_; lean_object* v_dir_935_; lean_object* v_buildDir_936_; lean_object* v_irDir_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; 
v_lib_931_ = lean_ctor_get(v_self_930_, 0);
v_pkg_932_ = lean_ctor_get(v_lib_931_, 0);
lean_inc_ref(v_pkg_932_);
v_config_933_ = lean_ctor_get(v_pkg_932_, 6);
lean_inc_ref(v_config_933_);
v_name_934_ = lean_ctor_get(v_self_930_, 1);
lean_inc(v_name_934_);
lean_dec_ref(v_self_930_);
v_dir_935_ = lean_ctor_get(v_pkg_932_, 4);
lean_inc_ref(v_dir_935_);
lean_dec_ref(v_pkg_932_);
v_buildDir_936_ = lean_ctor_get(v_config_933_, 5);
lean_inc_ref(v_buildDir_936_);
v_irDir_937_ = lean_ctor_get(v_config_933_, 9);
lean_inc_ref(v_irDir_937_);
lean_dec_ref(v_config_933_);
v___x_938_ = ((lean_object*)(l_Lake_Module_cFile___closed__0));
v___x_939_ = l_System_FilePath_normalize(v_buildDir_936_);
v___x_940_ = l_Lake_joinRelative(v_dir_935_, v___x_939_);
v___x_941_ = l_System_FilePath_normalize(v_irDir_937_);
v___x_942_ = l_Lake_joinRelative(v___x_940_, v___x_941_);
v___x_943_ = l_Lean_modToFilePath(v___x_942_, v_name_934_, v___x_938_);
lean_dec_ref(v___x_942_);
return v___x_943_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_coExportFile(lean_object* v_self_945_){
_start:
{
lean_object* v_lib_946_; lean_object* v_pkg_947_; lean_object* v_config_948_; lean_object* v_name_949_; lean_object* v_dir_950_; lean_object* v_buildDir_951_; lean_object* v_irDir_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; 
v_lib_946_ = lean_ctor_get(v_self_945_, 0);
v_pkg_947_ = lean_ctor_get(v_lib_946_, 0);
lean_inc_ref(v_pkg_947_);
v_config_948_ = lean_ctor_get(v_pkg_947_, 6);
lean_inc_ref(v_config_948_);
v_name_949_ = lean_ctor_get(v_self_945_, 1);
lean_inc(v_name_949_);
lean_dec_ref(v_self_945_);
v_dir_950_ = lean_ctor_get(v_pkg_947_, 4);
lean_inc_ref(v_dir_950_);
lean_dec_ref(v_pkg_947_);
v_buildDir_951_ = lean_ctor_get(v_config_948_, 5);
lean_inc_ref(v_buildDir_951_);
v_irDir_952_ = lean_ctor_get(v_config_948_, 9);
lean_inc_ref(v_irDir_952_);
lean_dec_ref(v_config_948_);
v___x_953_ = ((lean_object*)(l_Lake_Module_coExportFile___closed__0));
v___x_954_ = l_System_FilePath_normalize(v_buildDir_951_);
v___x_955_ = l_Lake_joinRelative(v_dir_950_, v___x_954_);
v___x_956_ = l_System_FilePath_normalize(v_irDir_952_);
v___x_957_ = l_Lake_joinRelative(v___x_955_, v___x_956_);
v___x_958_ = l_Lean_modToFilePath(v___x_957_, v_name_949_, v___x_953_);
lean_dec_ref(v___x_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_coNoExportFile(lean_object* v_self_960_){
_start:
{
lean_object* v_lib_961_; lean_object* v_pkg_962_; lean_object* v_config_963_; lean_object* v_name_964_; lean_object* v_dir_965_; lean_object* v_buildDir_966_; lean_object* v_irDir_967_; lean_object* v___x_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; 
v_lib_961_ = lean_ctor_get(v_self_960_, 0);
v_pkg_962_ = lean_ctor_get(v_lib_961_, 0);
lean_inc_ref(v_pkg_962_);
v_config_963_ = lean_ctor_get(v_pkg_962_, 6);
lean_inc_ref(v_config_963_);
v_name_964_ = lean_ctor_get(v_self_960_, 1);
lean_inc(v_name_964_);
lean_dec_ref(v_self_960_);
v_dir_965_ = lean_ctor_get(v_pkg_962_, 4);
lean_inc_ref(v_dir_965_);
lean_dec_ref(v_pkg_962_);
v_buildDir_966_ = lean_ctor_get(v_config_963_, 5);
lean_inc_ref(v_buildDir_966_);
v_irDir_967_ = lean_ctor_get(v_config_963_, 9);
lean_inc_ref(v_irDir_967_);
lean_dec_ref(v_config_963_);
v___x_968_ = ((lean_object*)(l_Lake_Module_coNoExportFile___closed__0));
v___x_969_ = l_System_FilePath_normalize(v_buildDir_966_);
v___x_970_ = l_Lake_joinRelative(v_dir_965_, v___x_969_);
v___x_971_ = l_System_FilePath_normalize(v_irDir_967_);
v___x_972_ = l_Lake_joinRelative(v___x_970_, v___x_971_);
v___x_973_ = l_Lean_modToFilePath(v___x_972_, v_name_964_, v___x_968_);
lean_dec_ref(v___x_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcFile(lean_object* v_self_975_){
_start:
{
lean_object* v_lib_976_; lean_object* v_pkg_977_; lean_object* v_config_978_; lean_object* v_name_979_; lean_object* v_dir_980_; lean_object* v_buildDir_981_; lean_object* v_irDir_982_; lean_object* v___x_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; 
v_lib_976_ = lean_ctor_get(v_self_975_, 0);
v_pkg_977_ = lean_ctor_get(v_lib_976_, 0);
lean_inc_ref(v_pkg_977_);
v_config_978_ = lean_ctor_get(v_pkg_977_, 6);
lean_inc_ref(v_config_978_);
v_name_979_ = lean_ctor_get(v_self_975_, 1);
lean_inc(v_name_979_);
lean_dec_ref(v_self_975_);
v_dir_980_ = lean_ctor_get(v_pkg_977_, 4);
lean_inc_ref(v_dir_980_);
lean_dec_ref(v_pkg_977_);
v_buildDir_981_ = lean_ctor_get(v_config_978_, 5);
lean_inc_ref(v_buildDir_981_);
v_irDir_982_ = lean_ctor_get(v_config_978_, 9);
lean_inc_ref(v_irDir_982_);
lean_dec_ref(v_config_978_);
v___x_983_ = ((lean_object*)(l_Lake_Module_bcFile___closed__0));
v___x_984_ = l_System_FilePath_normalize(v_buildDir_981_);
v___x_985_ = l_Lake_joinRelative(v_dir_980_, v___x_984_);
v___x_986_ = l_System_FilePath_normalize(v_irDir_982_);
v___x_987_ = l_Lake_joinRelative(v___x_985_, v___x_986_);
v___x_988_ = l_Lean_modToFilePath(v___x_987_, v_name_979_, v___x_983_);
lean_dec_ref(v___x_987_);
return v___x_988_;
}
}
static uint8_t _init_l_Lake_Module_bcFile_x3f___closed__0(void){
_start:
{
lean_object* v___x_989_; uint8_t v___x_990_; 
v___x_989_ = lean_box(0);
v___x_990_ = lean_internal_has_llvm_backend(v___x_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcFile_x3f(lean_object* v_self_991_){
_start:
{
uint8_t v___x_992_; 
v___x_992_ = lean_uint8_once(&l_Lake_Module_bcFile_x3f___closed__0, &l_Lake_Module_bcFile_x3f___closed__0_once, _init_l_Lake_Module_bcFile_x3f___closed__0);
if (v___x_992_ == 0)
{
lean_object* v___x_993_; 
lean_dec_ref(v_self_991_);
v___x_993_ = lean_box(0);
return v___x_993_;
}
else
{
lean_object* v_lib_994_; lean_object* v_pkg_995_; lean_object* v_config_996_; lean_object* v_name_997_; lean_object* v_dir_998_; lean_object* v_buildDir_999_; lean_object* v_irDir_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; 
v_lib_994_ = lean_ctor_get(v_self_991_, 0);
v_pkg_995_ = lean_ctor_get(v_lib_994_, 0);
lean_inc_ref(v_pkg_995_);
v_config_996_ = lean_ctor_get(v_pkg_995_, 6);
lean_inc_ref(v_config_996_);
v_name_997_ = lean_ctor_get(v_self_991_, 1);
lean_inc(v_name_997_);
lean_dec_ref(v_self_991_);
v_dir_998_ = lean_ctor_get(v_pkg_995_, 4);
lean_inc_ref(v_dir_998_);
lean_dec_ref(v_pkg_995_);
v_buildDir_999_ = lean_ctor_get(v_config_996_, 5);
lean_inc_ref(v_buildDir_999_);
v_irDir_1000_ = lean_ctor_get(v_config_996_, 9);
lean_inc_ref(v_irDir_1000_);
lean_dec_ref(v_config_996_);
v___x_1001_ = ((lean_object*)(l_Lake_Module_bcFile___closed__0));
v___x_1002_ = l_System_FilePath_normalize(v_buildDir_999_);
v___x_1003_ = l_Lake_joinRelative(v_dir_998_, v___x_1002_);
v___x_1004_ = l_System_FilePath_normalize(v_irDir_1000_);
v___x_1005_ = l_Lake_joinRelative(v___x_1003_, v___x_1004_);
v___x_1006_ = l_Lean_modToFilePath(v___x_1005_, v_name_997_, v___x_1001_);
lean_dec_ref(v___x_1005_);
v___x_1007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1007_, 0, v___x_1006_);
return v___x_1007_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcoFile(lean_object* v_self_1009_){
_start:
{
lean_object* v_lib_1010_; lean_object* v_pkg_1011_; lean_object* v_config_1012_; lean_object* v_name_1013_; lean_object* v_dir_1014_; lean_object* v_buildDir_1015_; lean_object* v_irDir_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; 
v_lib_1010_ = lean_ctor_get(v_self_1009_, 0);
v_pkg_1011_ = lean_ctor_get(v_lib_1010_, 0);
lean_inc_ref(v_pkg_1011_);
v_config_1012_ = lean_ctor_get(v_pkg_1011_, 6);
lean_inc_ref(v_config_1012_);
v_name_1013_ = lean_ctor_get(v_self_1009_, 1);
lean_inc(v_name_1013_);
lean_dec_ref(v_self_1009_);
v_dir_1014_ = lean_ctor_get(v_pkg_1011_, 4);
lean_inc_ref(v_dir_1014_);
lean_dec_ref(v_pkg_1011_);
v_buildDir_1015_ = lean_ctor_get(v_config_1012_, 5);
lean_inc_ref(v_buildDir_1015_);
v_irDir_1016_ = lean_ctor_get(v_config_1012_, 9);
lean_inc_ref(v_irDir_1016_);
lean_dec_ref(v_config_1012_);
v___x_1017_ = ((lean_object*)(l_Lake_Module_bcoFile___closed__0));
v___x_1018_ = l_System_FilePath_normalize(v_buildDir_1015_);
v___x_1019_ = l_Lake_joinRelative(v_dir_1014_, v___x_1018_);
v___x_1020_ = l_System_FilePath_normalize(v_irDir_1016_);
v___x_1021_ = l_Lake_joinRelative(v___x_1019_, v___x_1020_);
v___x_1022_ = l_Lean_modToFilePath(v___x_1021_, v_name_1013_, v___x_1017_);
lean_dec_ref(v___x_1021_);
return v___x_1022_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_ltarFile(lean_object* v_self_1024_){
_start:
{
lean_object* v_lib_1025_; lean_object* v_pkg_1026_; lean_object* v_config_1027_; lean_object* v_name_1028_; lean_object* v_dir_1029_; lean_object* v_buildDir_1030_; lean_object* v_irDir_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; 
v_lib_1025_ = lean_ctor_get(v_self_1024_, 0);
v_pkg_1026_ = lean_ctor_get(v_lib_1025_, 0);
lean_inc_ref(v_pkg_1026_);
v_config_1027_ = lean_ctor_get(v_pkg_1026_, 6);
lean_inc_ref(v_config_1027_);
v_name_1028_ = lean_ctor_get(v_self_1024_, 1);
lean_inc(v_name_1028_);
lean_dec_ref(v_self_1024_);
v_dir_1029_ = lean_ctor_get(v_pkg_1026_, 4);
lean_inc_ref(v_dir_1029_);
lean_dec_ref(v_pkg_1026_);
v_buildDir_1030_ = lean_ctor_get(v_config_1027_, 5);
lean_inc_ref(v_buildDir_1030_);
v_irDir_1031_ = lean_ctor_get(v_config_1027_, 9);
lean_inc_ref(v_irDir_1031_);
lean_dec_ref(v_config_1027_);
v___x_1032_ = ((lean_object*)(l_Lake_Module_ltarFile___closed__0));
v___x_1033_ = l_System_FilePath_normalize(v_buildDir_1030_);
v___x_1034_ = l_Lake_joinRelative(v_dir_1029_, v___x_1033_);
v___x_1035_ = l_System_FilePath_normalize(v_irDir_1031_);
v___x_1036_ = l_Lake_joinRelative(v___x_1034_, v___x_1035_);
v___x_1037_ = l_Lean_modToFilePath(v___x_1036_, v_name_1028_, v___x_1032_);
lean_dec_ref(v___x_1036_);
return v___x_1037_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibName(lean_object* v_self_1040_){
_start:
{
lean_object* v_lib_1041_; lean_object* v_name_1042_; lean_object* v_pkg_1043_; lean_object* v___x_1044_; lean_object* v___x_1045_; 
v_lib_1041_ = lean_ctor_get(v_self_1040_, 0);
lean_inc_ref(v_lib_1041_);
v_name_1042_ = lean_ctor_get(v_self_1040_, 1);
lean_inc(v_name_1042_);
lean_dec_ref(v_self_1040_);
v_pkg_1043_ = lean_ctor_get(v_lib_1041_, 0);
lean_inc_ref(v_pkg_1043_);
lean_dec_ref(v_lib_1041_);
v___x_1044_ = l_Lake_Package_id_x3f(v_pkg_1043_);
v___x_1045_ = l_Lean_mkModuleInitializationStem(v_name_1042_, v___x_1044_);
lean_dec(v___x_1044_);
lean_dec(v_name_1042_);
return v___x_1045_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibFile(lean_object* v_self_1047_){
_start:
{
lean_object* v_lib_1048_; lean_object* v_pkg_1049_; lean_object* v_config_1050_; lean_object* v_name_1051_; lean_object* v_dir_1052_; lean_object* v_buildDir_1053_; lean_object* v_leanLibDir_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; 
v_lib_1048_ = lean_ctor_get(v_self_1047_, 0);
v_pkg_1049_ = lean_ctor_get(v_lib_1048_, 0);
lean_inc_ref(v_pkg_1049_);
v_config_1050_ = lean_ctor_get(v_pkg_1049_, 6);
v_name_1051_ = lean_ctor_get(v_self_1047_, 1);
lean_inc(v_name_1051_);
lean_dec_ref(v_self_1047_);
v_dir_1052_ = lean_ctor_get(v_pkg_1049_, 4);
v_buildDir_1053_ = lean_ctor_get(v_config_1050_, 5);
v_leanLibDir_1054_ = lean_ctor_get(v_config_1050_, 6);
lean_inc_ref(v_buildDir_1053_);
v___x_1055_ = l_System_FilePath_normalize(v_buildDir_1053_);
lean_inc_ref(v_dir_1052_);
v___x_1056_ = l_Lake_joinRelative(v_dir_1052_, v___x_1055_);
lean_inc_ref(v_leanLibDir_1054_);
v___x_1057_ = l_System_FilePath_normalize(v_leanLibDir_1054_);
v___x_1058_ = l_Lake_joinRelative(v___x_1056_, v___x_1057_);
v___x_1059_ = l_Lake_Package_id_x3f(v_pkg_1049_);
v___x_1060_ = l_Lean_mkModuleInitializationStem(v_name_1051_, v___x_1059_);
lean_dec(v___x_1059_);
lean_dec(v_name_1051_);
v___x_1061_ = ((lean_object*)(l_Lake_Module_dynlibFile___closed__0));
v___x_1062_ = lean_string_append(v___x_1060_, v___x_1061_);
v___x_1063_ = l_Lake_sharedLibExt;
v___x_1064_ = lean_string_append(v___x_1062_, v___x_1063_);
v___x_1065_ = l_Lake_joinRelative(v___x_1058_, v___x_1064_);
return v___x_1065_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions(lean_object* v_self_1066_){
_start:
{
lean_object* v_lib_1067_; lean_object* v_pkg_1068_; lean_object* v_config_1069_; lean_object* v_toLeanConfig_1070_; lean_object* v_config_1071_; lean_object* v_toLeanConfig_1072_; uint8_t v_buildType_1073_; lean_object* v_leanOptions_1074_; lean_object* v_moreServerOptions_1075_; uint8_t v_buildType_1076_; lean_object* v_leanOptions_1077_; lean_object* v_moreServerOptions_1078_; lean_object* v___x_1079_; uint8_t v___y_1081_; uint8_t v___x_1089_; 
v_lib_1067_ = lean_ctor_get(v_self_1066_, 0);
v_pkg_1068_ = lean_ctor_get(v_lib_1067_, 0);
v_config_1069_ = lean_ctor_get(v_pkg_1068_, 6);
v_toLeanConfig_1070_ = lean_ctor_get(v_config_1069_, 1);
v_config_1071_ = lean_ctor_get(v_lib_1067_, 2);
v_toLeanConfig_1072_ = lean_ctor_get(v_config_1071_, 0);
v_buildType_1073_ = lean_ctor_get_uint8(v_toLeanConfig_1070_, sizeof(void*)*13);
v_leanOptions_1074_ = lean_ctor_get(v_toLeanConfig_1070_, 0);
v_moreServerOptions_1075_ = lean_ctor_get(v_toLeanConfig_1070_, 4);
v_buildType_1076_ = lean_ctor_get_uint8(v_toLeanConfig_1072_, sizeof(void*)*13);
v_leanOptions_1077_ = lean_ctor_get(v_toLeanConfig_1072_, 0);
v_moreServerOptions_1078_ = lean_ctor_get(v_toLeanConfig_1072_, 4);
v___x_1079_ = lean_box(1);
v___x_1089_ = l_Lake_instOrdBuildType_ord(v_buildType_1073_, v_buildType_1076_);
if (v___x_1089_ == 2)
{
v___y_1081_ = v_buildType_1076_;
goto v___jp_1080_;
}
else
{
v___y_1081_ = v_buildType_1073_;
goto v___jp_1080_;
}
v___jp_1080_:
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v___x_1082_ = l_Lake_BuildType_leanOptions(v___y_1081_);
v___x_1083_ = l_Lean_LeanOptions_append(v___x_1079_, v___x_1082_);
v___x_1084_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1074_);
v___x_1085_ = l_Lean_LeanOptions_appendArray(v___x_1084_, v_moreServerOptions_1075_);
v___x_1086_ = l_Lean_LeanOptions_append(v___x_1083_, v___x_1085_);
v___x_1087_ = l_Lean_LeanOptions_appendArray(v___x_1086_, v_leanOptions_1077_);
v___x_1088_ = l_Lean_LeanOptions_appendArray(v___x_1087_, v_moreServerOptions_1078_);
return v___x_1088_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions___boxed(lean_object* v_self_1090_){
_start:
{
lean_object* v_res_1091_; 
v_res_1091_ = l_Lake_Module_serverOptions(v_self_1090_);
lean_dec_ref(v_self_1090_);
return v_res_1091_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_buildType(lean_object* v_self_1092_){
_start:
{
lean_object* v_lib_1093_; lean_object* v_pkg_1094_; lean_object* v_config_1095_; lean_object* v_toLeanConfig_1096_; lean_object* v_config_1097_; lean_object* v_toLeanConfig_1098_; uint8_t v_buildType_1099_; uint8_t v_buildType_1100_; uint8_t v___x_1101_; 
v_lib_1093_ = lean_ctor_get(v_self_1092_, 0);
v_pkg_1094_ = lean_ctor_get(v_lib_1093_, 0);
v_config_1095_ = lean_ctor_get(v_pkg_1094_, 6);
v_toLeanConfig_1096_ = lean_ctor_get(v_config_1095_, 1);
v_config_1097_ = lean_ctor_get(v_lib_1093_, 2);
v_toLeanConfig_1098_ = lean_ctor_get(v_config_1097_, 0);
v_buildType_1099_ = lean_ctor_get_uint8(v_toLeanConfig_1096_, sizeof(void*)*13);
v_buildType_1100_ = lean_ctor_get_uint8(v_toLeanConfig_1098_, sizeof(void*)*13);
v___x_1101_ = l_Lake_instOrdBuildType_ord(v_buildType_1099_, v_buildType_1100_);
if (v___x_1101_ == 2)
{
return v_buildType_1100_;
}
else
{
return v_buildType_1099_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_buildType___boxed(lean_object* v_self_1102_){
_start:
{
uint8_t v_res_1103_; lean_object* v_r_1104_; 
v_res_1103_ = l_Lake_Module_buildType(v_self_1102_);
lean_dec_ref(v_self_1102_);
v_r_1104_ = lean_box(v_res_1103_);
return v_r_1104_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_backend(lean_object* v_self_1105_){
_start:
{
lean_object* v_lib_1106_; lean_object* v_config_1107_; lean_object* v_toLeanConfig_1108_; lean_object* v_pkg_1109_; lean_object* v_config_1110_; lean_object* v_toLeanConfig_1111_; uint8_t v_backend_1112_; uint8_t v_backend_1113_; uint8_t v___x_1114_; 
v_lib_1106_ = lean_ctor_get(v_self_1105_, 0);
v_config_1107_ = lean_ctor_get(v_lib_1106_, 2);
v_toLeanConfig_1108_ = lean_ctor_get(v_config_1107_, 0);
v_pkg_1109_ = lean_ctor_get(v_lib_1106_, 0);
v_config_1110_ = lean_ctor_get(v_pkg_1109_, 6);
v_toLeanConfig_1111_ = lean_ctor_get(v_config_1110_, 1);
v_backend_1112_ = lean_ctor_get_uint8(v_toLeanConfig_1108_, sizeof(void*)*13 + 1);
v_backend_1113_ = lean_ctor_get_uint8(v_toLeanConfig_1111_, sizeof(void*)*13 + 1);
v___x_1114_ = l_Lake_Backend_orPreferLeft(v_backend_1112_, v_backend_1113_);
return v___x_1114_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_backend___boxed(lean_object* v_self_1115_){
_start:
{
uint8_t v_res_1116_; lean_object* v_r_1117_; 
v_res_1116_ = l_Lake_Module_backend(v_self_1115_);
lean_dec_ref(v_self_1115_);
v_r_1117_ = lean_box(v_res_1116_);
return v_r_1117_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_allowImportAll(lean_object* v_self_1118_){
_start:
{
lean_object* v_lib_1119_; lean_object* v_config_1120_; uint8_t v_allowImportAll_1121_; 
v_lib_1119_ = lean_ctor_get(v_self_1118_, 0);
v_config_1120_ = lean_ctor_get(v_lib_1119_, 2);
v_allowImportAll_1121_ = lean_ctor_get_uint8(v_config_1120_, sizeof(void*)*9 + 3);
if (v_allowImportAll_1121_ == 0)
{
lean_object* v_pkg_1122_; lean_object* v_config_1123_; uint8_t v_allowImportAll_1124_; 
v_pkg_1122_ = lean_ctor_get(v_lib_1119_, 0);
v_config_1123_ = lean_ctor_get(v_pkg_1122_, 6);
v_allowImportAll_1124_ = lean_ctor_get_uint8(v_config_1123_, sizeof(void*)*29 + 5);
return v_allowImportAll_1124_;
}
else
{
return v_allowImportAll_1121_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_allowImportAll___boxed(lean_object* v_self_1125_){
_start:
{
uint8_t v_res_1126_; lean_object* v_r_1127_; 
v_res_1126_ = l_Lake_Module_allowImportAll(v_self_1125_);
lean_dec_ref(v_self_1125_);
v_r_1127_ = lean_box(v_res_1126_);
return v_r_1127_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_requiresModuleSystem(lean_object* v_self_1128_){
_start:
{
lean_object* v_lib_1129_; lean_object* v_config_1130_; lean_object* v_toLeanConfig_1131_; uint8_t v_requiresModuleSystem_1132_; 
v_lib_1129_ = lean_ctor_get(v_self_1128_, 0);
v_config_1130_ = lean_ctor_get(v_lib_1129_, 2);
v_toLeanConfig_1131_ = lean_ctor_get(v_config_1130_, 0);
v_requiresModuleSystem_1132_ = lean_ctor_get_uint8(v_toLeanConfig_1131_, sizeof(void*)*13 + 3);
if (v_requiresModuleSystem_1132_ == 0)
{
lean_object* v_pkg_1133_; lean_object* v_config_1134_; lean_object* v_toLeanConfig_1135_; uint8_t v_requiresModuleSystem_1136_; 
v_pkg_1133_ = lean_ctor_get(v_lib_1129_, 0);
v_config_1134_ = lean_ctor_get(v_pkg_1133_, 6);
v_toLeanConfig_1135_ = lean_ctor_get(v_config_1134_, 1);
v_requiresModuleSystem_1136_ = lean_ctor_get_uint8(v_toLeanConfig_1135_, sizeof(void*)*13 + 3);
return v_requiresModuleSystem_1136_;
}
else
{
return v_requiresModuleSystem_1132_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_requiresModuleSystem___boxed(lean_object* v_self_1137_){
_start:
{
uint8_t v_res_1138_; lean_object* v_r_1139_; 
v_res_1138_ = l_Lake_Module_requiresModuleSystem(v_self_1137_);
lean_dec_ref(v_self_1137_);
v_r_1139_ = lean_box(v_res_1138_);
return v_r_1139_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_allowNonModules(lean_object* v_self_1140_){
_start:
{
lean_object* v_lib_1141_; lean_object* v_config_1142_; lean_object* v_toLeanConfig_1143_; uint8_t v_allowNonModules_1144_; 
v_lib_1141_ = lean_ctor_get(v_self_1140_, 0);
v_config_1142_ = lean_ctor_get(v_lib_1141_, 2);
v_toLeanConfig_1143_ = lean_ctor_get(v_config_1142_, 0);
v_allowNonModules_1144_ = lean_ctor_get_uint8(v_toLeanConfig_1143_, sizeof(void*)*13 + 4);
if (v_allowNonModules_1144_ == 0)
{
lean_object* v_pkg_1145_; lean_object* v_config_1146_; lean_object* v_toLeanConfig_1147_; uint8_t v_allowNonModules_1148_; 
v_pkg_1145_ = lean_ctor_get(v_lib_1141_, 0);
v_config_1146_ = lean_ctor_get(v_pkg_1145_, 6);
v_toLeanConfig_1147_ = lean_ctor_get(v_config_1146_, 1);
v_allowNonModules_1148_ = lean_ctor_get_uint8(v_toLeanConfig_1147_, sizeof(void*)*13 + 4);
return v_allowNonModules_1148_;
}
else
{
return v_allowNonModules_1144_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_allowNonModules___boxed(lean_object* v_self_1149_){
_start:
{
uint8_t v_res_1150_; lean_object* v_r_1151_; 
v_res_1150_ = l_Lake_Module_allowNonModules(v_self_1149_);
lean_dec_ref(v_self_1149_);
v_r_1151_ = lean_box(v_res_1150_);
return v_r_1151_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibs(lean_object* v_self_1152_){
_start:
{
lean_object* v_lib_1153_; lean_object* v_pkg_1154_; lean_object* v_config_1155_; lean_object* v_toLeanConfig_1156_; lean_object* v_config_1157_; lean_object* v_toLeanConfig_1158_; lean_object* v_dynlibs_1159_; lean_object* v_dynlibs_1160_; lean_object* v___x_1161_; 
v_lib_1153_ = lean_ctor_get(v_self_1152_, 0);
lean_inc_ref(v_lib_1153_);
lean_dec_ref(v_self_1152_);
v_pkg_1154_ = lean_ctor_get(v_lib_1153_, 0);
v_config_1155_ = lean_ctor_get(v_pkg_1154_, 6);
v_toLeanConfig_1156_ = lean_ctor_get(v_config_1155_, 1);
lean_inc_ref(v_toLeanConfig_1156_);
v_config_1157_ = lean_ctor_get(v_lib_1153_, 2);
lean_inc(v_config_1157_);
lean_dec_ref(v_lib_1153_);
v_toLeanConfig_1158_ = lean_ctor_get(v_config_1157_, 0);
lean_inc_ref(v_toLeanConfig_1158_);
lean_dec(v_config_1157_);
v_dynlibs_1159_ = lean_ctor_get(v_toLeanConfig_1156_, 11);
lean_inc_ref(v_dynlibs_1159_);
lean_dec_ref(v_toLeanConfig_1156_);
v_dynlibs_1160_ = lean_ctor_get(v_toLeanConfig_1158_, 11);
lean_inc_ref(v_dynlibs_1160_);
lean_dec_ref(v_toLeanConfig_1158_);
v___x_1161_ = l_Array_append___redArg(v_dynlibs_1159_, v_dynlibs_1160_);
lean_dec_ref(v_dynlibs_1160_);
return v___x_1161_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_plugins(lean_object* v_self_1162_){
_start:
{
lean_object* v_lib_1163_; lean_object* v_pkg_1164_; lean_object* v_config_1165_; lean_object* v_toLeanConfig_1166_; lean_object* v_config_1167_; lean_object* v_toLeanConfig_1168_; lean_object* v_plugins_1169_; lean_object* v_plugins_1170_; lean_object* v___x_1171_; 
v_lib_1163_ = lean_ctor_get(v_self_1162_, 0);
lean_inc_ref(v_lib_1163_);
lean_dec_ref(v_self_1162_);
v_pkg_1164_ = lean_ctor_get(v_lib_1163_, 0);
v_config_1165_ = lean_ctor_get(v_pkg_1164_, 6);
v_toLeanConfig_1166_ = lean_ctor_get(v_config_1165_, 1);
lean_inc_ref(v_toLeanConfig_1166_);
v_config_1167_ = lean_ctor_get(v_lib_1163_, 2);
lean_inc(v_config_1167_);
lean_dec_ref(v_lib_1163_);
v_toLeanConfig_1168_ = lean_ctor_get(v_config_1167_, 0);
lean_inc_ref(v_toLeanConfig_1168_);
lean_dec(v_config_1167_);
v_plugins_1169_ = lean_ctor_get(v_toLeanConfig_1166_, 12);
lean_inc_ref(v_plugins_1169_);
lean_dec_ref(v_toLeanConfig_1166_);
v_plugins_1170_ = lean_ctor_get(v_toLeanConfig_1168_, 12);
lean_inc_ref(v_plugins_1170_);
lean_dec_ref(v_toLeanConfig_1168_);
v___x_1171_ = l_Array_append___redArg(v_plugins_1169_, v_plugins_1170_);
lean_dec_ref(v_plugins_1170_);
return v___x_1171_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions(lean_object* v_self_1172_){
_start:
{
lean_object* v_lib_1173_; lean_object* v_pkg_1174_; lean_object* v_config_1175_; lean_object* v_toLeanConfig_1176_; lean_object* v_config_1177_; lean_object* v_toLeanConfig_1178_; uint8_t v_buildType_1179_; lean_object* v_leanOptions_1180_; uint8_t v_buildType_1181_; lean_object* v_leanOptions_1182_; uint8_t v___y_1184_; uint8_t v___x_1189_; 
v_lib_1173_ = lean_ctor_get(v_self_1172_, 0);
v_pkg_1174_ = lean_ctor_get(v_lib_1173_, 0);
v_config_1175_ = lean_ctor_get(v_pkg_1174_, 6);
v_toLeanConfig_1176_ = lean_ctor_get(v_config_1175_, 1);
v_config_1177_ = lean_ctor_get(v_lib_1173_, 2);
v_toLeanConfig_1178_ = lean_ctor_get(v_config_1177_, 0);
v_buildType_1179_ = lean_ctor_get_uint8(v_toLeanConfig_1176_, sizeof(void*)*13);
v_leanOptions_1180_ = lean_ctor_get(v_toLeanConfig_1176_, 0);
v_buildType_1181_ = lean_ctor_get_uint8(v_toLeanConfig_1178_, sizeof(void*)*13);
v_leanOptions_1182_ = lean_ctor_get(v_toLeanConfig_1178_, 0);
v___x_1189_ = l_Lake_instOrdBuildType_ord(v_buildType_1179_, v_buildType_1181_);
if (v___x_1189_ == 2)
{
v___y_1184_ = v_buildType_1181_;
goto v___jp_1183_;
}
else
{
v___y_1184_ = v_buildType_1179_;
goto v___jp_1183_;
}
v___jp_1183_:
{
lean_object* v___x_1185_; lean_object* v___x_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1185_ = l_Lake_BuildType_leanOptions(v___y_1184_);
v___x_1186_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1180_);
v___x_1187_ = l_Lean_LeanOptions_append(v___x_1185_, v___x_1186_);
v___x_1188_ = l_Lean_LeanOptions_appendArray(v___x_1187_, v_leanOptions_1182_);
return v___x_1188_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions___boxed(lean_object* v_self_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l_Lake_Module_leanOptions(v_self_1190_);
lean_dec_ref(v_self_1190_);
return v_res_1191_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_postponeCompile(lean_object* v_self_1192_){
_start:
{
lean_object* v___x_1193_; lean_object* v_lib_1194_; lean_object* v_pkg_1195_; lean_object* v_config_1196_; lean_object* v_toLeanConfig_1197_; lean_object* v_config_1198_; lean_object* v_toLeanConfig_1199_; uint8_t v_buildType_1200_; lean_object* v_leanOptions_1201_; uint8_t v_buildType_1202_; lean_object* v_leanOptions_1203_; uint8_t v___y_1205_; uint8_t v___x_1214_; 
v___x_1193_ = l_Lean_KVMap_instValueBool;
v_lib_1194_ = lean_ctor_get(v_self_1192_, 0);
v_pkg_1195_ = lean_ctor_get(v_lib_1194_, 0);
v_config_1196_ = lean_ctor_get(v_pkg_1195_, 6);
v_toLeanConfig_1197_ = lean_ctor_get(v_config_1196_, 1);
v_config_1198_ = lean_ctor_get(v_lib_1194_, 2);
v_toLeanConfig_1199_ = lean_ctor_get(v_config_1198_, 0);
v_buildType_1200_ = lean_ctor_get_uint8(v_toLeanConfig_1197_, sizeof(void*)*13);
v_leanOptions_1201_ = lean_ctor_get(v_toLeanConfig_1197_, 0);
v_buildType_1202_ = lean_ctor_get_uint8(v_toLeanConfig_1199_, sizeof(void*)*13);
v_leanOptions_1203_ = lean_ctor_get(v_toLeanConfig_1199_, 0);
v___x_1214_ = l_Lake_instOrdBuildType_ord(v_buildType_1200_, v_buildType_1202_);
if (v___x_1214_ == 2)
{
v___y_1205_ = v_buildType_1202_;
goto v___jp_1204_;
}
else
{
v___y_1205_ = v_buildType_1200_;
goto v___jp_1204_;
}
v___jp_1204_:
{
lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
v___x_1206_ = l_Lake_BuildType_leanOptions(v___y_1205_);
v___x_1207_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1201_);
v___x_1208_ = l_Lean_LeanOptions_append(v___x_1206_, v___x_1207_);
v___x_1209_ = l_Lean_LeanOptions_appendArray(v___x_1208_, v_leanOptions_1203_);
v___x_1210_ = l_Lean_LeanOptions_toOptions(v___x_1209_);
v___x_1211_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_1212_ = l_Lean_Option_get___redArg(v___x_1193_, v___x_1210_, v___x_1211_);
lean_dec_ref(v___x_1210_);
v___x_1213_ = lean_unbox(v___x_1212_);
lean_dec(v___x_1212_);
return v___x_1213_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_postponeCompile___boxed(lean_object* v_self_1215_){
_start:
{
uint8_t v_res_1216_; lean_object* v_r_1217_; 
v_res_1216_ = l_Lake_Module_postponeCompile(v_self_1215_);
lean_dec_ref(v_self_1215_);
v_r_1217_ = lean_box(v_res_1216_);
return v_r_1217_;
}
}
static lean_object* _init_l_Lake_Module_leanArgs___closed__0(void){
_start:
{
lean_object* v___x_1218_; 
v___x_1218_ = l_Lake_BuildType_leanArgs___redArg();
return v___x_1218_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs(lean_object* v_self_1219_){
_start:
{
lean_object* v_lib_1220_; lean_object* v_pkg_1221_; lean_object* v_config_1222_; lean_object* v_toLeanConfig_1223_; lean_object* v_config_1224_; lean_object* v_toLeanConfig_1225_; lean_object* v_moreLeanArgs_1226_; lean_object* v_moreLeanArgs_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; lean_object* v___x_1230_; 
v_lib_1220_ = lean_ctor_get(v_self_1219_, 0);
v_pkg_1221_ = lean_ctor_get(v_lib_1220_, 0);
v_config_1222_ = lean_ctor_get(v_pkg_1221_, 6);
v_toLeanConfig_1223_ = lean_ctor_get(v_config_1222_, 1);
v_config_1224_ = lean_ctor_get(v_lib_1220_, 2);
v_toLeanConfig_1225_ = lean_ctor_get(v_config_1224_, 0);
v_moreLeanArgs_1226_ = lean_ctor_get(v_toLeanConfig_1223_, 1);
v_moreLeanArgs_1227_ = lean_ctor_get(v_toLeanConfig_1225_, 1);
v___x_1228_ = lean_obj_once(&l_Lake_Module_leanArgs___closed__0, &l_Lake_Module_leanArgs___closed__0_once, _init_l_Lake_Module_leanArgs___closed__0);
v___x_1229_ = l_Array_append___redArg(v___x_1228_, v_moreLeanArgs_1226_);
v___x_1230_ = l_Array_append___redArg(v___x_1229_, v_moreLeanArgs_1227_);
return v___x_1230_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs___boxed(lean_object* v_self_1231_){
_start:
{
lean_object* v_res_1232_; 
v_res_1232_ = l_Lake_Module_leanArgs(v_self_1231_);
lean_dec_ref(v_self_1231_);
return v_res_1232_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLeanArgs(lean_object* v_self_1233_){
_start:
{
lean_object* v_lib_1234_; lean_object* v_pkg_1235_; lean_object* v_config_1236_; lean_object* v_toLeanConfig_1237_; lean_object* v_config_1238_; lean_object* v_toLeanConfig_1239_; lean_object* v_weakLeanArgs_1240_; lean_object* v_weakLeanArgs_1241_; lean_object* v___x_1242_; 
v_lib_1234_ = lean_ctor_get(v_self_1233_, 0);
lean_inc_ref(v_lib_1234_);
lean_dec_ref(v_self_1233_);
v_pkg_1235_ = lean_ctor_get(v_lib_1234_, 0);
v_config_1236_ = lean_ctor_get(v_pkg_1235_, 6);
v_toLeanConfig_1237_ = lean_ctor_get(v_config_1236_, 1);
lean_inc_ref(v_toLeanConfig_1237_);
v_config_1238_ = lean_ctor_get(v_lib_1234_, 2);
lean_inc(v_config_1238_);
lean_dec_ref(v_lib_1234_);
v_toLeanConfig_1239_ = lean_ctor_get(v_config_1238_, 0);
lean_inc_ref(v_toLeanConfig_1239_);
lean_dec(v_config_1238_);
v_weakLeanArgs_1240_ = lean_ctor_get(v_toLeanConfig_1237_, 2);
lean_inc_ref(v_weakLeanArgs_1240_);
lean_dec_ref(v_toLeanConfig_1237_);
v_weakLeanArgs_1241_ = lean_ctor_get(v_toLeanConfig_1239_, 2);
lean_inc_ref(v_weakLeanArgs_1241_);
lean_dec_ref(v_toLeanConfig_1239_);
v___x_1242_ = l_Array_append___redArg(v_weakLeanArgs_1240_, v_weakLeanArgs_1241_);
lean_dec_ref(v_weakLeanArgs_1241_);
return v___x_1242_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs(lean_object* v_self_1243_){
_start:
{
lean_object* v_lib_1244_; lean_object* v_pkg_1245_; lean_object* v_config_1246_; lean_object* v_toLeanConfig_1247_; lean_object* v_config_1248_; lean_object* v_toLeanConfig_1249_; uint8_t v_buildType_1250_; lean_object* v_moreLeancArgs_1251_; uint8_t v_buildType_1252_; lean_object* v_moreLeancArgs_1253_; uint8_t v___y_1255_; uint8_t v___x_1259_; 
v_lib_1244_ = lean_ctor_get(v_self_1243_, 0);
v_pkg_1245_ = lean_ctor_get(v_lib_1244_, 0);
v_config_1246_ = lean_ctor_get(v_pkg_1245_, 6);
v_toLeanConfig_1247_ = lean_ctor_get(v_config_1246_, 1);
v_config_1248_ = lean_ctor_get(v_lib_1244_, 2);
v_toLeanConfig_1249_ = lean_ctor_get(v_config_1248_, 0);
v_buildType_1250_ = lean_ctor_get_uint8(v_toLeanConfig_1247_, sizeof(void*)*13);
v_moreLeancArgs_1251_ = lean_ctor_get(v_toLeanConfig_1247_, 3);
v_buildType_1252_ = lean_ctor_get_uint8(v_toLeanConfig_1249_, sizeof(void*)*13);
v_moreLeancArgs_1253_ = lean_ctor_get(v_toLeanConfig_1249_, 3);
v___x_1259_ = l_Lake_instOrdBuildType_ord(v_buildType_1250_, v_buildType_1252_);
if (v___x_1259_ == 2)
{
v___y_1255_ = v_buildType_1252_;
goto v___jp_1254_;
}
else
{
v___y_1255_ = v_buildType_1250_;
goto v___jp_1254_;
}
v___jp_1254_:
{
lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1256_ = l_Lake_BuildType_leancArgs(v___y_1255_);
v___x_1257_ = l_Array_append___redArg(v___x_1256_, v_moreLeancArgs_1251_);
v___x_1258_ = l_Array_append___redArg(v___x_1257_, v_moreLeancArgs_1253_);
return v___x_1258_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs___boxed(lean_object* v_self_1260_){
_start:
{
lean_object* v_res_1261_; 
v_res_1261_ = l_Lake_Module_leancArgs(v_self_1260_);
lean_dec_ref(v_self_1260_);
return v_res_1261_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLeancArgs(lean_object* v_self_1262_){
_start:
{
lean_object* v_lib_1263_; lean_object* v_pkg_1264_; lean_object* v_config_1265_; lean_object* v_toLeanConfig_1266_; lean_object* v_config_1267_; lean_object* v_toLeanConfig_1268_; lean_object* v_weakLeancArgs_1269_; lean_object* v_weakLeancArgs_1270_; lean_object* v___x_1271_; 
v_lib_1263_ = lean_ctor_get(v_self_1262_, 0);
lean_inc_ref(v_lib_1263_);
lean_dec_ref(v_self_1262_);
v_pkg_1264_ = lean_ctor_get(v_lib_1263_, 0);
v_config_1265_ = lean_ctor_get(v_pkg_1264_, 6);
v_toLeanConfig_1266_ = lean_ctor_get(v_config_1265_, 1);
lean_inc_ref(v_toLeanConfig_1266_);
v_config_1267_ = lean_ctor_get(v_lib_1263_, 2);
lean_inc(v_config_1267_);
lean_dec_ref(v_lib_1263_);
v_toLeanConfig_1268_ = lean_ctor_get(v_config_1267_, 0);
lean_inc_ref(v_toLeanConfig_1268_);
lean_dec(v_config_1267_);
v_weakLeancArgs_1269_ = lean_ctor_get(v_toLeanConfig_1266_, 5);
lean_inc_ref(v_weakLeancArgs_1269_);
lean_dec_ref(v_toLeanConfig_1266_);
v_weakLeancArgs_1270_ = lean_ctor_get(v_toLeanConfig_1268_, 5);
lean_inc_ref(v_weakLeancArgs_1270_);
lean_dec_ref(v_toLeanConfig_1268_);
v___x_1271_ = l_Array_append___redArg(v_weakLeancArgs_1269_, v_weakLeancArgs_1270_);
lean_dec_ref(v_weakLeancArgs_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_linkArgs(lean_object* v_self_1272_){
_start:
{
lean_object* v_lib_1273_; lean_object* v_pkg_1274_; lean_object* v_config_1275_; lean_object* v_toLeanConfig_1276_; lean_object* v_config_1277_; lean_object* v_toLeanConfig_1278_; lean_object* v_moreLinkArgs_1279_; lean_object* v_moreLinkArgs_1280_; lean_object* v___x_1281_; 
v_lib_1273_ = lean_ctor_get(v_self_1272_, 0);
lean_inc_ref(v_lib_1273_);
lean_dec_ref(v_self_1272_);
v_pkg_1274_ = lean_ctor_get(v_lib_1273_, 0);
v_config_1275_ = lean_ctor_get(v_pkg_1274_, 6);
v_toLeanConfig_1276_ = lean_ctor_get(v_config_1275_, 1);
lean_inc_ref(v_toLeanConfig_1276_);
v_config_1277_ = lean_ctor_get(v_lib_1273_, 2);
lean_inc(v_config_1277_);
lean_dec_ref(v_lib_1273_);
v_toLeanConfig_1278_ = lean_ctor_get(v_config_1277_, 0);
lean_inc_ref(v_toLeanConfig_1278_);
lean_dec(v_config_1277_);
v_moreLinkArgs_1279_ = lean_ctor_get(v_toLeanConfig_1276_, 8);
lean_inc_ref(v_moreLinkArgs_1279_);
lean_dec_ref(v_toLeanConfig_1276_);
v_moreLinkArgs_1280_ = lean_ctor_get(v_toLeanConfig_1278_, 8);
lean_inc_ref(v_moreLinkArgs_1280_);
lean_dec_ref(v_toLeanConfig_1278_);
v___x_1281_ = l_Array_append___redArg(v_moreLinkArgs_1279_, v_moreLinkArgs_1280_);
lean_dec_ref(v_moreLinkArgs_1280_);
return v___x_1281_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLinkArgs(lean_object* v_self_1282_){
_start:
{
lean_object* v_lib_1283_; lean_object* v_pkg_1284_; lean_object* v_config_1285_; lean_object* v_toLeanConfig_1286_; lean_object* v_config_1287_; lean_object* v_toLeanConfig_1288_; lean_object* v_weakLinkArgs_1289_; lean_object* v_weakLinkArgs_1290_; lean_object* v___x_1291_; 
v_lib_1283_ = lean_ctor_get(v_self_1282_, 0);
lean_inc_ref(v_lib_1283_);
lean_dec_ref(v_self_1282_);
v_pkg_1284_ = lean_ctor_get(v_lib_1283_, 0);
v_config_1285_ = lean_ctor_get(v_pkg_1284_, 6);
v_toLeanConfig_1286_ = lean_ctor_get(v_config_1285_, 1);
lean_inc_ref(v_toLeanConfig_1286_);
v_config_1287_ = lean_ctor_get(v_lib_1283_, 2);
lean_inc(v_config_1287_);
lean_dec_ref(v_lib_1283_);
v_toLeanConfig_1288_ = lean_ctor_get(v_config_1287_, 0);
lean_inc_ref(v_toLeanConfig_1288_);
lean_dec(v_config_1287_);
v_weakLinkArgs_1289_ = lean_ctor_get(v_toLeanConfig_1286_, 9);
lean_inc_ref(v_weakLinkArgs_1289_);
lean_dec_ref(v_toLeanConfig_1286_);
v_weakLinkArgs_1290_ = lean_ctor_get(v_toLeanConfig_1288_, 9);
lean_inc_ref(v_weakLinkArgs_1290_);
lean_dec_ref(v_toLeanConfig_1288_);
v___x_1291_ = l_Array_append___redArg(v_weakLinkArgs_1289_, v_weakLinkArgs_1290_);
lean_dec_ref(v_weakLinkArgs_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanIncludeDir_x3f(lean_object* v_self_1293_){
_start:
{
lean_object* v_lib_1294_; lean_object* v_pkg_1295_; lean_object* v_config_1296_; uint8_t v_bootstrap_1297_; 
v_lib_1294_ = lean_ctor_get(v_self_1293_, 0);
lean_inc_ref(v_lib_1294_);
lean_dec_ref(v_self_1293_);
v_pkg_1295_ = lean_ctor_get(v_lib_1294_, 0);
lean_inc_ref(v_pkg_1295_);
lean_dec_ref(v_lib_1294_);
v_config_1296_ = lean_ctor_get(v_pkg_1295_, 6);
lean_inc_ref(v_config_1296_);
v_bootstrap_1297_ = lean_ctor_get_uint8(v_config_1296_, sizeof(void*)*29);
if (v_bootstrap_1297_ == 0)
{
lean_object* v___x_1298_; 
lean_dec_ref(v_config_1296_);
lean_dec_ref(v_pkg_1295_);
v___x_1298_ = lean_box(0);
return v___x_1298_;
}
else
{
lean_object* v_dir_1299_; lean_object* v_buildDir_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; 
v_dir_1299_ = lean_ctor_get(v_pkg_1295_, 4);
lean_inc_ref(v_dir_1299_);
lean_dec_ref(v_pkg_1295_);
v_buildDir_1300_ = lean_ctor_get(v_config_1296_, 5);
lean_inc_ref(v_buildDir_1300_);
lean_dec_ref(v_config_1296_);
v___x_1301_ = l_System_FilePath_normalize(v_buildDir_1300_);
v___x_1302_ = l_Lake_joinRelative(v_dir_1299_, v___x_1301_);
v___x_1303_ = ((lean_object*)(l_Lake_Module_leanIncludeDir_x3f___closed__0));
v___x_1304_ = l_Lake_joinRelative(v___x_1302_, v___x_1303_);
v___x_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1305_, 0, v___x_1304_);
return v___x_1305_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent(lean_object* v_self_1306_){
_start:
{
lean_object* v_lib_1307_; lean_object* v_config_1308_; lean_object* v_toLeanConfig_1309_; lean_object* v_platformIndependent_1310_; 
v_lib_1307_ = lean_ctor_get(v_self_1306_, 0);
v_config_1308_ = lean_ctor_get(v_lib_1307_, 2);
v_toLeanConfig_1309_ = lean_ctor_get(v_config_1308_, 0);
v_platformIndependent_1310_ = lean_ctor_get(v_toLeanConfig_1309_, 10);
if (!lean_is_scalar(v_platformIndependent_1310_))
{
lean_inc_ref(v_platformIndependent_1310_);
return v_platformIndependent_1310_;
}
else
{
lean_object* v_pkg_1311_; lean_object* v_config_1312_; lean_object* v_toLeanConfig_1313_; lean_object* v_platformIndependent_1314_; 
v_pkg_1311_ = lean_ctor_get(v_lib_1307_, 0);
v_config_1312_ = lean_ctor_get(v_pkg_1311_, 6);
v_toLeanConfig_1313_ = lean_ctor_get(v_config_1312_, 1);
v_platformIndependent_1314_ = lean_ctor_get(v_toLeanConfig_1313_, 10);
lean_inc(v_platformIndependent_1314_);
return v_platformIndependent_1314_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent___boxed(lean_object* v_self_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l_Lake_Module_platformIndependent(v_self_1315_);
lean_dec_ref(v_self_1315_);
return v_res_1316_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompileImports(lean_object* v_self_1317_){
_start:
{
lean_object* v_lib_1318_; lean_object* v_pkg_1319_; lean_object* v_config_1320_; uint8_t v_precompileModules_1321_; 
v_lib_1318_ = lean_ctor_get(v_self_1317_, 0);
v_pkg_1319_ = lean_ctor_get(v_lib_1318_, 0);
v_config_1320_ = lean_ctor_get(v_pkg_1319_, 6);
v_precompileModules_1321_ = lean_ctor_get_uint8(v_config_1320_, sizeof(void*)*29 + 1);
if (v_precompileModules_1321_ == 0)
{
lean_object* v_config_1322_; uint8_t v_precompileModules_1323_; 
v_config_1322_ = lean_ctor_get(v_lib_1318_, 2);
v_precompileModules_1323_ = lean_ctor_get_uint8(v_config_1322_, sizeof(void*)*9 + 2);
if (v_precompileModules_1323_ == 0)
{
lean_object* v_toLeanConfig_1324_; uint8_t v_precompileImports_1325_; 
v_toLeanConfig_1324_ = lean_ctor_get(v_config_1320_, 1);
v_precompileImports_1325_ = lean_ctor_get_uint8(v_toLeanConfig_1324_, sizeof(void*)*13 + 2);
if (v_precompileImports_1325_ == 0)
{
lean_object* v_toLeanConfig_1326_; uint8_t v_precompileImports_1327_; 
v_toLeanConfig_1326_ = lean_ctor_get(v_config_1322_, 0);
v_precompileImports_1327_ = lean_ctor_get_uint8(v_toLeanConfig_1326_, sizeof(void*)*13 + 2);
return v_precompileImports_1327_;
}
else
{
return v_precompileImports_1325_;
}
}
else
{
return v_precompileModules_1323_;
}
}
else
{
return v_precompileModules_1321_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompileImports___boxed(lean_object* v_self_1328_){
_start:
{
uint8_t v_res_1329_; lean_object* v_r_1330_; 
v_res_1329_ = l_Lake_Module_shouldPrecompileImports(v_self_1328_);
lean_dec_ref(v_self_1328_);
v_r_1330_ = lean_box(v_res_1329_);
return v_r_1330_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompile(lean_object* v_self_1331_){
_start:
{
lean_object* v_lib_1332_; lean_object* v_pkg_1333_; lean_object* v_config_1334_; uint8_t v_precompileModules_1335_; 
v_lib_1332_ = lean_ctor_get(v_self_1331_, 0);
v_pkg_1333_ = lean_ctor_get(v_lib_1332_, 0);
v_config_1334_ = lean_ctor_get(v_pkg_1333_, 6);
v_precompileModules_1335_ = lean_ctor_get_uint8(v_config_1334_, sizeof(void*)*29 + 1);
if (v_precompileModules_1335_ == 0)
{
lean_object* v_config_1336_; uint8_t v_precompileModules_1337_; 
v_config_1336_ = lean_ctor_get(v_lib_1332_, 2);
v_precompileModules_1337_ = lean_ctor_get_uint8(v_config_1336_, sizeof(void*)*9 + 2);
return v_precompileModules_1337_;
}
else
{
return v_precompileModules_1335_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompile___boxed(lean_object* v_self_1338_){
_start:
{
uint8_t v_res_1339_; lean_object* v_r_1340_; 
v_res_1339_ = l_Lake_Module_shouldPrecompile(v_self_1338_);
lean_dec_ref(v_self_1338_);
v_r_1340_ = lean_box(v_res_1339_);
return v_r_1340_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets(lean_object* v_self_1341_, uint8_t v_shouldExport_1342_){
_start:
{
lean_object* v_lib_1343_; lean_object* v_config_1344_; lean_object* v_nativeFacets_1345_; lean_object* v___x_1346_; lean_object* v___x_1347_; 
v_lib_1343_ = lean_ctor_get(v_self_1341_, 0);
lean_inc_ref(v_lib_1343_);
lean_dec_ref(v_self_1341_);
v_config_1344_ = lean_ctor_get(v_lib_1343_, 2);
lean_inc(v_config_1344_);
lean_dec_ref(v_lib_1343_);
v_nativeFacets_1345_ = lean_ctor_get(v_config_1344_, 8);
lean_inc_ref(v_nativeFacets_1345_);
lean_dec(v_config_1344_);
v___x_1346_ = lean_box(v_shouldExport_1342_);
v___x_1347_ = lean_apply_1(v_nativeFacets_1345_, v___x_1346_);
return v___x_1347_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets___boxed(lean_object* v_self_1348_, lean_object* v_shouldExport_1349_){
_start:
{
uint8_t v_shouldExport_boxed_1350_; lean_object* v_res_1351_; 
v_shouldExport_boxed_1350_ = lean_unbox(v_shouldExport_1349_);
v_res_1351_ = l_Lake_Module_nativeFacets(v_self_1348_, v_shouldExport_boxed_1350_);
return v_res_1351_;
}
}
lean_object* runtime_initialize_Lake_Config_LeanLib(uint8_t builtin);
lean_object* runtime_initialize_Lean_Compiler_Options(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Config_Module(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_LeanLib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_ModuleSet_empty = _init_l_Lake_ModuleSet_empty();
lean_mark_persistent(l_Lake_ModuleSet_empty);
l_Lake_OrdModuleSet_empty = _init_l_Lake_OrdModuleSet_empty();
lean_mark_persistent(l_Lake_OrdModuleSet_empty);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Config_Module(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_LeanLib(uint8_t builtin);
lean_object* initialize_Lean_Compiler_Options(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Config_Module(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_LeanLib(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Compiler_Options(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Config_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Config_Module(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Config_Module(builtin);
}
#ifdef __cplusplus
}
#endif
