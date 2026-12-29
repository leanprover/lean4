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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(lean_object*, size_t, size_t, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_getModuleArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LeanLib_getModuleArray___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_getModuleArray___closed__0 = (const lean_object*)&l_Lake_LeanLib_getModuleArray___closed__0_value;
static const lean_array_object l_Lake_LeanLib_getModuleArray___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_LeanLib_getModuleArray___closed__1 = (const lean_object*)&l_Lake_LeanLib_getModuleArray___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray(lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(lean_object* v___x_274_, lean_object* v_f_275_, lean_object* v_x_276_, lean_object* v___y_277_){
_start:
{
lean_object* v___x_279_; lean_object* v___x_280_; 
v___x_279_ = l_Lean_Name_append(v___x_274_, v_x_276_);
v___x_280_ = lean_apply_3(v_f_275_, v___x_279_, v___y_277_, lean_box(0));
return v___x_280_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed(lean_object* v___x_281_, lean_object* v_f_282_, lean_object* v_x_283_, lean_object* v___y_284_, lean_object* v___y_285_){
_start:
{
lean_object* v_res_286_; 
v_res_286_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(v___x_281_, v_f_282_, v_x_283_, v___y_284_);
return v_res_286_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(lean_object* v_f_290_, lean_object* v_as_291_, size_t v_sz_292_, size_t v_i_293_, lean_object* v_b_294_, lean_object* v___y_295_){
_start:
{
lean_object* v_a_298_; lean_object* v_snd_299_; uint8_t v___x_303_; 
v___x_303_ = lean_usize_dec_lt(v_i_293_, v_sz_292_);
if (v___x_303_ == 0)
{
lean_object* v___x_304_; lean_object* v___x_305_; 
lean_dec_ref(v_f_290_);
v___x_304_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_304_, 0, v_b_294_);
lean_ctor_set(v___x_304_, 1, v___y_295_);
v___x_305_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_305_, 0, v___x_304_);
return v___x_305_;
}
else
{
lean_object* v___x_306_; lean_object* v_a_307_; lean_object* v___x_308_; uint8_t v___x_309_; 
v___x_306_ = lean_box(0);
v_a_307_ = lean_array_uget_borrowed(v_as_291_, v_i_293_);
lean_inc(v_a_307_);
v___x_308_ = l_IO_FS_DirEntry_path(v_a_307_);
v___x_309_ = l_System_FilePath_isDir(v___x_308_);
if (v___x_309_ == 0)
{
lean_object* v___x_310_; lean_object* v___x_311_; uint8_t v___x_312_; 
v___x_310_ = l_System_FilePath_extension(v___x_308_);
v___x_311_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1));
v___x_312_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(v___x_310_, v___x_311_);
lean_dec(v___x_310_);
if (v___x_312_ == 0)
{
v_a_298_ = v___x_306_;
v_snd_299_ = v___y_295_;
goto v___jp_297_;
}
else
{
lean_object* v_fileName_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; 
v_fileName_313_ = lean_ctor_get(v_a_307_, 1);
v___x_314_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
lean_inc_ref(v_fileName_313_);
v___x_315_ = l_System_FilePath_withExtension(v_fileName_313_, v___x_314_);
v___x_316_ = lean_box(0);
v___x_317_ = l_Lean_Name_str___override(v___x_316_, v___x_315_);
lean_inc_ref(v_f_290_);
v___x_318_ = lean_apply_3(v_f_290_, v___x_317_, v___y_295_, lean_box(0));
if (lean_ptr_tag(v___x_318_) == 0)
{
lean_object* v_a_319_; lean_object* v_snd_320_; 
v_a_319_ = lean_ctor_get(v___x_318_, 0);
lean_inc(v_a_319_);
lean_dec_ref_known(v___x_318_, 1);
v_snd_320_ = lean_ctor_get(v_a_319_, 1);
lean_inc(v_snd_320_);
lean_dec(v_a_319_);
v_a_298_ = v___x_306_;
v_snd_299_ = v_snd_320_;
goto v___jp_297_;
}
else
{
lean_dec_ref(v_f_290_);
return v___x_318_;
}
}
}
else
{
lean_object* v_fileName_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___f_324_; lean_object* v___x_325_; 
v_fileName_321_ = lean_ctor_get(v_a_307_, 1);
v___x_322_ = lean_box(0);
lean_inc_ref(v_fileName_321_);
v___x_323_ = l_Lean_Name_str___override(v___x_322_, v_fileName_321_);
lean_inc_ref(v_f_290_);
v___f_324_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed), 5, 2);
lean_closure_set(v___f_324_, 0, v___x_323_);
lean_closure_set(v___f_324_, 1, v_f_290_);
v___x_325_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_308_, v___f_324_, v___y_295_);
lean_dec_ref(v___x_308_);
if (lean_ptr_tag(v___x_325_) == 0)
{
lean_object* v_a_326_; lean_object* v_snd_327_; 
v_a_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_a_326_);
lean_dec_ref_known(v___x_325_, 1);
v_snd_327_ = lean_ctor_get(v_a_326_, 1);
lean_inc(v_snd_327_);
lean_dec(v_a_326_);
v_a_298_ = v___x_306_;
v_snd_299_ = v_snd_327_;
goto v___jp_297_;
}
else
{
lean_dec_ref(v_f_290_);
return v___x_325_;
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
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(lean_object* v_dir_328_, lean_object* v_f_329_, lean_object* v___y_330_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = lean_io_read_dir(v_dir_328_);
if (lean_ptr_tag(v___x_332_) == 0)
{
lean_object* v_a_333_; lean_object* v___x_334_; size_t v_sz_335_; size_t v___x_336_; lean_object* v___x_337_; 
v_a_333_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_a_333_);
lean_dec_ref_known(v___x_332_, 1);
v___x_334_ = lean_box(0);
v_sz_335_ = lean_array_size(v_a_333_);
v___x_336_ = ((size_t)0ULL);
v___x_337_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(v_f_329_, v_a_333_, v_sz_335_, v___x_336_, v___x_334_, v___y_330_);
lean_dec(v_a_333_);
if (lean_ptr_tag(v___x_337_) == 0)
{
lean_object* v_a_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_354_; 
v_a_338_ = lean_ctor_get(v___x_337_, 0);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_337_);
if (v_isSharedCheck_354_ == 0)
{
v___x_340_ = v___x_337_;
v_isShared_341_ = v_isSharedCheck_354_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_a_338_);
lean_dec(v___x_337_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_354_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v_snd_342_; lean_object* v___x_344_; uint8_t v_isShared_345_; uint8_t v_isSharedCheck_352_; 
v_snd_342_ = lean_ctor_get(v_a_338_, 1);
v_isSharedCheck_352_ = !lean_is_exclusive(v_a_338_);
if (v_isSharedCheck_352_ == 0)
{
lean_object* v_unused_353_; 
v_unused_353_ = lean_ctor_get(v_a_338_, 0);
lean_dec(v_unused_353_);
v___x_344_ = v_a_338_;
v_isShared_345_ = v_isSharedCheck_352_;
goto v_resetjp_343_;
}
else
{
lean_inc(v_snd_342_);
lean_dec(v_a_338_);
v___x_344_ = lean_box(0);
v_isShared_345_ = v_isSharedCheck_352_;
goto v_resetjp_343_;
}
v_resetjp_343_:
{
lean_object* v___x_347_; 
if (v_isShared_345_ == 0)
{
lean_ctor_set(v___x_344_, 0, v___x_334_);
v___x_347_ = v___x_344_;
goto v_reusejp_346_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v___x_334_);
lean_ctor_set(v_reuseFailAlloc_351_, 1, v_snd_342_);
v___x_347_ = v_reuseFailAlloc_351_;
goto v_reusejp_346_;
}
v_reusejp_346_:
{
lean_object* v___x_349_; 
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 0, v___x_347_);
v___x_349_ = v___x_340_;
goto v_reusejp_348_;
}
else
{
lean_object* v_reuseFailAlloc_350_; 
v_reuseFailAlloc_350_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_350_, 0, v___x_347_);
v___x_349_ = v_reuseFailAlloc_350_;
goto v_reusejp_348_;
}
v_reusejp_348_:
{
return v___x_349_;
}
}
}
}
}
else
{
return v___x_337_;
}
}
else
{
lean_object* v_a_355_; lean_object* v___x_357_; uint8_t v_isShared_358_; uint8_t v_isSharedCheck_362_; 
lean_dec_ref(v___y_330_);
lean_dec_ref(v_f_329_);
v_a_355_ = lean_ctor_get(v___x_332_, 0);
v_isSharedCheck_362_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_362_ == 0)
{
v___x_357_ = v___x_332_;
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
else
{
lean_inc(v_a_355_);
lean_dec(v___x_332_);
v___x_357_ = lean_box(0);
v_isShared_358_ = v_isSharedCheck_362_;
goto v_resetjp_356_;
}
v_resetjp_356_:
{
lean_object* v___x_360_; 
if (v_isShared_358_ == 0)
{
v___x_360_ = v___x_357_;
goto v_reusejp_359_;
}
else
{
lean_object* v_reuseFailAlloc_361_; 
v_reuseFailAlloc_361_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_361_, 0, v_a_355_);
v___x_360_ = v_reuseFailAlloc_361_;
goto v_reusejp_359_;
}
v_reusejp_359_:
{
return v___x_360_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0___boxed(lean_object* v_dir_363_, lean_object* v_f_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
lean_object* v_res_367_; 
v_res_367_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v_dir_363_, v_f_364_, v___y_365_);
lean_dec_ref(v_dir_363_);
return v_res_367_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___boxed(lean_object* v_f_368_, lean_object* v_as_369_, lean_object* v_sz_370_, lean_object* v_i_371_, lean_object* v_b_372_, lean_object* v___y_373_, lean_object* v___y_374_){
_start:
{
size_t v_sz_boxed_375_; size_t v_i_boxed_376_; lean_object* v_res_377_; 
v_sz_boxed_375_ = lean_unbox_usize(v_sz_370_);
lean_dec(v_sz_370_);
v_i_boxed_376_ = lean_unbox_usize(v_i_371_);
lean_dec(v_i_371_);
v_res_377_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(v_f_368_, v_as_369_, v_sz_boxed_375_, v_i_boxed_376_, v_b_372_, v___y_373_);
lean_dec_ref(v_as_369_);
return v_res_377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(lean_object* v_a_378_, lean_object* v___f_379_, lean_object* v_x_380_, lean_object* v___y_381_){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = l_Lean_Name_append(v_a_378_, v_x_380_);
v___x_384_ = lean_apply_3(v___f_379_, v___x_383_, v___y_381_, lean_box(0));
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed(lean_object* v_a_385_, lean_object* v___f_386_, lean_object* v_x_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_res_390_; 
v_res_390_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(v_a_385_, v___f_386_, v_x_387_, v___y_388_);
return v_res_390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(lean_object* v_self_391_, lean_object* v_mod_392_, lean_object* v___y_393_){
_start:
{
lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; 
v___x_395_ = lean_box(0);
v___x_396_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_396_, 0, v_self_391_);
lean_ctor_set(v___x_396_, 1, v_mod_392_);
v___x_397_ = lean_array_push(v___y_393_, v___x_396_);
v___x_398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_398_, 0, v___x_395_);
lean_ctor_set(v___x_398_, 1, v___x_397_);
v___x_399_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_399_, 0, v___x_398_);
return v___x_399_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed(lean_object* v_self_400_, lean_object* v_mod_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v_res_404_; 
v_res_404_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_400_, v_mod_401_, v___y_402_);
return v_res_404_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(lean_object* v_self_405_, lean_object* v_as_406_, size_t v_i_407_, size_t v_stop_408_, lean_object* v_b_409_, lean_object* v___y_410_){
_start:
{
lean_object* v___y_413_; uint8_t v___x_420_; 
v___x_420_ = lean_usize_dec_eq(v_i_407_, v_stop_408_);
if (v___x_420_ == 0)
{
lean_object* v_pkg_421_; lean_object* v_config_422_; lean_object* v_config_423_; lean_object* v_dir_424_; lean_object* v_srcDir_425_; lean_object* v_srcDir_426_; lean_object* v___f_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
v_pkg_421_ = lean_ctor_get(v_self_405_, 0);
v_config_422_ = lean_ctor_get(v_pkg_421_, 6);
v_config_423_ = lean_ctor_get(v_self_405_, 2);
v_dir_424_ = lean_ctor_get(v_pkg_421_, 4);
v_srcDir_425_ = lean_ctor_get(v_config_422_, 4);
v_srcDir_426_ = lean_ctor_get(v_config_423_, 1);
lean_inc_ref(v_self_405_);
v___f_427_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed), 4, 1);
lean_closure_set(v___f_427_, 0, v_self_405_);
v___x_428_ = lean_array_uget_borrowed(v_as_406_, v_i_407_);
lean_inc_ref(v_srcDir_425_);
v___x_429_ = l_System_FilePath_normalize(v_srcDir_425_);
lean_inc_ref(v_dir_424_);
v___x_430_ = l_Lake_joinRelative(v_dir_424_, v___x_429_);
lean_inc_ref(v_srcDir_426_);
v___x_431_ = l_System_FilePath_normalize(v_srcDir_426_);
v___x_432_ = l_Lake_joinRelative(v___x_430_, v___x_431_);
switch(lean_obj_tag(v___x_428_))
{
case 0:
{
lean_object* v_a_433_; lean_object* v___x_434_; 
lean_dec_ref(v___x_432_);
lean_dec_ref(v___f_427_);
v_a_433_ = lean_ctor_get(v___x_428_, 0);
lean_inc(v_a_433_);
lean_inc_ref(v_self_405_);
v___x_434_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_405_, v_a_433_, v___y_410_);
v___y_413_ = v___x_434_;
goto v___jp_412_;
}
case 1:
{
lean_object* v_a_435_; lean_object* v___f_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v_a_435_ = lean_ctor_get(v___x_428_, 0);
lean_inc_n(v_a_435_, 2);
v___f_436_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed), 5, 2);
lean_closure_set(v___f_436_, 0, v_a_435_);
lean_closure_set(v___f_436_, 1, v___f_427_);
v___x_437_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_438_ = l_Lean_modToFilePath(v___x_432_, v_a_435_, v___x_437_);
lean_dec_ref(v___x_432_);
v___x_439_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_438_, v___f_436_, v___y_410_);
lean_dec_ref(v___x_438_);
v___y_413_ = v___x_439_;
goto v___jp_412_;
}
case 2:
{
lean_object* v_a_440_; lean_object* v___f_441_; lean_object* v___x_442_; 
v_a_440_ = lean_ctor_get(v___x_428_, 0);
lean_inc_n(v_a_440_, 2);
v___f_441_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed), 5, 2);
lean_closure_set(v___f_441_, 0, v_a_440_);
lean_closure_set(v___f_441_, 1, v___f_427_);
lean_inc_ref(v_self_405_);
v___x_442_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_405_, v_a_440_, v___y_410_);
if (lean_ptr_tag(v___x_442_) == 0)
{
lean_object* v_a_443_; lean_object* v_snd_444_; lean_object* v___x_445_; lean_object* v___x_446_; lean_object* v___x_447_; 
v_a_443_ = lean_ctor_get(v___x_442_, 0);
lean_inc(v_a_443_);
lean_dec_ref_known(v___x_442_, 1);
v_snd_444_ = lean_ctor_get(v_a_443_, 1);
lean_inc(v_snd_444_);
lean_dec(v_a_443_);
v___x_445_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
lean_inc(v_a_440_);
v___x_446_ = l_Lean_modToFilePath(v___x_432_, v_a_440_, v___x_445_);
lean_dec_ref(v___x_432_);
v___x_447_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_446_, v___f_441_, v_snd_444_);
lean_dec_ref(v___x_446_);
v___y_413_ = v___x_447_;
goto v___jp_412_;
}
else
{
lean_dec_ref(v___f_441_);
lean_dec_ref(v___x_432_);
lean_dec_ref(v_self_405_);
return v___x_442_;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_448_; lean_object* v___x_449_; 
lean_dec_ref(v_self_405_);
v___x_448_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_448_, 0, v_b_409_);
lean_ctor_set(v___x_448_, 1, v___y_410_);
v___x_449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
return v___x_449_;
}
v___jp_412_:
{
if (lean_ptr_tag(v___y_413_) == 0)
{
lean_object* v_a_414_; lean_object* v_fst_415_; lean_object* v_snd_416_; size_t v___x_417_; size_t v___x_418_; 
v_a_414_ = lean_ctor_get(v___y_413_, 0);
lean_inc(v_a_414_);
lean_dec_ref_known(v___y_413_, 1);
v_fst_415_ = lean_ctor_get(v_a_414_, 0);
lean_inc(v_fst_415_);
v_snd_416_ = lean_ctor_get(v_a_414_, 1);
lean_inc(v_snd_416_);
lean_dec(v_a_414_);
v___x_417_ = ((size_t)1ULL);
v___x_418_ = lean_usize_add(v_i_407_, v___x_417_);
v_i_407_ = v___x_418_;
v_b_409_ = v_fst_415_;
v___y_410_ = v_snd_416_;
goto _start;
}
else
{
lean_dec_ref(v_self_405_);
return v___y_413_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___boxed(lean_object* v_self_450_, lean_object* v_as_451_, lean_object* v_i_452_, lean_object* v_stop_453_, lean_object* v_b_454_, lean_object* v___y_455_, lean_object* v___y_456_){
_start:
{
size_t v_i_boxed_457_; size_t v_stop_boxed_458_; lean_object* v_res_459_; 
v_i_boxed_457_ = lean_unbox_usize(v_i_452_);
lean_dec(v_i_452_);
v_stop_boxed_458_ = lean_unbox_usize(v_stop_453_);
lean_dec(v_stop_453_);
v_res_459_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(v_self_450_, v_as_451_, v_i_boxed_457_, v_stop_boxed_458_, v_b_454_, v___y_455_);
lean_dec_ref(v_as_451_);
return v_res_459_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(lean_object* v_as_460_, size_t v_lo_461_, size_t v_hi_462_, size_t v_i_463_, size_t v_k_464_){
_start:
{
uint8_t v___x_465_; 
v___x_465_ = lean_usize_dec_lt(v_k_464_, v_hi_462_);
if (v___x_465_ == 0)
{
uint8_t v___x_466_; 
v___x_466_ = lean_usize_dec_eq(v_lo_461_, v_hi_462_);
if (v___x_466_ == 0)
{
lean_object* v_as_467_; uint8_t v___x_468_; 
v_as_467_ = lean_array_uswap(v_as_460_, v_i_463_, v_hi_462_);
v___x_468_ = lean_usize_dec_le(v_hi_462_, v_i_463_);
if (v___x_468_ == 0)
{
lean_object* v___x_469_; size_t v___x_470_; size_t v___x_471_; 
v___x_469_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_as_467_, v_lo_461_, v_i_463_, v_lo_461_, v_lo_461_);
v___x_470_ = ((size_t)1ULL);
v___x_471_ = lean_usize_add(v_i_463_, v___x_470_);
v_as_460_ = v___x_469_;
v_lo_461_ = v___x_471_;
v_i_463_ = v___x_471_;
v_k_464_ = v___x_471_;
goto _start;
}
else
{
return v_as_467_;
}
}
else
{
return v_as_460_;
}
}
else
{
lean_object* v___y_474_; uint8_t v___x_486_; 
v___x_486_ = lean_usize_dec_eq(v_k_464_, v_lo_461_);
if (v___x_486_ == 0)
{
v___y_474_ = v_as_460_;
goto v___jp_473_;
}
else
{
size_t v___x_487_; size_t v___x_488_; size_t v___x_489_; size_t v_mid_490_; lean_object* v___y_492_; lean_object* v___y_498_; lean_object* v___x_503_; lean_object* v___x_504_; uint8_t v___x_505_; 
v___x_487_ = lean_usize_sub(v_hi_462_, v_lo_461_);
v___x_488_ = ((size_t)1ULL);
v___x_489_ = lean_usize_shift_right(v___x_487_, v___x_488_);
v_mid_490_ = lean_usize_add(v_lo_461_, v___x_489_);
v___x_503_ = lean_array_uget_borrowed(v_as_460_, v_mid_490_);
v___x_504_ = lean_array_uget_borrowed(v_as_460_, v_lo_461_);
v___x_505_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_503_, v___x_504_);
if (v___x_505_ == 0)
{
v___y_498_ = v_as_460_;
goto v___jp_497_;
}
else
{
lean_object* v___x_506_; 
v___x_506_ = lean_array_uswap(v_as_460_, v_lo_461_, v_mid_490_);
v___y_498_ = v___x_506_;
goto v___jp_497_;
}
v___jp_491_:
{
lean_object* v___x_493_; lean_object* v___x_494_; uint8_t v___x_495_; 
v___x_493_ = lean_array_uget_borrowed(v___y_492_, v_mid_490_);
v___x_494_ = lean_array_uget_borrowed(v___y_492_, v_hi_462_);
v___x_495_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_493_, v___x_494_);
if (v___x_495_ == 0)
{
v___y_474_ = v___y_492_;
goto v___jp_473_;
}
else
{
lean_object* v___x_496_; 
v___x_496_ = lean_array_uswap(v___y_492_, v_mid_490_, v_hi_462_);
v___y_474_ = v___x_496_;
goto v___jp_473_;
}
}
v___jp_497_:
{
lean_object* v___x_499_; lean_object* v___x_500_; uint8_t v___x_501_; 
v___x_499_ = lean_array_uget_borrowed(v___y_498_, v_hi_462_);
v___x_500_ = lean_array_uget_borrowed(v___y_498_, v_lo_461_);
v___x_501_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_499_, v___x_500_);
if (v___x_501_ == 0)
{
v___y_492_ = v___y_498_;
goto v___jp_491_;
}
else
{
lean_object* v___x_502_; 
v___x_502_ = lean_array_uswap(v___y_498_, v_lo_461_, v_hi_462_);
v___y_492_ = v___x_502_;
goto v___jp_491_;
}
}
}
v___jp_473_:
{
lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_array_uget_borrowed(v___y_474_, v_k_464_);
v___x_476_ = lean_array_uget_borrowed(v___y_474_, v_hi_462_);
v___x_477_ = l_Lake_LeanLib_getModuleArray___lam__0(v___x_475_, v___x_476_);
if (v___x_477_ == 0)
{
size_t v___x_478_; size_t v___x_479_; 
v___x_478_ = ((size_t)1ULL);
v___x_479_ = lean_usize_add(v_k_464_, v___x_478_);
v_as_460_ = v___y_474_;
v_k_464_ = v___x_479_;
goto _start;
}
else
{
lean_object* v___x_481_; size_t v___x_482_; size_t v___x_483_; size_t v___x_484_; 
v___x_481_ = lean_array_uswap(v___y_474_, v_i_463_, v_k_464_);
v___x_482_ = ((size_t)1ULL);
v___x_483_ = lean_usize_add(v_i_463_, v___x_482_);
v___x_484_ = lean_usize_add(v_k_464_, v___x_482_);
v_as_460_ = v___x_481_;
v_i_463_ = v___x_483_;
v_k_464_ = v___x_484_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___boxed(lean_object* v_as_507_, lean_object* v_lo_508_, lean_object* v_hi_509_, lean_object* v_i_510_, lean_object* v_k_511_){
_start:
{
size_t v_lo_boxed_512_; size_t v_hi_boxed_513_; size_t v_i_boxed_514_; size_t v_k_boxed_515_; lean_object* v_res_516_; 
v_lo_boxed_512_ = lean_unbox_usize(v_lo_508_);
lean_dec(v_lo_508_);
v_hi_boxed_513_ = lean_unbox_usize(v_hi_509_);
lean_dec(v_hi_509_);
v_i_boxed_514_ = lean_unbox_usize(v_i_510_);
lean_dec(v_i_510_);
v_k_boxed_515_ = lean_unbox_usize(v_k_511_);
lean_dec(v_k_511_);
v_res_516_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_as_507_, v_lo_boxed_512_, v_hi_boxed_513_, v_i_boxed_514_, v_k_boxed_515_);
return v_res_516_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray(lean_object* v_self_520_){
_start:
{
lean_object* v_config_522_; lean_object* v_globs_523_; lean_object* v___f_524_; lean_object* v___y_526_; lean_object* v___y_527_; lean_object* v___y_528_; lean_object* v___y_529_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v___y_542_; lean_object* v___y_543_; lean_object* v___x_545_; lean_object* v_snd_547_; lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v_config_522_ = lean_ctor_get(v_self_520_, 2);
v_globs_523_ = lean_ctor_get(v_config_522_, 3);
lean_inc_ref(v_globs_523_);
v___f_524_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__0));
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_554_ = lean_array_get_size(v_globs_523_);
v___x_555_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__1));
v___x_556_ = lean_nat_dec_lt(v___x_545_, v___x_554_);
if (v___x_556_ == 0)
{
lean_dec_ref(v_globs_523_);
lean_dec_ref(v_self_520_);
v_snd_547_ = v___x_555_;
goto v___jp_546_;
}
else
{
lean_object* v___x_557_; size_t v___x_558_; size_t v___x_559_; lean_object* v___x_560_; 
v___x_557_ = lean_box(0);
v___x_558_ = ((size_t)0ULL);
v___x_559_ = lean_usize_of_nat(v___x_554_);
v___x_560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(v_self_520_, v_globs_523_, v___x_558_, v___x_559_, v___x_557_, v___x_555_);
lean_dec_ref(v_globs_523_);
if (lean_ptr_tag(v___x_560_) == 0)
{
lean_object* v_a_561_; lean_object* v_snd_562_; 
v_a_561_ = lean_ctor_get(v___x_560_, 0);
lean_inc(v_a_561_);
lean_dec_ref_known(v___x_560_, 1);
v_snd_562_ = lean_ctor_get(v_a_561_, 1);
lean_inc(v_snd_562_);
lean_dec(v_a_561_);
v_snd_547_ = v_snd_562_;
goto v___jp_546_;
}
else
{
lean_object* v_a_563_; lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_570_; 
v_a_563_ = lean_ctor_get(v___x_560_, 0);
v_isSharedCheck_570_ = !lean_is_exclusive(v___x_560_);
if (v_isSharedCheck_570_ == 0)
{
v___x_565_ = v___x_560_;
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
else
{
lean_inc(v_a_563_);
lean_dec(v___x_560_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_570_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v___x_568_; 
if (v_isShared_566_ == 0)
{
v___x_568_ = v___x_565_;
goto v_reusejp_567_;
}
else
{
lean_object* v_reuseFailAlloc_569_; 
v_reuseFailAlloc_569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_569_, 0, v_a_563_);
v___x_568_ = v_reuseFailAlloc_569_;
goto v_reusejp_567_;
}
v_reusejp_567_:
{
return v___x_568_;
}
}
}
}
v___jp_525_:
{
size_t v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_530_ = lean_usize_of_nat(v___y_527_);
v___x_531_ = lean_usize_to_nat(v___x_530_);
v___x_532_ = lean_nat_dec_eq(v___x_531_, v___y_527_);
lean_dec(v___x_531_);
if (v___x_532_ == 0)
{
lean_object* v___x_533_; lean_object* v___x_534_; 
v___x_533_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort(lean_box(0), v___f_524_, v___y_527_, v___y_526_, v___y_528_, v___y_529_, lean_box(0), lean_box(0), lean_box(0));
lean_dec(v___y_529_);
lean_dec(v___y_527_);
v___x_534_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_534_, 0, v___x_533_);
return v___x_534_;
}
else
{
size_t v_lo_535_; size_t v_hi_536_; lean_object* v___x_537_; lean_object* v___x_538_; 
lean_dec(v___y_527_);
v_lo_535_ = lean_usize_of_nat(v___y_528_);
lean_dec(v___y_528_);
v_hi_536_ = lean_usize_of_nat(v___y_529_);
lean_dec(v___y_529_);
v___x_537_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v___y_526_, v_lo_535_, v_hi_536_, v_lo_535_, v_lo_535_);
v___x_538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_538_, 0, v___x_537_);
return v___x_538_;
}
}
v___jp_539_:
{
uint8_t v___x_544_; 
v___x_544_ = lean_nat_dec_le(v___y_543_, v___y_541_);
if (v___x_544_ == 0)
{
lean_dec(v___y_541_);
lean_inc(v___y_543_);
v___y_526_ = v___y_540_;
v___y_527_ = v___y_542_;
v___y_528_ = v___y_543_;
v___y_529_ = v___y_543_;
goto v___jp_525_;
}
else
{
v___y_526_ = v___y_540_;
v___y_527_ = v___y_542_;
v___y_528_ = v___y_543_;
v___y_529_ = v___y_541_;
goto v___jp_525_;
}
}
v___jp_546_:
{
lean_object* v___x_548_; uint8_t v___x_549_; 
v___x_548_ = lean_array_get_size(v_snd_547_);
v___x_549_ = lean_nat_dec_eq(v___x_548_, v___x_545_);
if (v___x_549_ == 0)
{
lean_object* v___x_550_; lean_object* v___x_551_; uint8_t v___x_552_; 
v___x_550_ = lean_unsigned_to_nat(1u);
v___x_551_ = lean_nat_sub(v___x_548_, v___x_550_);
v___x_552_ = lean_nat_dec_le(v___x_545_, v___x_551_);
if (v___x_552_ == 0)
{
lean_inc(v___x_551_);
v___y_540_ = v_snd_547_;
v___y_541_ = v___x_551_;
v___y_542_ = v___x_548_;
v___y_543_ = v___x_551_;
goto v___jp_539_;
}
else
{
v___y_540_ = v_snd_547_;
v___y_541_ = v___x_551_;
v___y_542_ = v___x_548_;
v___y_543_ = v___x_545_;
goto v___jp_539_;
}
}
else
{
lean_object* v___x_553_; 
v___x_553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_553_, 0, v_snd_547_);
return v___x_553_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray___boxed(lean_object* v_self_571_, lean_object* v_a_572_){
_start:
{
lean_object* v_res_573_; 
v_res_573_ = l_Lake_LeanLib_getModuleArray(v_self_571_);
return v_res_573_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1(lean_object* v_n_574_, lean_object* v_as_575_, size_t v_lo_576_, size_t v_hi_577_, size_t v_i_578_, size_t v_k_579_, lean_object* v_hli_580_, lean_object* v_hik_581_, lean_object* v_hkh_582_, lean_object* v_hhn_583_){
_start:
{
lean_object* v___x_584_; 
v___x_584_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_as_575_, v_lo_576_, v_hi_577_, v_i_578_, v_k_579_);
return v___x_584_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1___boxed(lean_object* v_n_585_, lean_object* v_as_586_, lean_object* v_lo_587_, lean_object* v_hi_588_, lean_object* v_i_589_, lean_object* v_k_590_, lean_object* v_hli_591_, lean_object* v_hik_592_, lean_object* v_hkh_593_, lean_object* v_hhn_594_){
_start:
{
size_t v_lo_boxed_595_; size_t v_hi_boxed_596_; size_t v_i_boxed_597_; size_t v_k_boxed_598_; lean_object* v_res_599_; 
v_lo_boxed_595_ = lean_unbox_usize(v_lo_587_);
lean_dec(v_lo_587_);
v_hi_boxed_596_ = lean_unbox_usize(v_hi_588_);
lean_dec(v_hi_588_);
v_i_boxed_597_ = lean_unbox_usize(v_i_589_);
lean_dec(v_i_589_);
v_k_boxed_598_ = lean_unbox_usize(v_k_590_);
lean_dec(v_k_590_);
v_res_599_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsortImpl_sort___at___00Lake_LeanLib_getModuleArray_spec__1(v_n_585_, v_as_586_, v_lo_boxed_595_, v_hi_boxed_596_, v_i_boxed_597_, v_k_boxed_598_, v_hli_591_, v_hik_592_, v_hkh_593_, v_hhn_594_);
lean_dec(v_n_585_);
return v_res_599_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(lean_object* v_self_600_, lean_object* v_as_601_, size_t v_i_602_, size_t v_stop_603_, lean_object* v_b_604_){
_start:
{
lean_object* v___y_606_; uint8_t v___x_610_; 
v___x_610_ = lean_usize_dec_eq(v_i_602_, v_stop_603_);
if (v___x_610_ == 0)
{
lean_object* v___x_611_; lean_object* v___x_612_; 
v___x_611_ = lean_array_uget_borrowed(v_as_601_, v_i_602_);
lean_inc_ref(v_self_600_);
lean_inc(v___x_611_);
v___x_612_ = l_Lake_LeanLib_findModule_x3f(v___x_611_, v_self_600_);
if (!lean_is_scalar(v___x_612_))
{
lean_object* v_val_613_; lean_object* v___x_614_; 
v_val_613_ = lean_ctor_get(v___x_612_, 0);
lean_inc(v_val_613_);
lean_dec_ref_known(v___x_612_, 1);
v___x_614_ = lean_array_push(v_b_604_, v_val_613_);
v___y_606_ = v___x_614_;
goto v___jp_605_;
}
else
{
v___y_606_ = v_b_604_;
goto v___jp_605_;
}
}
else
{
lean_dec_ref(v_self_600_);
return v_b_604_;
}
v___jp_605_:
{
size_t v___x_607_; size_t v___x_608_; 
v___x_607_ = ((size_t)1ULL);
v___x_608_ = lean_usize_add(v_i_602_, v___x_607_);
v_i_602_ = v___x_608_;
v_b_604_ = v___y_606_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0___boxed(lean_object* v_self_615_, lean_object* v_as_616_, lean_object* v_i_617_, lean_object* v_stop_618_, lean_object* v_b_619_){
_start:
{
size_t v_i_boxed_620_; size_t v_stop_boxed_621_; lean_object* v_res_622_; 
v_i_boxed_620_ = lean_unbox_usize(v_i_617_);
lean_dec(v_i_617_);
v_stop_boxed_621_ = lean_unbox_usize(v_stop_618_);
lean_dec(v_stop_618_);
v_res_622_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_615_, v_as_616_, v_i_boxed_620_, v_stop_boxed_621_, v_b_619_);
lean_dec_ref(v_as_616_);
return v_res_622_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(lean_object* v_self_623_, lean_object* v_as_624_, lean_object* v_start_625_, lean_object* v_stop_626_){
_start:
{
lean_object* v___x_627_; uint8_t v___x_628_; 
v___x_627_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__1));
v___x_628_ = lean_nat_dec_lt(v_start_625_, v_stop_626_);
if (v___x_628_ == 0)
{
lean_dec_ref(v_self_623_);
return v___x_627_;
}
else
{
lean_object* v___x_629_; uint8_t v___x_630_; 
v___x_629_ = lean_array_get_size(v_as_624_);
v___x_630_ = lean_nat_dec_le(v_stop_626_, v___x_629_);
if (v___x_630_ == 0)
{
uint8_t v___x_631_; 
v___x_631_ = lean_nat_dec_lt(v_start_625_, v___x_629_);
if (v___x_631_ == 0)
{
lean_dec_ref(v_self_623_);
return v___x_627_;
}
else
{
size_t v___x_632_; size_t v___x_633_; lean_object* v___x_634_; 
v___x_632_ = lean_usize_of_nat(v_start_625_);
v___x_633_ = lean_usize_of_nat(v___x_629_);
v___x_634_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_623_, v_as_624_, v___x_632_, v___x_633_, v___x_627_);
return v___x_634_;
}
}
else
{
size_t v___x_635_; size_t v___x_636_; lean_object* v___x_637_; 
v___x_635_ = lean_usize_of_nat(v_start_625_);
v___x_636_ = lean_usize_of_nat(v_stop_626_);
v___x_637_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_623_, v_as_624_, v___x_635_, v___x_636_, v___x_627_);
return v___x_637_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0___boxed(lean_object* v_self_638_, lean_object* v_as_639_, lean_object* v_start_640_, lean_object* v_stop_641_){
_start:
{
lean_object* v_res_642_; 
v_res_642_ = l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(v_self_638_, v_as_639_, v_start_640_, v_stop_641_);
lean_dec(v_stop_641_);
lean_dec(v_start_640_);
lean_dec_ref(v_as_639_);
return v_res_642_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_rootModules(lean_object* v_self_643_){
_start:
{
lean_object* v_config_644_; lean_object* v_roots_645_; lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v_config_644_ = lean_ctor_get(v_self_643_, 2);
v_roots_645_ = lean_ctor_get(v_config_644_, 2);
lean_inc_ref(v_roots_645_);
v___x_646_ = lean_unsigned_to_nat(0u);
v___x_647_ = lean_array_get_size(v_roots_645_);
v___x_648_ = l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(v_self_643_, v_roots_645_, v___x_646_, v___x_647_);
lean_dec_ref(v_roots_645_);
return v___x_648_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_pkg(lean_object* v_self_649_){
_start:
{
lean_object* v_lib_650_; lean_object* v_pkg_651_; 
v_lib_650_ = lean_ctor_get(v_self_649_, 0);
v_pkg_651_ = lean_ctor_get(v_lib_650_, 0);
lean_inc_ref(v_pkg_651_);
return v_pkg_651_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_pkg___boxed(lean_object* v_self_652_){
_start:
{
lean_object* v_res_653_; 
v_res_653_ = l_Lake_Module_pkg(v_self_652_);
lean_dec_ref(v_self_652_);
return v_res_653_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_rootDir(lean_object* v_self_654_){
_start:
{
lean_object* v_lib_655_; lean_object* v_pkg_656_; lean_object* v_config_657_; lean_object* v_config_658_; lean_object* v_dir_659_; lean_object* v_srcDir_660_; lean_object* v_srcDir_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
v_lib_655_ = lean_ctor_get(v_self_654_, 0);
lean_inc_ref(v_lib_655_);
lean_dec_ref(v_self_654_);
v_pkg_656_ = lean_ctor_get(v_lib_655_, 0);
lean_inc_ref(v_pkg_656_);
v_config_657_ = lean_ctor_get(v_pkg_656_, 6);
lean_inc_ref(v_config_657_);
v_config_658_ = lean_ctor_get(v_lib_655_, 2);
lean_inc(v_config_658_);
lean_dec_ref(v_lib_655_);
v_dir_659_ = lean_ctor_get(v_pkg_656_, 4);
lean_inc_ref(v_dir_659_);
lean_dec_ref(v_pkg_656_);
v_srcDir_660_ = lean_ctor_get(v_config_657_, 4);
lean_inc_ref(v_srcDir_660_);
lean_dec_ref(v_config_657_);
v_srcDir_661_ = lean_ctor_get(v_config_658_, 1);
lean_inc_ref(v_srcDir_661_);
lean_dec(v_config_658_);
v___x_662_ = l_System_FilePath_normalize(v_srcDir_660_);
v___x_663_ = l_Lake_joinRelative(v_dir_659_, v___x_662_);
v___x_664_ = l_System_FilePath_normalize(v_srcDir_661_);
v___x_665_ = l_Lake_joinRelative(v___x_663_, v___x_664_);
return v___x_665_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_fileName(lean_object* v_ext_666_, lean_object* v_self_667_){
_start:
{
lean_object* v_name_668_; lean_object* v___x_669_; lean_object* v___x_670_; 
v_name_668_ = lean_ctor_get(v_self_667_, 1);
v___x_669_ = l_Lean_Name_getString_x21(v_name_668_);
v___x_670_ = l_System_FilePath_addExtension(v___x_669_, v_ext_666_);
return v___x_670_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_fileName___boxed(lean_object* v_ext_671_, lean_object* v_self_672_){
_start:
{
lean_object* v_res_673_; 
v_res_673_ = l_Lake_Module_fileName(v_ext_671_, v_self_672_);
lean_dec_ref(v_self_672_);
lean_dec_ref(v_ext_671_);
return v_res_673_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_filePath(lean_object* v_dir_674_, lean_object* v_ext_675_, lean_object* v_self_676_){
_start:
{
lean_object* v_name_677_; lean_object* v___x_678_; 
v_name_677_ = lean_ctor_get(v_self_676_, 1);
lean_inc(v_name_677_);
lean_dec_ref(v_self_676_);
v___x_678_ = l_Lean_modToFilePath(v_dir_674_, v_name_677_, v_ext_675_);
return v___x_678_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_filePath___boxed(lean_object* v_dir_679_, lean_object* v_ext_680_, lean_object* v_self_681_){
_start:
{
lean_object* v_res_682_; 
v_res_682_ = l_Lake_Module_filePath(v_dir_679_, v_ext_680_, v_self_681_);
lean_dec_ref(v_ext_680_);
lean_dec_ref(v_dir_679_);
return v_res_682_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_srcPath(lean_object* v_ext_683_, lean_object* v_self_684_){
_start:
{
lean_object* v_lib_685_; lean_object* v_pkg_686_; lean_object* v_config_687_; lean_object* v_config_688_; lean_object* v_name_689_; lean_object* v_dir_690_; lean_object* v_srcDir_691_; lean_object* v_srcDir_692_; lean_object* v___x_693_; lean_object* v___x_694_; lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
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
v___x_693_ = l_System_FilePath_normalize(v_srcDir_691_);
v___x_694_ = l_Lake_joinRelative(v_dir_690_, v___x_693_);
v___x_695_ = l_System_FilePath_normalize(v_srcDir_692_);
v___x_696_ = l_Lake_joinRelative(v___x_694_, v___x_695_);
v___x_697_ = l_Lean_modToFilePath(v___x_696_, v_name_689_, v_ext_683_);
lean_dec_ref(v___x_696_);
return v___x_697_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_srcPath___boxed(lean_object* v_ext_698_, lean_object* v_self_699_){
_start:
{
lean_object* v_res_700_; 
v_res_700_ = l_Lake_Module_srcPath(v_ext_698_, v_self_699_);
lean_dec_ref(v_ext_698_);
return v_res_700_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanFile(lean_object* v_self_701_){
_start:
{
lean_object* v_lib_702_; lean_object* v_pkg_703_; lean_object* v_config_704_; lean_object* v_config_705_; lean_object* v_name_706_; lean_object* v_dir_707_; lean_object* v_srcDir_708_; lean_object* v_srcDir_709_; lean_object* v___x_710_; lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_713_; lean_object* v___x_714_; lean_object* v___x_715_; 
v_lib_702_ = lean_ctor_get(v_self_701_, 0);
v_pkg_703_ = lean_ctor_get(v_lib_702_, 0);
lean_inc_ref(v_pkg_703_);
v_config_704_ = lean_ctor_get(v_pkg_703_, 6);
lean_inc_ref(v_config_704_);
v_config_705_ = lean_ctor_get(v_lib_702_, 2);
lean_inc(v_config_705_);
v_name_706_ = lean_ctor_get(v_self_701_, 1);
lean_inc(v_name_706_);
lean_dec_ref(v_self_701_);
v_dir_707_ = lean_ctor_get(v_pkg_703_, 4);
lean_inc_ref(v_dir_707_);
lean_dec_ref(v_pkg_703_);
v_srcDir_708_ = lean_ctor_get(v_config_704_, 4);
lean_inc_ref(v_srcDir_708_);
lean_dec_ref(v_config_704_);
v_srcDir_709_ = lean_ctor_get(v_config_705_, 1);
lean_inc_ref(v_srcDir_709_);
lean_dec(v_config_705_);
v___x_710_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0));
v___x_711_ = l_System_FilePath_normalize(v_srcDir_708_);
v___x_712_ = l_Lake_joinRelative(v_dir_707_, v___x_711_);
v___x_713_ = l_System_FilePath_normalize(v_srcDir_709_);
v___x_714_ = l_Lake_joinRelative(v___x_712_, v___x_713_);
v___x_715_ = l_Lean_modToFilePath(v___x_714_, v_name_706_, v___x_710_);
lean_dec_ref(v___x_714_);
return v___x_715_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_relLeanFile(lean_object* v_self_716_){
_start:
{
lean_object* v_lib_717_; lean_object* v_pkg_718_; lean_object* v_config_719_; lean_object* v_config_720_; lean_object* v_name_721_; lean_object* v_dir_722_; lean_object* v_srcDir_723_; lean_object* v_srcDir_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; lean_object* v___x_730_; lean_object* v___x_731_; 
v_lib_717_ = lean_ctor_get(v_self_716_, 0);
v_pkg_718_ = lean_ctor_get(v_lib_717_, 0);
lean_inc_ref(v_pkg_718_);
v_config_719_ = lean_ctor_get(v_pkg_718_, 6);
lean_inc_ref(v_config_719_);
v_config_720_ = lean_ctor_get(v_lib_717_, 2);
lean_inc(v_config_720_);
v_name_721_ = lean_ctor_get(v_self_716_, 1);
lean_inc(v_name_721_);
lean_dec_ref(v_self_716_);
v_dir_722_ = lean_ctor_get(v_pkg_718_, 4);
lean_inc_ref_n(v_dir_722_, 2);
lean_dec_ref(v_pkg_718_);
v_srcDir_723_ = lean_ctor_get(v_config_719_, 4);
lean_inc_ref(v_srcDir_723_);
lean_dec_ref(v_config_719_);
v_srcDir_724_ = lean_ctor_get(v_config_720_, 1);
lean_inc_ref(v_srcDir_724_);
lean_dec(v_config_720_);
v___x_725_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0));
v___x_726_ = l_System_FilePath_normalize(v_srcDir_723_);
v___x_727_ = l_Lake_joinRelative(v_dir_722_, v___x_726_);
v___x_728_ = l_System_FilePath_normalize(v_srcDir_724_);
v___x_729_ = l_Lake_joinRelative(v___x_727_, v___x_728_);
v___x_730_ = l_Lean_modToFilePath(v___x_729_, v_name_721_, v___x_725_);
lean_dec_ref(v___x_729_);
v___x_731_ = l_Lake_relPathFrom(v_dir_722_, v___x_730_);
lean_dec_ref(v_dir_722_);
return v___x_731_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath(lean_object* v_ext_732_, lean_object* v_self_733_){
_start:
{
lean_object* v_lib_734_; lean_object* v_pkg_735_; lean_object* v_config_736_; lean_object* v_name_737_; lean_object* v_dir_738_; lean_object* v_buildDir_739_; lean_object* v_leanLibDir_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v_lib_734_ = lean_ctor_get(v_self_733_, 0);
v_pkg_735_ = lean_ctor_get(v_lib_734_, 0);
lean_inc_ref(v_pkg_735_);
v_config_736_ = lean_ctor_get(v_pkg_735_, 6);
lean_inc_ref(v_config_736_);
v_name_737_ = lean_ctor_get(v_self_733_, 1);
lean_inc(v_name_737_);
lean_dec_ref(v_self_733_);
v_dir_738_ = lean_ctor_get(v_pkg_735_, 4);
lean_inc_ref(v_dir_738_);
lean_dec_ref(v_pkg_735_);
v_buildDir_739_ = lean_ctor_get(v_config_736_, 5);
lean_inc_ref(v_buildDir_739_);
v_leanLibDir_740_ = lean_ctor_get(v_config_736_, 6);
lean_inc_ref(v_leanLibDir_740_);
lean_dec_ref(v_config_736_);
v___x_741_ = l_System_FilePath_normalize(v_buildDir_739_);
v___x_742_ = l_Lake_joinRelative(v_dir_738_, v___x_741_);
v___x_743_ = l_System_FilePath_normalize(v_leanLibDir_740_);
v___x_744_ = l_Lake_joinRelative(v___x_742_, v___x_743_);
v___x_745_ = l_Lean_modToFilePath(v___x_744_, v_name_737_, v_ext_732_);
lean_dec_ref(v___x_744_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath___boxed(lean_object* v_ext_746_, lean_object* v_self_747_){
_start:
{
lean_object* v_res_748_; 
v_res_748_ = l_Lake_Module_leanLibPath(v_ext_746_, v_self_747_);
lean_dec_ref(v_ext_746_);
return v_res_748_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibDir(lean_object* v_self_749_){
_start:
{
lean_object* v_lib_750_; lean_object* v_pkg_751_; lean_object* v_config_752_; lean_object* v_name_753_; lean_object* v_dir_754_; lean_object* v_buildDir_755_; lean_object* v_leanLibDir_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; lean_object* v___x_760_; lean_object* v___x_761_; lean_object* v___x_762_; lean_object* v___x_763_; 
v_lib_750_ = lean_ctor_get(v_self_749_, 0);
v_pkg_751_ = lean_ctor_get(v_lib_750_, 0);
lean_inc_ref(v_pkg_751_);
v_config_752_ = lean_ctor_get(v_pkg_751_, 6);
lean_inc_ref(v_config_752_);
v_name_753_ = lean_ctor_get(v_self_749_, 1);
lean_inc(v_name_753_);
lean_dec_ref(v_self_749_);
v_dir_754_ = lean_ctor_get(v_pkg_751_, 4);
lean_inc_ref(v_dir_754_);
lean_dec_ref(v_pkg_751_);
v_buildDir_755_ = lean_ctor_get(v_config_752_, 5);
lean_inc_ref(v_buildDir_755_);
v_leanLibDir_756_ = lean_ctor_get(v_config_752_, 6);
lean_inc_ref(v_leanLibDir_756_);
lean_dec_ref(v_config_752_);
v___x_757_ = l_System_FilePath_normalize(v_buildDir_755_);
v___x_758_ = l_Lake_joinRelative(v_dir_754_, v___x_757_);
v___x_759_ = l_System_FilePath_normalize(v_leanLibDir_756_);
v___x_760_ = l_Lake_joinRelative(v___x_758_, v___x_759_);
v___x_761_ = l_Lean_Name_getPrefix(v_name_753_);
lean_dec(v_name_753_);
v___x_762_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_763_ = l_Lean_modToFilePath(v___x_760_, v___x_761_, v___x_762_);
lean_dec_ref(v___x_760_);
return v___x_763_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanFile(lean_object* v_self_765_){
_start:
{
lean_object* v_lib_766_; lean_object* v_pkg_767_; lean_object* v_config_768_; lean_object* v_name_769_; lean_object* v_dir_770_; lean_object* v_buildDir_771_; lean_object* v_leanLibDir_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; 
v_lib_766_ = lean_ctor_get(v_self_765_, 0);
v_pkg_767_ = lean_ctor_get(v_lib_766_, 0);
lean_inc_ref(v_pkg_767_);
v_config_768_ = lean_ctor_get(v_pkg_767_, 6);
lean_inc_ref(v_config_768_);
v_name_769_ = lean_ctor_get(v_self_765_, 1);
lean_inc(v_name_769_);
lean_dec_ref(v_self_765_);
v_dir_770_ = lean_ctor_get(v_pkg_767_, 4);
lean_inc_ref(v_dir_770_);
lean_dec_ref(v_pkg_767_);
v_buildDir_771_ = lean_ctor_get(v_config_768_, 5);
lean_inc_ref(v_buildDir_771_);
v_leanLibDir_772_ = lean_ctor_get(v_config_768_, 6);
lean_inc_ref(v_leanLibDir_772_);
lean_dec_ref(v_config_768_);
v___x_773_ = ((lean_object*)(l_Lake_Module_oleanFile___closed__0));
v___x_774_ = l_System_FilePath_normalize(v_buildDir_771_);
v___x_775_ = l_Lake_joinRelative(v_dir_770_, v___x_774_);
v___x_776_ = l_System_FilePath_normalize(v_leanLibDir_772_);
v___x_777_ = l_Lake_joinRelative(v___x_775_, v___x_776_);
v___x_778_ = l_Lean_modToFilePath(v___x_777_, v_name_769_, v___x_773_);
lean_dec_ref(v___x_777_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanServerFile(lean_object* v_self_780_){
_start:
{
lean_object* v_lib_781_; lean_object* v_pkg_782_; lean_object* v_config_783_; lean_object* v_name_784_; lean_object* v_dir_785_; lean_object* v_buildDir_786_; lean_object* v_leanLibDir_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___x_793_; 
v_lib_781_ = lean_ctor_get(v_self_780_, 0);
v_pkg_782_ = lean_ctor_get(v_lib_781_, 0);
lean_inc_ref(v_pkg_782_);
v_config_783_ = lean_ctor_get(v_pkg_782_, 6);
lean_inc_ref(v_config_783_);
v_name_784_ = lean_ctor_get(v_self_780_, 1);
lean_inc(v_name_784_);
lean_dec_ref(v_self_780_);
v_dir_785_ = lean_ctor_get(v_pkg_782_, 4);
lean_inc_ref(v_dir_785_);
lean_dec_ref(v_pkg_782_);
v_buildDir_786_ = lean_ctor_get(v_config_783_, 5);
lean_inc_ref(v_buildDir_786_);
v_leanLibDir_787_ = lean_ctor_get(v_config_783_, 6);
lean_inc_ref(v_leanLibDir_787_);
lean_dec_ref(v_config_783_);
v___x_788_ = ((lean_object*)(l_Lake_Module_oleanServerFile___closed__0));
v___x_789_ = l_System_FilePath_normalize(v_buildDir_786_);
v___x_790_ = l_Lake_joinRelative(v_dir_785_, v___x_789_);
v___x_791_ = l_System_FilePath_normalize(v_leanLibDir_787_);
v___x_792_ = l_Lake_joinRelative(v___x_790_, v___x_791_);
v___x_793_ = l_Lean_modToFilePath(v___x_792_, v_name_784_, v___x_788_);
lean_dec_ref(v___x_792_);
return v___x_793_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanPrivateFile(lean_object* v_self_795_){
_start:
{
lean_object* v_lib_796_; lean_object* v_pkg_797_; lean_object* v_config_798_; lean_object* v_name_799_; lean_object* v_dir_800_; lean_object* v_buildDir_801_; lean_object* v_leanLibDir_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; 
v_lib_796_ = lean_ctor_get(v_self_795_, 0);
v_pkg_797_ = lean_ctor_get(v_lib_796_, 0);
lean_inc_ref(v_pkg_797_);
v_config_798_ = lean_ctor_get(v_pkg_797_, 6);
lean_inc_ref(v_config_798_);
v_name_799_ = lean_ctor_get(v_self_795_, 1);
lean_inc(v_name_799_);
lean_dec_ref(v_self_795_);
v_dir_800_ = lean_ctor_get(v_pkg_797_, 4);
lean_inc_ref(v_dir_800_);
lean_dec_ref(v_pkg_797_);
v_buildDir_801_ = lean_ctor_get(v_config_798_, 5);
lean_inc_ref(v_buildDir_801_);
v_leanLibDir_802_ = lean_ctor_get(v_config_798_, 6);
lean_inc_ref(v_leanLibDir_802_);
lean_dec_ref(v_config_798_);
v___x_803_ = ((lean_object*)(l_Lake_Module_oleanPrivateFile___closed__0));
v___x_804_ = l_System_FilePath_normalize(v_buildDir_801_);
v___x_805_ = l_Lake_joinRelative(v_dir_800_, v___x_804_);
v___x_806_ = l_System_FilePath_normalize(v_leanLibDir_802_);
v___x_807_ = l_Lake_joinRelative(v___x_805_, v___x_806_);
v___x_808_ = l_Lean_modToFilePath(v___x_807_, v_name_799_, v___x_803_);
lean_dec_ref(v___x_807_);
return v___x_808_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_ileanFile(lean_object* v_self_810_){
_start:
{
lean_object* v_lib_811_; lean_object* v_pkg_812_; lean_object* v_config_813_; lean_object* v_name_814_; lean_object* v_dir_815_; lean_object* v_buildDir_816_; lean_object* v_leanLibDir_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; 
v_lib_811_ = lean_ctor_get(v_self_810_, 0);
v_pkg_812_ = lean_ctor_get(v_lib_811_, 0);
lean_inc_ref(v_pkg_812_);
v_config_813_ = lean_ctor_get(v_pkg_812_, 6);
lean_inc_ref(v_config_813_);
v_name_814_ = lean_ctor_get(v_self_810_, 1);
lean_inc(v_name_814_);
lean_dec_ref(v_self_810_);
v_dir_815_ = lean_ctor_get(v_pkg_812_, 4);
lean_inc_ref(v_dir_815_);
lean_dec_ref(v_pkg_812_);
v_buildDir_816_ = lean_ctor_get(v_config_813_, 5);
lean_inc_ref(v_buildDir_816_);
v_leanLibDir_817_ = lean_ctor_get(v_config_813_, 6);
lean_inc_ref(v_leanLibDir_817_);
lean_dec_ref(v_config_813_);
v___x_818_ = ((lean_object*)(l_Lake_Module_ileanFile___closed__0));
v___x_819_ = l_System_FilePath_normalize(v_buildDir_816_);
v___x_820_ = l_Lake_joinRelative(v_dir_815_, v___x_819_);
v___x_821_ = l_System_FilePath_normalize(v_leanLibDir_817_);
v___x_822_ = l_Lake_joinRelative(v___x_820_, v___x_821_);
v___x_823_ = l_Lean_modToFilePath(v___x_822_, v_name_814_, v___x_818_);
lean_dec_ref(v___x_822_);
return v___x_823_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irSigFile(lean_object* v_self_825_){
_start:
{
lean_object* v_lib_826_; lean_object* v_pkg_827_; lean_object* v_config_828_; lean_object* v_name_829_; lean_object* v_dir_830_; lean_object* v_buildDir_831_; lean_object* v_leanLibDir_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v_lib_826_ = lean_ctor_get(v_self_825_, 0);
v_pkg_827_ = lean_ctor_get(v_lib_826_, 0);
lean_inc_ref(v_pkg_827_);
v_config_828_ = lean_ctor_get(v_pkg_827_, 6);
lean_inc_ref(v_config_828_);
v_name_829_ = lean_ctor_get(v_self_825_, 1);
lean_inc(v_name_829_);
lean_dec_ref(v_self_825_);
v_dir_830_ = lean_ctor_get(v_pkg_827_, 4);
lean_inc_ref(v_dir_830_);
lean_dec_ref(v_pkg_827_);
v_buildDir_831_ = lean_ctor_get(v_config_828_, 5);
lean_inc_ref(v_buildDir_831_);
v_leanLibDir_832_ = lean_ctor_get(v_config_828_, 6);
lean_inc_ref(v_leanLibDir_832_);
lean_dec_ref(v_config_828_);
v___x_833_ = ((lean_object*)(l_Lake_Module_irSigFile___closed__0));
v___x_834_ = l_System_FilePath_normalize(v_buildDir_831_);
v___x_835_ = l_Lake_joinRelative(v_dir_830_, v___x_834_);
v___x_836_ = l_System_FilePath_normalize(v_leanLibDir_832_);
v___x_837_ = l_Lake_joinRelative(v___x_835_, v___x_836_);
v___x_838_ = l_Lean_modToFilePath(v___x_837_, v_name_829_, v___x_833_);
lean_dec_ref(v___x_837_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irFile(lean_object* v_self_840_){
_start:
{
lean_object* v_lib_841_; lean_object* v_pkg_842_; lean_object* v_config_843_; lean_object* v_name_844_; lean_object* v_dir_845_; lean_object* v_buildDir_846_; lean_object* v_leanLibDir_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; 
v_lib_841_ = lean_ctor_get(v_self_840_, 0);
v_pkg_842_ = lean_ctor_get(v_lib_841_, 0);
lean_inc_ref(v_pkg_842_);
v_config_843_ = lean_ctor_get(v_pkg_842_, 6);
lean_inc_ref(v_config_843_);
v_name_844_ = lean_ctor_get(v_self_840_, 1);
lean_inc(v_name_844_);
lean_dec_ref(v_self_840_);
v_dir_845_ = lean_ctor_get(v_pkg_842_, 4);
lean_inc_ref(v_dir_845_);
lean_dec_ref(v_pkg_842_);
v_buildDir_846_ = lean_ctor_get(v_config_843_, 5);
lean_inc_ref(v_buildDir_846_);
v_leanLibDir_847_ = lean_ctor_get(v_config_843_, 6);
lean_inc_ref(v_leanLibDir_847_);
lean_dec_ref(v_config_843_);
v___x_848_ = ((lean_object*)(l_Lake_Module_irFile___closed__0));
v___x_849_ = l_System_FilePath_normalize(v_buildDir_846_);
v___x_850_ = l_Lake_joinRelative(v_dir_845_, v___x_849_);
v___x_851_ = l_System_FilePath_normalize(v_leanLibDir_847_);
v___x_852_ = l_Lake_joinRelative(v___x_850_, v___x_851_);
v___x_853_ = l_Lean_modToFilePath(v___x_852_, v_name_844_, v___x_848_);
lean_dec_ref(v___x_852_);
return v___x_853_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_traceFile(lean_object* v_self_855_){
_start:
{
lean_object* v_lib_856_; lean_object* v_pkg_857_; lean_object* v_config_858_; lean_object* v_name_859_; lean_object* v_dir_860_; lean_object* v_buildDir_861_; lean_object* v_leanLibDir_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; 
v_lib_856_ = lean_ctor_get(v_self_855_, 0);
v_pkg_857_ = lean_ctor_get(v_lib_856_, 0);
lean_inc_ref(v_pkg_857_);
v_config_858_ = lean_ctor_get(v_pkg_857_, 6);
lean_inc_ref(v_config_858_);
v_name_859_ = lean_ctor_get(v_self_855_, 1);
lean_inc(v_name_859_);
lean_dec_ref(v_self_855_);
v_dir_860_ = lean_ctor_get(v_pkg_857_, 4);
lean_inc_ref(v_dir_860_);
lean_dec_ref(v_pkg_857_);
v_buildDir_861_ = lean_ctor_get(v_config_858_, 5);
lean_inc_ref(v_buildDir_861_);
v_leanLibDir_862_ = lean_ctor_get(v_config_858_, 6);
lean_inc_ref(v_leanLibDir_862_);
lean_dec_ref(v_config_858_);
v___x_863_ = ((lean_object*)(l_Lake_Module_traceFile___closed__0));
v___x_864_ = l_System_FilePath_normalize(v_buildDir_861_);
v___x_865_ = l_Lake_joinRelative(v_dir_860_, v___x_864_);
v___x_866_ = l_System_FilePath_normalize(v_leanLibDir_862_);
v___x_867_ = l_Lake_joinRelative(v___x_865_, v___x_866_);
v___x_868_ = l_Lean_modToFilePath(v___x_867_, v_name_859_, v___x_863_);
lean_dec_ref(v___x_867_);
return v___x_868_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irTraceFile(lean_object* v_self_870_){
_start:
{
lean_object* v_lib_871_; lean_object* v_pkg_872_; lean_object* v_config_873_; lean_object* v_name_874_; lean_object* v_dir_875_; lean_object* v_buildDir_876_; lean_object* v_leanLibDir_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; 
v_lib_871_ = lean_ctor_get(v_self_870_, 0);
v_pkg_872_ = lean_ctor_get(v_lib_871_, 0);
lean_inc_ref(v_pkg_872_);
v_config_873_ = lean_ctor_get(v_pkg_872_, 6);
lean_inc_ref(v_config_873_);
v_name_874_ = lean_ctor_get(v_self_870_, 1);
lean_inc(v_name_874_);
lean_dec_ref(v_self_870_);
v_dir_875_ = lean_ctor_get(v_pkg_872_, 4);
lean_inc_ref(v_dir_875_);
lean_dec_ref(v_pkg_872_);
v_buildDir_876_ = lean_ctor_get(v_config_873_, 5);
lean_inc_ref(v_buildDir_876_);
v_leanLibDir_877_ = lean_ctor_get(v_config_873_, 6);
lean_inc_ref(v_leanLibDir_877_);
lean_dec_ref(v_config_873_);
v___x_878_ = ((lean_object*)(l_Lake_Module_irTraceFile___closed__0));
v___x_879_ = l_System_FilePath_normalize(v_buildDir_876_);
v___x_880_ = l_Lake_joinRelative(v_dir_875_, v___x_879_);
v___x_881_ = l_System_FilePath_normalize(v_leanLibDir_877_);
v___x_882_ = l_Lake_joinRelative(v___x_880_, v___x_881_);
v___x_883_ = l_Lean_modToFilePath(v___x_882_, v_name_874_, v___x_878_);
lean_dec_ref(v___x_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irPath(lean_object* v_ext_884_, lean_object* v_self_885_){
_start:
{
lean_object* v_lib_886_; lean_object* v_pkg_887_; lean_object* v_config_888_; lean_object* v_name_889_; lean_object* v_dir_890_; lean_object* v_buildDir_891_; lean_object* v_irDir_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
v_lib_886_ = lean_ctor_get(v_self_885_, 0);
v_pkg_887_ = lean_ctor_get(v_lib_886_, 0);
lean_inc_ref(v_pkg_887_);
v_config_888_ = lean_ctor_get(v_pkg_887_, 6);
lean_inc_ref(v_config_888_);
v_name_889_ = lean_ctor_get(v_self_885_, 1);
lean_inc(v_name_889_);
lean_dec_ref(v_self_885_);
v_dir_890_ = lean_ctor_get(v_pkg_887_, 4);
lean_inc_ref(v_dir_890_);
lean_dec_ref(v_pkg_887_);
v_buildDir_891_ = lean_ctor_get(v_config_888_, 5);
lean_inc_ref(v_buildDir_891_);
v_irDir_892_ = lean_ctor_get(v_config_888_, 9);
lean_inc_ref(v_irDir_892_);
lean_dec_ref(v_config_888_);
v___x_893_ = l_System_FilePath_normalize(v_buildDir_891_);
v___x_894_ = l_Lake_joinRelative(v_dir_890_, v___x_893_);
v___x_895_ = l_System_FilePath_normalize(v_irDir_892_);
v___x_896_ = l_Lake_joinRelative(v___x_894_, v___x_895_);
v___x_897_ = l_Lean_modToFilePath(v___x_896_, v_name_889_, v_ext_884_);
lean_dec_ref(v___x_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irPath___boxed(lean_object* v_ext_898_, lean_object* v_self_899_){
_start:
{
lean_object* v_res_900_; 
v_res_900_ = l_Lake_Module_irPath(v_ext_898_, v_self_899_);
lean_dec_ref(v_ext_898_);
return v_res_900_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irDir(lean_object* v_self_901_){
_start:
{
lean_object* v_lib_902_; lean_object* v_pkg_903_; lean_object* v_config_904_; lean_object* v_name_905_; lean_object* v_dir_906_; lean_object* v_buildDir_907_; lean_object* v_irDir_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v_lib_902_ = lean_ctor_get(v_self_901_, 0);
v_pkg_903_ = lean_ctor_get(v_lib_902_, 0);
lean_inc_ref(v_pkg_903_);
v_config_904_ = lean_ctor_get(v_pkg_903_, 6);
lean_inc_ref(v_config_904_);
v_name_905_ = lean_ctor_get(v_self_901_, 1);
lean_inc(v_name_905_);
lean_dec_ref(v_self_901_);
v_dir_906_ = lean_ctor_get(v_pkg_903_, 4);
lean_inc_ref(v_dir_906_);
lean_dec_ref(v_pkg_903_);
v_buildDir_907_ = lean_ctor_get(v_config_904_, 5);
lean_inc_ref(v_buildDir_907_);
v_irDir_908_ = lean_ctor_get(v_config_904_, 9);
lean_inc_ref(v_irDir_908_);
lean_dec_ref(v_config_904_);
v___x_909_ = l_System_FilePath_normalize(v_buildDir_907_);
v___x_910_ = l_Lake_joinRelative(v_dir_906_, v___x_909_);
v___x_911_ = l_System_FilePath_normalize(v_irDir_908_);
v___x_912_ = l_Lake_joinRelative(v___x_910_, v___x_911_);
v___x_913_ = l_Lean_Name_getPrefix(v_name_905_);
lean_dec(v_name_905_);
v___x_914_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_915_ = l_Lean_modToFilePath(v___x_912_, v___x_913_, v___x_914_);
lean_dec_ref(v___x_912_);
return v___x_915_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_setupFile(lean_object* v_self_917_){
_start:
{
lean_object* v_lib_918_; lean_object* v_pkg_919_; lean_object* v_config_920_; lean_object* v_name_921_; lean_object* v_dir_922_; lean_object* v_buildDir_923_; lean_object* v_irDir_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; lean_object* v___x_930_; 
v_lib_918_ = lean_ctor_get(v_self_917_, 0);
v_pkg_919_ = lean_ctor_get(v_lib_918_, 0);
lean_inc_ref(v_pkg_919_);
v_config_920_ = lean_ctor_get(v_pkg_919_, 6);
lean_inc_ref(v_config_920_);
v_name_921_ = lean_ctor_get(v_self_917_, 1);
lean_inc(v_name_921_);
lean_dec_ref(v_self_917_);
v_dir_922_ = lean_ctor_get(v_pkg_919_, 4);
lean_inc_ref(v_dir_922_);
lean_dec_ref(v_pkg_919_);
v_buildDir_923_ = lean_ctor_get(v_config_920_, 5);
lean_inc_ref(v_buildDir_923_);
v_irDir_924_ = lean_ctor_get(v_config_920_, 9);
lean_inc_ref(v_irDir_924_);
lean_dec_ref(v_config_920_);
v___x_925_ = ((lean_object*)(l_Lake_Module_setupFile___closed__0));
v___x_926_ = l_System_FilePath_normalize(v_buildDir_923_);
v___x_927_ = l_Lake_joinRelative(v_dir_922_, v___x_926_);
v___x_928_ = l_System_FilePath_normalize(v_irDir_924_);
v___x_929_ = l_Lake_joinRelative(v___x_927_, v___x_928_);
v___x_930_ = l_Lean_modToFilePath(v___x_929_, v_name_921_, v___x_925_);
lean_dec_ref(v___x_929_);
return v___x_930_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irSetupFile(lean_object* v_self_932_){
_start:
{
lean_object* v_lib_933_; lean_object* v_pkg_934_; lean_object* v_config_935_; lean_object* v_name_936_; lean_object* v_dir_937_; lean_object* v_buildDir_938_; lean_object* v_irDir_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; 
v_lib_933_ = lean_ctor_get(v_self_932_, 0);
v_pkg_934_ = lean_ctor_get(v_lib_933_, 0);
lean_inc_ref(v_pkg_934_);
v_config_935_ = lean_ctor_get(v_pkg_934_, 6);
lean_inc_ref(v_config_935_);
v_name_936_ = lean_ctor_get(v_self_932_, 1);
lean_inc(v_name_936_);
lean_dec_ref(v_self_932_);
v_dir_937_ = lean_ctor_get(v_pkg_934_, 4);
lean_inc_ref(v_dir_937_);
lean_dec_ref(v_pkg_934_);
v_buildDir_938_ = lean_ctor_get(v_config_935_, 5);
lean_inc_ref(v_buildDir_938_);
v_irDir_939_ = lean_ctor_get(v_config_935_, 9);
lean_inc_ref(v_irDir_939_);
lean_dec_ref(v_config_935_);
v___x_940_ = ((lean_object*)(l_Lake_Module_irSetupFile___closed__0));
v___x_941_ = l_System_FilePath_normalize(v_buildDir_938_);
v___x_942_ = l_Lake_joinRelative(v_dir_937_, v___x_941_);
v___x_943_ = l_System_FilePath_normalize(v_irDir_939_);
v___x_944_ = l_Lake_joinRelative(v___x_942_, v___x_943_);
v___x_945_ = l_Lean_modToFilePath(v___x_944_, v_name_936_, v___x_940_);
lean_dec_ref(v___x_944_);
return v___x_945_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_cFile(lean_object* v_self_947_){
_start:
{
lean_object* v_lib_948_; lean_object* v_pkg_949_; lean_object* v_config_950_; lean_object* v_name_951_; lean_object* v_dir_952_; lean_object* v_buildDir_953_; lean_object* v_irDir_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; 
v_lib_948_ = lean_ctor_get(v_self_947_, 0);
v_pkg_949_ = lean_ctor_get(v_lib_948_, 0);
lean_inc_ref(v_pkg_949_);
v_config_950_ = lean_ctor_get(v_pkg_949_, 6);
lean_inc_ref(v_config_950_);
v_name_951_ = lean_ctor_get(v_self_947_, 1);
lean_inc(v_name_951_);
lean_dec_ref(v_self_947_);
v_dir_952_ = lean_ctor_get(v_pkg_949_, 4);
lean_inc_ref(v_dir_952_);
lean_dec_ref(v_pkg_949_);
v_buildDir_953_ = lean_ctor_get(v_config_950_, 5);
lean_inc_ref(v_buildDir_953_);
v_irDir_954_ = lean_ctor_get(v_config_950_, 9);
lean_inc_ref(v_irDir_954_);
lean_dec_ref(v_config_950_);
v___x_955_ = ((lean_object*)(l_Lake_Module_cFile___closed__0));
v___x_956_ = l_System_FilePath_normalize(v_buildDir_953_);
v___x_957_ = l_Lake_joinRelative(v_dir_952_, v___x_956_);
v___x_958_ = l_System_FilePath_normalize(v_irDir_954_);
v___x_959_ = l_Lake_joinRelative(v___x_957_, v___x_958_);
v___x_960_ = l_Lean_modToFilePath(v___x_959_, v_name_951_, v___x_955_);
lean_dec_ref(v___x_959_);
return v___x_960_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_coExportFile(lean_object* v_self_962_){
_start:
{
lean_object* v_lib_963_; lean_object* v_pkg_964_; lean_object* v_config_965_; lean_object* v_name_966_; lean_object* v_dir_967_; lean_object* v_buildDir_968_; lean_object* v_irDir_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; 
v_lib_963_ = lean_ctor_get(v_self_962_, 0);
v_pkg_964_ = lean_ctor_get(v_lib_963_, 0);
lean_inc_ref(v_pkg_964_);
v_config_965_ = lean_ctor_get(v_pkg_964_, 6);
lean_inc_ref(v_config_965_);
v_name_966_ = lean_ctor_get(v_self_962_, 1);
lean_inc(v_name_966_);
lean_dec_ref(v_self_962_);
v_dir_967_ = lean_ctor_get(v_pkg_964_, 4);
lean_inc_ref(v_dir_967_);
lean_dec_ref(v_pkg_964_);
v_buildDir_968_ = lean_ctor_get(v_config_965_, 5);
lean_inc_ref(v_buildDir_968_);
v_irDir_969_ = lean_ctor_get(v_config_965_, 9);
lean_inc_ref(v_irDir_969_);
lean_dec_ref(v_config_965_);
v___x_970_ = ((lean_object*)(l_Lake_Module_coExportFile___closed__0));
v___x_971_ = l_System_FilePath_normalize(v_buildDir_968_);
v___x_972_ = l_Lake_joinRelative(v_dir_967_, v___x_971_);
v___x_973_ = l_System_FilePath_normalize(v_irDir_969_);
v___x_974_ = l_Lake_joinRelative(v___x_972_, v___x_973_);
v___x_975_ = l_Lean_modToFilePath(v___x_974_, v_name_966_, v___x_970_);
lean_dec_ref(v___x_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_coNoExportFile(lean_object* v_self_977_){
_start:
{
lean_object* v_lib_978_; lean_object* v_pkg_979_; lean_object* v_config_980_; lean_object* v_name_981_; lean_object* v_dir_982_; lean_object* v_buildDir_983_; lean_object* v_irDir_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; lean_object* v___x_990_; 
v_lib_978_ = lean_ctor_get(v_self_977_, 0);
v_pkg_979_ = lean_ctor_get(v_lib_978_, 0);
lean_inc_ref(v_pkg_979_);
v_config_980_ = lean_ctor_get(v_pkg_979_, 6);
lean_inc_ref(v_config_980_);
v_name_981_ = lean_ctor_get(v_self_977_, 1);
lean_inc(v_name_981_);
lean_dec_ref(v_self_977_);
v_dir_982_ = lean_ctor_get(v_pkg_979_, 4);
lean_inc_ref(v_dir_982_);
lean_dec_ref(v_pkg_979_);
v_buildDir_983_ = lean_ctor_get(v_config_980_, 5);
lean_inc_ref(v_buildDir_983_);
v_irDir_984_ = lean_ctor_get(v_config_980_, 9);
lean_inc_ref(v_irDir_984_);
lean_dec_ref(v_config_980_);
v___x_985_ = ((lean_object*)(l_Lake_Module_coNoExportFile___closed__0));
v___x_986_ = l_System_FilePath_normalize(v_buildDir_983_);
v___x_987_ = l_Lake_joinRelative(v_dir_982_, v___x_986_);
v___x_988_ = l_System_FilePath_normalize(v_irDir_984_);
v___x_989_ = l_Lake_joinRelative(v___x_987_, v___x_988_);
v___x_990_ = l_Lean_modToFilePath(v___x_989_, v_name_981_, v___x_985_);
lean_dec_ref(v___x_989_);
return v___x_990_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcFile(lean_object* v_self_992_){
_start:
{
lean_object* v_lib_993_; lean_object* v_pkg_994_; lean_object* v_config_995_; lean_object* v_name_996_; lean_object* v_dir_997_; lean_object* v_buildDir_998_; lean_object* v_irDir_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; 
v_lib_993_ = lean_ctor_get(v_self_992_, 0);
v_pkg_994_ = lean_ctor_get(v_lib_993_, 0);
lean_inc_ref(v_pkg_994_);
v_config_995_ = lean_ctor_get(v_pkg_994_, 6);
lean_inc_ref(v_config_995_);
v_name_996_ = lean_ctor_get(v_self_992_, 1);
lean_inc(v_name_996_);
lean_dec_ref(v_self_992_);
v_dir_997_ = lean_ctor_get(v_pkg_994_, 4);
lean_inc_ref(v_dir_997_);
lean_dec_ref(v_pkg_994_);
v_buildDir_998_ = lean_ctor_get(v_config_995_, 5);
lean_inc_ref(v_buildDir_998_);
v_irDir_999_ = lean_ctor_get(v_config_995_, 9);
lean_inc_ref(v_irDir_999_);
lean_dec_ref(v_config_995_);
v___x_1000_ = ((lean_object*)(l_Lake_Module_bcFile___closed__0));
v___x_1001_ = l_System_FilePath_normalize(v_buildDir_998_);
v___x_1002_ = l_Lake_joinRelative(v_dir_997_, v___x_1001_);
v___x_1003_ = l_System_FilePath_normalize(v_irDir_999_);
v___x_1004_ = l_Lake_joinRelative(v___x_1002_, v___x_1003_);
v___x_1005_ = l_Lean_modToFilePath(v___x_1004_, v_name_996_, v___x_1000_);
lean_dec_ref(v___x_1004_);
return v___x_1005_;
}
}
static uint8_t _init_l_Lake_Module_bcFile_x3f___closed__0(void){
_start:
{
lean_object* v___x_1006_; uint8_t v___x_1007_; 
v___x_1006_ = lean_box(0);
v___x_1007_ = lean_internal_has_llvm_backend(v___x_1006_);
return v___x_1007_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcFile_x3f(lean_object* v_self_1008_){
_start:
{
uint8_t v___x_1009_; 
v___x_1009_ = lean_uint8_once(&l_Lake_Module_bcFile_x3f___closed__0, &l_Lake_Module_bcFile_x3f___closed__0_once, _init_l_Lake_Module_bcFile_x3f___closed__0);
if (v___x_1009_ == 0)
{
lean_object* v___x_1010_; 
lean_dec_ref(v_self_1008_);
v___x_1010_ = lean_box(0);
return v___x_1010_;
}
else
{
lean_object* v_lib_1011_; lean_object* v_pkg_1012_; lean_object* v_config_1013_; lean_object* v_name_1014_; lean_object* v_dir_1015_; lean_object* v_buildDir_1016_; lean_object* v_irDir_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; lean_object* v___x_1024_; 
v_lib_1011_ = lean_ctor_get(v_self_1008_, 0);
v_pkg_1012_ = lean_ctor_get(v_lib_1011_, 0);
lean_inc_ref(v_pkg_1012_);
v_config_1013_ = lean_ctor_get(v_pkg_1012_, 6);
lean_inc_ref(v_config_1013_);
v_name_1014_ = lean_ctor_get(v_self_1008_, 1);
lean_inc(v_name_1014_);
lean_dec_ref(v_self_1008_);
v_dir_1015_ = lean_ctor_get(v_pkg_1012_, 4);
lean_inc_ref(v_dir_1015_);
lean_dec_ref(v_pkg_1012_);
v_buildDir_1016_ = lean_ctor_get(v_config_1013_, 5);
lean_inc_ref(v_buildDir_1016_);
v_irDir_1017_ = lean_ctor_get(v_config_1013_, 9);
lean_inc_ref(v_irDir_1017_);
lean_dec_ref(v_config_1013_);
v___x_1018_ = ((lean_object*)(l_Lake_Module_bcFile___closed__0));
v___x_1019_ = l_System_FilePath_normalize(v_buildDir_1016_);
v___x_1020_ = l_Lake_joinRelative(v_dir_1015_, v___x_1019_);
v___x_1021_ = l_System_FilePath_normalize(v_irDir_1017_);
v___x_1022_ = l_Lake_joinRelative(v___x_1020_, v___x_1021_);
v___x_1023_ = l_Lean_modToFilePath(v___x_1022_, v_name_1014_, v___x_1018_);
lean_dec_ref(v___x_1022_);
v___x_1024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
return v___x_1024_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcoFile(lean_object* v_self_1026_){
_start:
{
lean_object* v_lib_1027_; lean_object* v_pkg_1028_; lean_object* v_config_1029_; lean_object* v_name_1030_; lean_object* v_dir_1031_; lean_object* v_buildDir_1032_; lean_object* v_irDir_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v_lib_1027_ = lean_ctor_get(v_self_1026_, 0);
v_pkg_1028_ = lean_ctor_get(v_lib_1027_, 0);
lean_inc_ref(v_pkg_1028_);
v_config_1029_ = lean_ctor_get(v_pkg_1028_, 6);
lean_inc_ref(v_config_1029_);
v_name_1030_ = lean_ctor_get(v_self_1026_, 1);
lean_inc(v_name_1030_);
lean_dec_ref(v_self_1026_);
v_dir_1031_ = lean_ctor_get(v_pkg_1028_, 4);
lean_inc_ref(v_dir_1031_);
lean_dec_ref(v_pkg_1028_);
v_buildDir_1032_ = lean_ctor_get(v_config_1029_, 5);
lean_inc_ref(v_buildDir_1032_);
v_irDir_1033_ = lean_ctor_get(v_config_1029_, 9);
lean_inc_ref(v_irDir_1033_);
lean_dec_ref(v_config_1029_);
v___x_1034_ = ((lean_object*)(l_Lake_Module_bcoFile___closed__0));
v___x_1035_ = l_System_FilePath_normalize(v_buildDir_1032_);
v___x_1036_ = l_Lake_joinRelative(v_dir_1031_, v___x_1035_);
v___x_1037_ = l_System_FilePath_normalize(v_irDir_1033_);
v___x_1038_ = l_Lake_joinRelative(v___x_1036_, v___x_1037_);
v___x_1039_ = l_Lean_modToFilePath(v___x_1038_, v_name_1030_, v___x_1034_);
lean_dec_ref(v___x_1038_);
return v___x_1039_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_ltarFile(lean_object* v_self_1041_){
_start:
{
lean_object* v_lib_1042_; lean_object* v_pkg_1043_; lean_object* v_config_1044_; lean_object* v_name_1045_; lean_object* v_dir_1046_; lean_object* v_buildDir_1047_; lean_object* v_irDir_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; lean_object* v___x_1054_; 
v_lib_1042_ = lean_ctor_get(v_self_1041_, 0);
v_pkg_1043_ = lean_ctor_get(v_lib_1042_, 0);
lean_inc_ref(v_pkg_1043_);
v_config_1044_ = lean_ctor_get(v_pkg_1043_, 6);
lean_inc_ref(v_config_1044_);
v_name_1045_ = lean_ctor_get(v_self_1041_, 1);
lean_inc(v_name_1045_);
lean_dec_ref(v_self_1041_);
v_dir_1046_ = lean_ctor_get(v_pkg_1043_, 4);
lean_inc_ref(v_dir_1046_);
lean_dec_ref(v_pkg_1043_);
v_buildDir_1047_ = lean_ctor_get(v_config_1044_, 5);
lean_inc_ref(v_buildDir_1047_);
v_irDir_1048_ = lean_ctor_get(v_config_1044_, 9);
lean_inc_ref(v_irDir_1048_);
lean_dec_ref(v_config_1044_);
v___x_1049_ = ((lean_object*)(l_Lake_Module_ltarFile___closed__0));
v___x_1050_ = l_System_FilePath_normalize(v_buildDir_1047_);
v___x_1051_ = l_Lake_joinRelative(v_dir_1046_, v___x_1050_);
v___x_1052_ = l_System_FilePath_normalize(v_irDir_1048_);
v___x_1053_ = l_Lake_joinRelative(v___x_1051_, v___x_1052_);
v___x_1054_ = l_Lean_modToFilePath(v___x_1053_, v_name_1045_, v___x_1049_);
lean_dec_ref(v___x_1053_);
return v___x_1054_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibName(lean_object* v_self_1057_){
_start:
{
lean_object* v_lib_1058_; lean_object* v_name_1059_; lean_object* v_pkg_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; 
v_lib_1058_ = lean_ctor_get(v_self_1057_, 0);
lean_inc_ref(v_lib_1058_);
v_name_1059_ = lean_ctor_get(v_self_1057_, 1);
lean_inc(v_name_1059_);
lean_dec_ref(v_self_1057_);
v_pkg_1060_ = lean_ctor_get(v_lib_1058_, 0);
lean_inc_ref(v_pkg_1060_);
lean_dec_ref(v_lib_1058_);
v___x_1061_ = l_Lake_Package_id_x3f(v_pkg_1060_);
v___x_1062_ = l_Lean_mkModuleInitializationStem(v_name_1059_, v___x_1061_);
lean_dec(v___x_1061_);
lean_dec(v_name_1059_);
return v___x_1062_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibFile(lean_object* v_self_1064_){
_start:
{
lean_object* v_lib_1065_; lean_object* v_pkg_1066_; lean_object* v_config_1067_; lean_object* v_name_1068_; lean_object* v_dir_1069_; lean_object* v_buildDir_1070_; lean_object* v_leanLibDir_1071_; lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; lean_object* v___x_1081_; lean_object* v___x_1082_; 
v_lib_1065_ = lean_ctor_get(v_self_1064_, 0);
v_pkg_1066_ = lean_ctor_get(v_lib_1065_, 0);
lean_inc_ref(v_pkg_1066_);
v_config_1067_ = lean_ctor_get(v_pkg_1066_, 6);
v_name_1068_ = lean_ctor_get(v_self_1064_, 1);
lean_inc(v_name_1068_);
lean_dec_ref(v_self_1064_);
v_dir_1069_ = lean_ctor_get(v_pkg_1066_, 4);
v_buildDir_1070_ = lean_ctor_get(v_config_1067_, 5);
v_leanLibDir_1071_ = lean_ctor_get(v_config_1067_, 6);
lean_inc_ref(v_buildDir_1070_);
v___x_1072_ = l_System_FilePath_normalize(v_buildDir_1070_);
lean_inc_ref(v_dir_1069_);
v___x_1073_ = l_Lake_joinRelative(v_dir_1069_, v___x_1072_);
lean_inc_ref(v_leanLibDir_1071_);
v___x_1074_ = l_System_FilePath_normalize(v_leanLibDir_1071_);
v___x_1075_ = l_Lake_joinRelative(v___x_1073_, v___x_1074_);
v___x_1076_ = l_Lake_Package_id_x3f(v_pkg_1066_);
v___x_1077_ = l_Lean_mkModuleInitializationStem(v_name_1068_, v___x_1076_);
lean_dec(v___x_1076_);
lean_dec(v_name_1068_);
v___x_1078_ = ((lean_object*)(l_Lake_Module_dynlibFile___closed__0));
v___x_1079_ = lean_string_append(v___x_1077_, v___x_1078_);
v___x_1080_ = l_Lake_sharedLibExt;
v___x_1081_ = lean_string_append(v___x_1079_, v___x_1080_);
v___x_1082_ = l_Lake_joinRelative(v___x_1075_, v___x_1081_);
return v___x_1082_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions(lean_object* v_self_1083_){
_start:
{
lean_object* v_lib_1084_; lean_object* v_pkg_1085_; lean_object* v_config_1086_; lean_object* v_toLeanConfig_1087_; lean_object* v_config_1088_; lean_object* v_toLeanConfig_1089_; uint8_t v_buildType_1090_; lean_object* v_leanOptions_1091_; lean_object* v_moreServerOptions_1092_; uint8_t v_buildType_1093_; lean_object* v_leanOptions_1094_; lean_object* v_moreServerOptions_1095_; lean_object* v___x_1096_; uint8_t v___y_1098_; uint8_t v___x_1106_; 
v_lib_1084_ = lean_ctor_get(v_self_1083_, 0);
v_pkg_1085_ = lean_ctor_get(v_lib_1084_, 0);
v_config_1086_ = lean_ctor_get(v_pkg_1085_, 6);
v_toLeanConfig_1087_ = lean_ctor_get(v_config_1086_, 1);
v_config_1088_ = lean_ctor_get(v_lib_1084_, 2);
v_toLeanConfig_1089_ = lean_ctor_get(v_config_1088_, 0);
v_buildType_1090_ = lean_ctor_get_uint8(v_toLeanConfig_1087_, sizeof(void*)*13);
v_leanOptions_1091_ = lean_ctor_get(v_toLeanConfig_1087_, 0);
v_moreServerOptions_1092_ = lean_ctor_get(v_toLeanConfig_1087_, 4);
v_buildType_1093_ = lean_ctor_get_uint8(v_toLeanConfig_1089_, sizeof(void*)*13);
v_leanOptions_1094_ = lean_ctor_get(v_toLeanConfig_1089_, 0);
v_moreServerOptions_1095_ = lean_ctor_get(v_toLeanConfig_1089_, 4);
v___x_1096_ = lean_box(1);
v___x_1106_ = l_Lake_instOrdBuildType_ord(v_buildType_1090_, v_buildType_1093_);
if (v___x_1106_ == 2)
{
v___y_1098_ = v_buildType_1093_;
goto v___jp_1097_;
}
else
{
v___y_1098_ = v_buildType_1090_;
goto v___jp_1097_;
}
v___jp_1097_:
{
lean_object* v___x_1099_; lean_object* v___x_1100_; lean_object* v___x_1101_; lean_object* v___x_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; 
v___x_1099_ = l_Lake_BuildType_leanOptions(v___y_1098_);
v___x_1100_ = l_Lean_LeanOptions_append(v___x_1096_, v___x_1099_);
v___x_1101_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1091_);
v___x_1102_ = l_Lean_LeanOptions_appendArray(v___x_1101_, v_moreServerOptions_1092_);
v___x_1103_ = l_Lean_LeanOptions_append(v___x_1100_, v___x_1102_);
v___x_1104_ = l_Lean_LeanOptions_appendArray(v___x_1103_, v_leanOptions_1094_);
v___x_1105_ = l_Lean_LeanOptions_appendArray(v___x_1104_, v_moreServerOptions_1095_);
return v___x_1105_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions___boxed(lean_object* v_self_1107_){
_start:
{
lean_object* v_res_1108_; 
v_res_1108_ = l_Lake_Module_serverOptions(v_self_1107_);
lean_dec_ref(v_self_1107_);
return v_res_1108_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_buildType(lean_object* v_self_1109_){
_start:
{
lean_object* v_lib_1110_; lean_object* v_pkg_1111_; lean_object* v_config_1112_; lean_object* v_toLeanConfig_1113_; lean_object* v_config_1114_; lean_object* v_toLeanConfig_1115_; uint8_t v_buildType_1116_; uint8_t v_buildType_1117_; uint8_t v___x_1118_; 
v_lib_1110_ = lean_ctor_get(v_self_1109_, 0);
v_pkg_1111_ = lean_ctor_get(v_lib_1110_, 0);
v_config_1112_ = lean_ctor_get(v_pkg_1111_, 6);
v_toLeanConfig_1113_ = lean_ctor_get(v_config_1112_, 1);
v_config_1114_ = lean_ctor_get(v_lib_1110_, 2);
v_toLeanConfig_1115_ = lean_ctor_get(v_config_1114_, 0);
v_buildType_1116_ = lean_ctor_get_uint8(v_toLeanConfig_1113_, sizeof(void*)*13);
v_buildType_1117_ = lean_ctor_get_uint8(v_toLeanConfig_1115_, sizeof(void*)*13);
v___x_1118_ = l_Lake_instOrdBuildType_ord(v_buildType_1116_, v_buildType_1117_);
if (v___x_1118_ == 2)
{
return v_buildType_1117_;
}
else
{
return v_buildType_1116_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_buildType___boxed(lean_object* v_self_1119_){
_start:
{
uint8_t v_res_1120_; lean_object* v_r_1121_; 
v_res_1120_ = l_Lake_Module_buildType(v_self_1119_);
lean_dec_ref(v_self_1119_);
v_r_1121_ = lean_box(v_res_1120_);
return v_r_1121_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_backend(lean_object* v_self_1122_){
_start:
{
lean_object* v_lib_1123_; lean_object* v_config_1124_; lean_object* v_toLeanConfig_1125_; lean_object* v_pkg_1126_; lean_object* v_config_1127_; lean_object* v_toLeanConfig_1128_; uint8_t v_backend_1129_; uint8_t v_backend_1130_; uint8_t v___x_1131_; 
v_lib_1123_ = lean_ctor_get(v_self_1122_, 0);
v_config_1124_ = lean_ctor_get(v_lib_1123_, 2);
v_toLeanConfig_1125_ = lean_ctor_get(v_config_1124_, 0);
v_pkg_1126_ = lean_ctor_get(v_lib_1123_, 0);
v_config_1127_ = lean_ctor_get(v_pkg_1126_, 6);
v_toLeanConfig_1128_ = lean_ctor_get(v_config_1127_, 1);
v_backend_1129_ = lean_ctor_get_uint8(v_toLeanConfig_1125_, sizeof(void*)*13 + 1);
v_backend_1130_ = lean_ctor_get_uint8(v_toLeanConfig_1128_, sizeof(void*)*13 + 1);
v___x_1131_ = l_Lake_Backend_orPreferLeft(v_backend_1129_, v_backend_1130_);
return v___x_1131_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_backend___boxed(lean_object* v_self_1132_){
_start:
{
uint8_t v_res_1133_; lean_object* v_r_1134_; 
v_res_1133_ = l_Lake_Module_backend(v_self_1132_);
lean_dec_ref(v_self_1132_);
v_r_1134_ = lean_box(v_res_1133_);
return v_r_1134_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_allowImportAll(lean_object* v_self_1135_){
_start:
{
lean_object* v_lib_1136_; lean_object* v_config_1137_; uint8_t v_allowImportAll_1138_; 
v_lib_1136_ = lean_ctor_get(v_self_1135_, 0);
v_config_1137_ = lean_ctor_get(v_lib_1136_, 2);
v_allowImportAll_1138_ = lean_ctor_get_uint8(v_config_1137_, sizeof(void*)*9 + 3);
if (v_allowImportAll_1138_ == 0)
{
lean_object* v_pkg_1139_; lean_object* v_config_1140_; uint8_t v_allowImportAll_1141_; 
v_pkg_1139_ = lean_ctor_get(v_lib_1136_, 0);
v_config_1140_ = lean_ctor_get(v_pkg_1139_, 6);
v_allowImportAll_1141_ = lean_ctor_get_uint8(v_config_1140_, sizeof(void*)*29 + 5);
return v_allowImportAll_1141_;
}
else
{
return v_allowImportAll_1138_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_allowImportAll___boxed(lean_object* v_self_1142_){
_start:
{
uint8_t v_res_1143_; lean_object* v_r_1144_; 
v_res_1143_ = l_Lake_Module_allowImportAll(v_self_1142_);
lean_dec_ref(v_self_1142_);
v_r_1144_ = lean_box(v_res_1143_);
return v_r_1144_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_requiresModuleSystem(lean_object* v_self_1145_){
_start:
{
lean_object* v_lib_1146_; lean_object* v_config_1147_; lean_object* v_toLeanConfig_1148_; uint8_t v_requiresModuleSystem_1149_; 
v_lib_1146_ = lean_ctor_get(v_self_1145_, 0);
v_config_1147_ = lean_ctor_get(v_lib_1146_, 2);
v_toLeanConfig_1148_ = lean_ctor_get(v_config_1147_, 0);
v_requiresModuleSystem_1149_ = lean_ctor_get_uint8(v_toLeanConfig_1148_, sizeof(void*)*13 + 3);
if (v_requiresModuleSystem_1149_ == 0)
{
lean_object* v_pkg_1150_; lean_object* v_config_1151_; lean_object* v_toLeanConfig_1152_; uint8_t v_requiresModuleSystem_1153_; 
v_pkg_1150_ = lean_ctor_get(v_lib_1146_, 0);
v_config_1151_ = lean_ctor_get(v_pkg_1150_, 6);
v_toLeanConfig_1152_ = lean_ctor_get(v_config_1151_, 1);
v_requiresModuleSystem_1153_ = lean_ctor_get_uint8(v_toLeanConfig_1152_, sizeof(void*)*13 + 3);
return v_requiresModuleSystem_1153_;
}
else
{
return v_requiresModuleSystem_1149_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_requiresModuleSystem___boxed(lean_object* v_self_1154_){
_start:
{
uint8_t v_res_1155_; lean_object* v_r_1156_; 
v_res_1155_ = l_Lake_Module_requiresModuleSystem(v_self_1154_);
lean_dec_ref(v_self_1154_);
v_r_1156_ = lean_box(v_res_1155_);
return v_r_1156_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_allowNonModules(lean_object* v_self_1157_){
_start:
{
lean_object* v_lib_1158_; lean_object* v_config_1159_; lean_object* v_toLeanConfig_1160_; uint8_t v_allowNonModules_1161_; 
v_lib_1158_ = lean_ctor_get(v_self_1157_, 0);
v_config_1159_ = lean_ctor_get(v_lib_1158_, 2);
v_toLeanConfig_1160_ = lean_ctor_get(v_config_1159_, 0);
v_allowNonModules_1161_ = lean_ctor_get_uint8(v_toLeanConfig_1160_, sizeof(void*)*13 + 4);
if (v_allowNonModules_1161_ == 0)
{
lean_object* v_pkg_1162_; lean_object* v_config_1163_; lean_object* v_toLeanConfig_1164_; uint8_t v_allowNonModules_1165_; 
v_pkg_1162_ = lean_ctor_get(v_lib_1158_, 0);
v_config_1163_ = lean_ctor_get(v_pkg_1162_, 6);
v_toLeanConfig_1164_ = lean_ctor_get(v_config_1163_, 1);
v_allowNonModules_1165_ = lean_ctor_get_uint8(v_toLeanConfig_1164_, sizeof(void*)*13 + 4);
return v_allowNonModules_1165_;
}
else
{
return v_allowNonModules_1161_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_allowNonModules___boxed(lean_object* v_self_1166_){
_start:
{
uint8_t v_res_1167_; lean_object* v_r_1168_; 
v_res_1167_ = l_Lake_Module_allowNonModules(v_self_1166_);
lean_dec_ref(v_self_1166_);
v_r_1168_ = lean_box(v_res_1167_);
return v_r_1168_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibs(lean_object* v_self_1169_){
_start:
{
lean_object* v_lib_1170_; lean_object* v_pkg_1171_; lean_object* v_config_1172_; lean_object* v_toLeanConfig_1173_; lean_object* v_config_1174_; lean_object* v_toLeanConfig_1175_; lean_object* v_dynlibs_1176_; lean_object* v_dynlibs_1177_; lean_object* v___x_1178_; 
v_lib_1170_ = lean_ctor_get(v_self_1169_, 0);
lean_inc_ref(v_lib_1170_);
lean_dec_ref(v_self_1169_);
v_pkg_1171_ = lean_ctor_get(v_lib_1170_, 0);
v_config_1172_ = lean_ctor_get(v_pkg_1171_, 6);
v_toLeanConfig_1173_ = lean_ctor_get(v_config_1172_, 1);
lean_inc_ref(v_toLeanConfig_1173_);
v_config_1174_ = lean_ctor_get(v_lib_1170_, 2);
lean_inc(v_config_1174_);
lean_dec_ref(v_lib_1170_);
v_toLeanConfig_1175_ = lean_ctor_get(v_config_1174_, 0);
lean_inc_ref(v_toLeanConfig_1175_);
lean_dec(v_config_1174_);
v_dynlibs_1176_ = lean_ctor_get(v_toLeanConfig_1173_, 11);
lean_inc_ref(v_dynlibs_1176_);
lean_dec_ref(v_toLeanConfig_1173_);
v_dynlibs_1177_ = lean_ctor_get(v_toLeanConfig_1175_, 11);
lean_inc_ref(v_dynlibs_1177_);
lean_dec_ref(v_toLeanConfig_1175_);
v___x_1178_ = l_Array_append___redArg(v_dynlibs_1176_, v_dynlibs_1177_);
lean_dec_ref(v_dynlibs_1177_);
return v___x_1178_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_plugins(lean_object* v_self_1179_){
_start:
{
lean_object* v_lib_1180_; lean_object* v_pkg_1181_; lean_object* v_config_1182_; lean_object* v_toLeanConfig_1183_; lean_object* v_config_1184_; lean_object* v_toLeanConfig_1185_; lean_object* v_plugins_1186_; lean_object* v_plugins_1187_; lean_object* v___x_1188_; 
v_lib_1180_ = lean_ctor_get(v_self_1179_, 0);
lean_inc_ref(v_lib_1180_);
lean_dec_ref(v_self_1179_);
v_pkg_1181_ = lean_ctor_get(v_lib_1180_, 0);
v_config_1182_ = lean_ctor_get(v_pkg_1181_, 6);
v_toLeanConfig_1183_ = lean_ctor_get(v_config_1182_, 1);
lean_inc_ref(v_toLeanConfig_1183_);
v_config_1184_ = lean_ctor_get(v_lib_1180_, 2);
lean_inc(v_config_1184_);
lean_dec_ref(v_lib_1180_);
v_toLeanConfig_1185_ = lean_ctor_get(v_config_1184_, 0);
lean_inc_ref(v_toLeanConfig_1185_);
lean_dec(v_config_1184_);
v_plugins_1186_ = lean_ctor_get(v_toLeanConfig_1183_, 12);
lean_inc_ref(v_plugins_1186_);
lean_dec_ref(v_toLeanConfig_1183_);
v_plugins_1187_ = lean_ctor_get(v_toLeanConfig_1185_, 12);
lean_inc_ref(v_plugins_1187_);
lean_dec_ref(v_toLeanConfig_1185_);
v___x_1188_ = l_Array_append___redArg(v_plugins_1186_, v_plugins_1187_);
lean_dec_ref(v_plugins_1187_);
return v___x_1188_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions(lean_object* v_self_1189_){
_start:
{
lean_object* v_lib_1190_; lean_object* v_pkg_1191_; lean_object* v_config_1192_; lean_object* v_toLeanConfig_1193_; lean_object* v_config_1194_; lean_object* v_toLeanConfig_1195_; uint8_t v_buildType_1196_; lean_object* v_leanOptions_1197_; uint8_t v_buildType_1198_; lean_object* v_leanOptions_1199_; uint8_t v___y_1201_; uint8_t v___x_1206_; 
v_lib_1190_ = lean_ctor_get(v_self_1189_, 0);
v_pkg_1191_ = lean_ctor_get(v_lib_1190_, 0);
v_config_1192_ = lean_ctor_get(v_pkg_1191_, 6);
v_toLeanConfig_1193_ = lean_ctor_get(v_config_1192_, 1);
v_config_1194_ = lean_ctor_get(v_lib_1190_, 2);
v_toLeanConfig_1195_ = lean_ctor_get(v_config_1194_, 0);
v_buildType_1196_ = lean_ctor_get_uint8(v_toLeanConfig_1193_, sizeof(void*)*13);
v_leanOptions_1197_ = lean_ctor_get(v_toLeanConfig_1193_, 0);
v_buildType_1198_ = lean_ctor_get_uint8(v_toLeanConfig_1195_, sizeof(void*)*13);
v_leanOptions_1199_ = lean_ctor_get(v_toLeanConfig_1195_, 0);
v___x_1206_ = l_Lake_instOrdBuildType_ord(v_buildType_1196_, v_buildType_1198_);
if (v___x_1206_ == 2)
{
v___y_1201_ = v_buildType_1198_;
goto v___jp_1200_;
}
else
{
v___y_1201_ = v_buildType_1196_;
goto v___jp_1200_;
}
v___jp_1200_:
{
lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; 
v___x_1202_ = l_Lake_BuildType_leanOptions(v___y_1201_);
v___x_1203_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1197_);
v___x_1204_ = l_Lean_LeanOptions_append(v___x_1202_, v___x_1203_);
v___x_1205_ = l_Lean_LeanOptions_appendArray(v___x_1204_, v_leanOptions_1199_);
return v___x_1205_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions___boxed(lean_object* v_self_1207_){
_start:
{
lean_object* v_res_1208_; 
v_res_1208_ = l_Lake_Module_leanOptions(v_self_1207_);
lean_dec_ref(v_self_1207_);
return v_res_1208_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_postponeCompile(lean_object* v_self_1209_){
_start:
{
lean_object* v___x_1210_; lean_object* v_lib_1211_; lean_object* v_pkg_1212_; lean_object* v_config_1213_; lean_object* v_toLeanConfig_1214_; lean_object* v_config_1215_; lean_object* v_toLeanConfig_1216_; uint8_t v_buildType_1217_; lean_object* v_leanOptions_1218_; uint8_t v_buildType_1219_; lean_object* v_leanOptions_1220_; uint8_t v___y_1222_; uint8_t v___x_1231_; 
v___x_1210_ = l_Lean_KVMap_instValueBool;
v_lib_1211_ = lean_ctor_get(v_self_1209_, 0);
v_pkg_1212_ = lean_ctor_get(v_lib_1211_, 0);
v_config_1213_ = lean_ctor_get(v_pkg_1212_, 6);
v_toLeanConfig_1214_ = lean_ctor_get(v_config_1213_, 1);
v_config_1215_ = lean_ctor_get(v_lib_1211_, 2);
v_toLeanConfig_1216_ = lean_ctor_get(v_config_1215_, 0);
v_buildType_1217_ = lean_ctor_get_uint8(v_toLeanConfig_1214_, sizeof(void*)*13);
v_leanOptions_1218_ = lean_ctor_get(v_toLeanConfig_1214_, 0);
v_buildType_1219_ = lean_ctor_get_uint8(v_toLeanConfig_1216_, sizeof(void*)*13);
v_leanOptions_1220_ = lean_ctor_get(v_toLeanConfig_1216_, 0);
v___x_1231_ = l_Lake_instOrdBuildType_ord(v_buildType_1217_, v_buildType_1219_);
if (v___x_1231_ == 2)
{
v___y_1222_ = v_buildType_1219_;
goto v___jp_1221_;
}
else
{
v___y_1222_ = v_buildType_1217_;
goto v___jp_1221_;
}
v___jp_1221_:
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___x_1229_; uint8_t v___x_1230_; 
v___x_1223_ = l_Lake_BuildType_leanOptions(v___y_1222_);
v___x_1224_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1218_);
v___x_1225_ = l_Lean_LeanOptions_append(v___x_1223_, v___x_1224_);
v___x_1226_ = l_Lean_LeanOptions_appendArray(v___x_1225_, v_leanOptions_1220_);
v___x_1227_ = l_Lean_LeanOptions_toOptions(v___x_1226_);
v___x_1228_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_1229_ = l_Lean_Option_get___redArg(v___x_1210_, v___x_1227_, v___x_1228_);
lean_dec_ref(v___x_1227_);
v___x_1230_ = lean_unbox(v___x_1229_);
lean_dec(v___x_1229_);
return v___x_1230_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_postponeCompile___boxed(lean_object* v_self_1232_){
_start:
{
uint8_t v_res_1233_; lean_object* v_r_1234_; 
v_res_1233_ = l_Lake_Module_postponeCompile(v_self_1232_);
lean_dec_ref(v_self_1232_);
v_r_1234_ = lean_box(v_res_1233_);
return v_r_1234_;
}
}
static lean_object* _init_l_Lake_Module_leanArgs___closed__0(void){
_start:
{
lean_object* v___x_1235_; 
v___x_1235_ = l_Lake_BuildType_leanArgs___redArg();
return v___x_1235_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs(lean_object* v_self_1236_){
_start:
{
lean_object* v_lib_1237_; lean_object* v_pkg_1238_; lean_object* v_config_1239_; lean_object* v_toLeanConfig_1240_; lean_object* v_config_1241_; lean_object* v_toLeanConfig_1242_; lean_object* v_moreLeanArgs_1243_; lean_object* v_moreLeanArgs_1244_; lean_object* v___x_1245_; lean_object* v___x_1246_; lean_object* v___x_1247_; 
v_lib_1237_ = lean_ctor_get(v_self_1236_, 0);
v_pkg_1238_ = lean_ctor_get(v_lib_1237_, 0);
v_config_1239_ = lean_ctor_get(v_pkg_1238_, 6);
v_toLeanConfig_1240_ = lean_ctor_get(v_config_1239_, 1);
v_config_1241_ = lean_ctor_get(v_lib_1237_, 2);
v_toLeanConfig_1242_ = lean_ctor_get(v_config_1241_, 0);
v_moreLeanArgs_1243_ = lean_ctor_get(v_toLeanConfig_1240_, 1);
v_moreLeanArgs_1244_ = lean_ctor_get(v_toLeanConfig_1242_, 1);
v___x_1245_ = lean_obj_once(&l_Lake_Module_leanArgs___closed__0, &l_Lake_Module_leanArgs___closed__0_once, _init_l_Lake_Module_leanArgs___closed__0);
v___x_1246_ = l_Array_append___redArg(v___x_1245_, v_moreLeanArgs_1243_);
v___x_1247_ = l_Array_append___redArg(v___x_1246_, v_moreLeanArgs_1244_);
return v___x_1247_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs___boxed(lean_object* v_self_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lake_Module_leanArgs(v_self_1248_);
lean_dec_ref(v_self_1248_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLeanArgs(lean_object* v_self_1250_){
_start:
{
lean_object* v_lib_1251_; lean_object* v_pkg_1252_; lean_object* v_config_1253_; lean_object* v_toLeanConfig_1254_; lean_object* v_config_1255_; lean_object* v_toLeanConfig_1256_; lean_object* v_weakLeanArgs_1257_; lean_object* v_weakLeanArgs_1258_; lean_object* v___x_1259_; 
v_lib_1251_ = lean_ctor_get(v_self_1250_, 0);
lean_inc_ref(v_lib_1251_);
lean_dec_ref(v_self_1250_);
v_pkg_1252_ = lean_ctor_get(v_lib_1251_, 0);
v_config_1253_ = lean_ctor_get(v_pkg_1252_, 6);
v_toLeanConfig_1254_ = lean_ctor_get(v_config_1253_, 1);
lean_inc_ref(v_toLeanConfig_1254_);
v_config_1255_ = lean_ctor_get(v_lib_1251_, 2);
lean_inc(v_config_1255_);
lean_dec_ref(v_lib_1251_);
v_toLeanConfig_1256_ = lean_ctor_get(v_config_1255_, 0);
lean_inc_ref(v_toLeanConfig_1256_);
lean_dec(v_config_1255_);
v_weakLeanArgs_1257_ = lean_ctor_get(v_toLeanConfig_1254_, 2);
lean_inc_ref(v_weakLeanArgs_1257_);
lean_dec_ref(v_toLeanConfig_1254_);
v_weakLeanArgs_1258_ = lean_ctor_get(v_toLeanConfig_1256_, 2);
lean_inc_ref(v_weakLeanArgs_1258_);
lean_dec_ref(v_toLeanConfig_1256_);
v___x_1259_ = l_Array_append___redArg(v_weakLeanArgs_1257_, v_weakLeanArgs_1258_);
lean_dec_ref(v_weakLeanArgs_1258_);
return v___x_1259_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs(lean_object* v_self_1260_){
_start:
{
lean_object* v_lib_1261_; lean_object* v_pkg_1262_; lean_object* v_config_1263_; lean_object* v_toLeanConfig_1264_; lean_object* v_config_1265_; lean_object* v_toLeanConfig_1266_; uint8_t v_buildType_1267_; lean_object* v_moreLeancArgs_1268_; uint8_t v_buildType_1269_; lean_object* v_moreLeancArgs_1270_; uint8_t v___y_1272_; uint8_t v___x_1276_; 
v_lib_1261_ = lean_ctor_get(v_self_1260_, 0);
v_pkg_1262_ = lean_ctor_get(v_lib_1261_, 0);
v_config_1263_ = lean_ctor_get(v_pkg_1262_, 6);
v_toLeanConfig_1264_ = lean_ctor_get(v_config_1263_, 1);
v_config_1265_ = lean_ctor_get(v_lib_1261_, 2);
v_toLeanConfig_1266_ = lean_ctor_get(v_config_1265_, 0);
v_buildType_1267_ = lean_ctor_get_uint8(v_toLeanConfig_1264_, sizeof(void*)*13);
v_moreLeancArgs_1268_ = lean_ctor_get(v_toLeanConfig_1264_, 3);
v_buildType_1269_ = lean_ctor_get_uint8(v_toLeanConfig_1266_, sizeof(void*)*13);
v_moreLeancArgs_1270_ = lean_ctor_get(v_toLeanConfig_1266_, 3);
v___x_1276_ = l_Lake_instOrdBuildType_ord(v_buildType_1267_, v_buildType_1269_);
if (v___x_1276_ == 2)
{
v___y_1272_ = v_buildType_1269_;
goto v___jp_1271_;
}
else
{
v___y_1272_ = v_buildType_1267_;
goto v___jp_1271_;
}
v___jp_1271_:
{
lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
v___x_1273_ = l_Lake_BuildType_leancArgs(v___y_1272_);
v___x_1274_ = l_Array_append___redArg(v___x_1273_, v_moreLeancArgs_1268_);
v___x_1275_ = l_Array_append___redArg(v___x_1274_, v_moreLeancArgs_1270_);
return v___x_1275_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs___boxed(lean_object* v_self_1277_){
_start:
{
lean_object* v_res_1278_; 
v_res_1278_ = l_Lake_Module_leancArgs(v_self_1277_);
lean_dec_ref(v_self_1277_);
return v_res_1278_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLeancArgs(lean_object* v_self_1279_){
_start:
{
lean_object* v_lib_1280_; lean_object* v_pkg_1281_; lean_object* v_config_1282_; lean_object* v_toLeanConfig_1283_; lean_object* v_config_1284_; lean_object* v_toLeanConfig_1285_; lean_object* v_weakLeancArgs_1286_; lean_object* v_weakLeancArgs_1287_; lean_object* v___x_1288_; 
v_lib_1280_ = lean_ctor_get(v_self_1279_, 0);
lean_inc_ref(v_lib_1280_);
lean_dec_ref(v_self_1279_);
v_pkg_1281_ = lean_ctor_get(v_lib_1280_, 0);
v_config_1282_ = lean_ctor_get(v_pkg_1281_, 6);
v_toLeanConfig_1283_ = lean_ctor_get(v_config_1282_, 1);
lean_inc_ref(v_toLeanConfig_1283_);
v_config_1284_ = lean_ctor_get(v_lib_1280_, 2);
lean_inc(v_config_1284_);
lean_dec_ref(v_lib_1280_);
v_toLeanConfig_1285_ = lean_ctor_get(v_config_1284_, 0);
lean_inc_ref(v_toLeanConfig_1285_);
lean_dec(v_config_1284_);
v_weakLeancArgs_1286_ = lean_ctor_get(v_toLeanConfig_1283_, 5);
lean_inc_ref(v_weakLeancArgs_1286_);
lean_dec_ref(v_toLeanConfig_1283_);
v_weakLeancArgs_1287_ = lean_ctor_get(v_toLeanConfig_1285_, 5);
lean_inc_ref(v_weakLeancArgs_1287_);
lean_dec_ref(v_toLeanConfig_1285_);
v___x_1288_ = l_Array_append___redArg(v_weakLeancArgs_1286_, v_weakLeancArgs_1287_);
lean_dec_ref(v_weakLeancArgs_1287_);
return v___x_1288_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_linkArgs(lean_object* v_self_1289_){
_start:
{
lean_object* v_lib_1290_; lean_object* v_pkg_1291_; lean_object* v_config_1292_; lean_object* v_toLeanConfig_1293_; lean_object* v_config_1294_; lean_object* v_toLeanConfig_1295_; lean_object* v_moreLinkArgs_1296_; lean_object* v_moreLinkArgs_1297_; lean_object* v___x_1298_; 
v_lib_1290_ = lean_ctor_get(v_self_1289_, 0);
lean_inc_ref(v_lib_1290_);
lean_dec_ref(v_self_1289_);
v_pkg_1291_ = lean_ctor_get(v_lib_1290_, 0);
v_config_1292_ = lean_ctor_get(v_pkg_1291_, 6);
v_toLeanConfig_1293_ = lean_ctor_get(v_config_1292_, 1);
lean_inc_ref(v_toLeanConfig_1293_);
v_config_1294_ = lean_ctor_get(v_lib_1290_, 2);
lean_inc(v_config_1294_);
lean_dec_ref(v_lib_1290_);
v_toLeanConfig_1295_ = lean_ctor_get(v_config_1294_, 0);
lean_inc_ref(v_toLeanConfig_1295_);
lean_dec(v_config_1294_);
v_moreLinkArgs_1296_ = lean_ctor_get(v_toLeanConfig_1293_, 8);
lean_inc_ref(v_moreLinkArgs_1296_);
lean_dec_ref(v_toLeanConfig_1293_);
v_moreLinkArgs_1297_ = lean_ctor_get(v_toLeanConfig_1295_, 8);
lean_inc_ref(v_moreLinkArgs_1297_);
lean_dec_ref(v_toLeanConfig_1295_);
v___x_1298_ = l_Array_append___redArg(v_moreLinkArgs_1296_, v_moreLinkArgs_1297_);
lean_dec_ref(v_moreLinkArgs_1297_);
return v___x_1298_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLinkArgs(lean_object* v_self_1299_){
_start:
{
lean_object* v_lib_1300_; lean_object* v_pkg_1301_; lean_object* v_config_1302_; lean_object* v_toLeanConfig_1303_; lean_object* v_config_1304_; lean_object* v_toLeanConfig_1305_; lean_object* v_weakLinkArgs_1306_; lean_object* v_weakLinkArgs_1307_; lean_object* v___x_1308_; 
v_lib_1300_ = lean_ctor_get(v_self_1299_, 0);
lean_inc_ref(v_lib_1300_);
lean_dec_ref(v_self_1299_);
v_pkg_1301_ = lean_ctor_get(v_lib_1300_, 0);
v_config_1302_ = lean_ctor_get(v_pkg_1301_, 6);
v_toLeanConfig_1303_ = lean_ctor_get(v_config_1302_, 1);
lean_inc_ref(v_toLeanConfig_1303_);
v_config_1304_ = lean_ctor_get(v_lib_1300_, 2);
lean_inc(v_config_1304_);
lean_dec_ref(v_lib_1300_);
v_toLeanConfig_1305_ = lean_ctor_get(v_config_1304_, 0);
lean_inc_ref(v_toLeanConfig_1305_);
lean_dec(v_config_1304_);
v_weakLinkArgs_1306_ = lean_ctor_get(v_toLeanConfig_1303_, 9);
lean_inc_ref(v_weakLinkArgs_1306_);
lean_dec_ref(v_toLeanConfig_1303_);
v_weakLinkArgs_1307_ = lean_ctor_get(v_toLeanConfig_1305_, 9);
lean_inc_ref(v_weakLinkArgs_1307_);
lean_dec_ref(v_toLeanConfig_1305_);
v___x_1308_ = l_Array_append___redArg(v_weakLinkArgs_1306_, v_weakLinkArgs_1307_);
lean_dec_ref(v_weakLinkArgs_1307_);
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanIncludeDir_x3f(lean_object* v_self_1310_){
_start:
{
lean_object* v_lib_1311_; lean_object* v_pkg_1312_; lean_object* v_config_1313_; uint8_t v_bootstrap_1314_; 
v_lib_1311_ = lean_ctor_get(v_self_1310_, 0);
lean_inc_ref(v_lib_1311_);
lean_dec_ref(v_self_1310_);
v_pkg_1312_ = lean_ctor_get(v_lib_1311_, 0);
lean_inc_ref(v_pkg_1312_);
lean_dec_ref(v_lib_1311_);
v_config_1313_ = lean_ctor_get(v_pkg_1312_, 6);
lean_inc_ref(v_config_1313_);
v_bootstrap_1314_ = lean_ctor_get_uint8(v_config_1313_, sizeof(void*)*29);
if (v_bootstrap_1314_ == 0)
{
lean_object* v___x_1315_; 
lean_dec_ref(v_config_1313_);
lean_dec_ref(v_pkg_1312_);
v___x_1315_ = lean_box(0);
return v___x_1315_;
}
else
{
lean_object* v_dir_1316_; lean_object* v_buildDir_1317_; lean_object* v___x_1318_; lean_object* v___x_1319_; lean_object* v___x_1320_; lean_object* v___x_1321_; lean_object* v___x_1322_; 
v_dir_1316_ = lean_ctor_get(v_pkg_1312_, 4);
lean_inc_ref(v_dir_1316_);
lean_dec_ref(v_pkg_1312_);
v_buildDir_1317_ = lean_ctor_get(v_config_1313_, 5);
lean_inc_ref(v_buildDir_1317_);
lean_dec_ref(v_config_1313_);
v___x_1318_ = l_System_FilePath_normalize(v_buildDir_1317_);
v___x_1319_ = l_Lake_joinRelative(v_dir_1316_, v___x_1318_);
v___x_1320_ = ((lean_object*)(l_Lake_Module_leanIncludeDir_x3f___closed__0));
v___x_1321_ = l_Lake_joinRelative(v___x_1319_, v___x_1320_);
v___x_1322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1322_, 0, v___x_1321_);
return v___x_1322_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent(lean_object* v_self_1323_){
_start:
{
lean_object* v_lib_1324_; lean_object* v_config_1325_; lean_object* v_toLeanConfig_1326_; lean_object* v_platformIndependent_1327_; 
v_lib_1324_ = lean_ctor_get(v_self_1323_, 0);
v_config_1325_ = lean_ctor_get(v_lib_1324_, 2);
v_toLeanConfig_1326_ = lean_ctor_get(v_config_1325_, 0);
v_platformIndependent_1327_ = lean_ctor_get(v_toLeanConfig_1326_, 10);
if (!lean_is_scalar(v_platformIndependent_1327_))
{
lean_inc_ref(v_platformIndependent_1327_);
return v_platformIndependent_1327_;
}
else
{
lean_object* v_pkg_1328_; lean_object* v_config_1329_; lean_object* v_toLeanConfig_1330_; lean_object* v_platformIndependent_1331_; 
v_pkg_1328_ = lean_ctor_get(v_lib_1324_, 0);
v_config_1329_ = lean_ctor_get(v_pkg_1328_, 6);
v_toLeanConfig_1330_ = lean_ctor_get(v_config_1329_, 1);
v_platformIndependent_1331_ = lean_ctor_get(v_toLeanConfig_1330_, 10);
lean_inc(v_platformIndependent_1331_);
return v_platformIndependent_1331_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent___boxed(lean_object* v_self_1332_){
_start:
{
lean_object* v_res_1333_; 
v_res_1333_ = l_Lake_Module_platformIndependent(v_self_1332_);
lean_dec_ref(v_self_1332_);
return v_res_1333_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompileImports(lean_object* v_self_1334_){
_start:
{
lean_object* v_lib_1335_; lean_object* v_pkg_1336_; lean_object* v_config_1337_; uint8_t v_precompileModules_1338_; 
v_lib_1335_ = lean_ctor_get(v_self_1334_, 0);
v_pkg_1336_ = lean_ctor_get(v_lib_1335_, 0);
v_config_1337_ = lean_ctor_get(v_pkg_1336_, 6);
v_precompileModules_1338_ = lean_ctor_get_uint8(v_config_1337_, sizeof(void*)*29 + 1);
if (v_precompileModules_1338_ == 0)
{
lean_object* v_config_1339_; uint8_t v_precompileModules_1340_; 
v_config_1339_ = lean_ctor_get(v_lib_1335_, 2);
v_precompileModules_1340_ = lean_ctor_get_uint8(v_config_1339_, sizeof(void*)*9 + 2);
if (v_precompileModules_1340_ == 0)
{
lean_object* v_toLeanConfig_1341_; uint8_t v_precompileImports_1342_; 
v_toLeanConfig_1341_ = lean_ctor_get(v_config_1337_, 1);
v_precompileImports_1342_ = lean_ctor_get_uint8(v_toLeanConfig_1341_, sizeof(void*)*13 + 2);
if (v_precompileImports_1342_ == 0)
{
lean_object* v_toLeanConfig_1343_; uint8_t v_precompileImports_1344_; 
v_toLeanConfig_1343_ = lean_ctor_get(v_config_1339_, 0);
v_precompileImports_1344_ = lean_ctor_get_uint8(v_toLeanConfig_1343_, sizeof(void*)*13 + 2);
return v_precompileImports_1344_;
}
else
{
return v_precompileImports_1342_;
}
}
else
{
return v_precompileModules_1340_;
}
}
else
{
return v_precompileModules_1338_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompileImports___boxed(lean_object* v_self_1345_){
_start:
{
uint8_t v_res_1346_; lean_object* v_r_1347_; 
v_res_1346_ = l_Lake_Module_shouldPrecompileImports(v_self_1345_);
lean_dec_ref(v_self_1345_);
v_r_1347_ = lean_box(v_res_1346_);
return v_r_1347_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompile(lean_object* v_self_1348_){
_start:
{
lean_object* v_lib_1349_; lean_object* v_pkg_1350_; lean_object* v_config_1351_; uint8_t v_precompileModules_1352_; 
v_lib_1349_ = lean_ctor_get(v_self_1348_, 0);
v_pkg_1350_ = lean_ctor_get(v_lib_1349_, 0);
v_config_1351_ = lean_ctor_get(v_pkg_1350_, 6);
v_precompileModules_1352_ = lean_ctor_get_uint8(v_config_1351_, sizeof(void*)*29 + 1);
if (v_precompileModules_1352_ == 0)
{
lean_object* v_config_1353_; uint8_t v_precompileModules_1354_; 
v_config_1353_ = lean_ctor_get(v_lib_1349_, 2);
v_precompileModules_1354_ = lean_ctor_get_uint8(v_config_1353_, sizeof(void*)*9 + 2);
return v_precompileModules_1354_;
}
else
{
return v_precompileModules_1352_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompile___boxed(lean_object* v_self_1355_){
_start:
{
uint8_t v_res_1356_; lean_object* v_r_1357_; 
v_res_1356_ = l_Lake_Module_shouldPrecompile(v_self_1355_);
lean_dec_ref(v_self_1355_);
v_r_1357_ = lean_box(v_res_1356_);
return v_r_1357_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets(lean_object* v_self_1358_, uint8_t v_shouldExport_1359_){
_start:
{
lean_object* v_lib_1360_; lean_object* v_config_1361_; lean_object* v_nativeFacets_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; 
v_lib_1360_ = lean_ctor_get(v_self_1358_, 0);
lean_inc_ref(v_lib_1360_);
lean_dec_ref(v_self_1358_);
v_config_1361_ = lean_ctor_get(v_lib_1360_, 2);
lean_inc(v_config_1361_);
lean_dec_ref(v_lib_1360_);
v_nativeFacets_1362_ = lean_ctor_get(v_config_1361_, 8);
lean_inc_ref(v_nativeFacets_1362_);
lean_dec(v_config_1361_);
v___x_1363_ = lean_box(v_shouldExport_1359_);
v___x_1364_ = lean_apply_1(v_nativeFacets_1362_, v___x_1363_);
return v___x_1364_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets___boxed(lean_object* v_self_1365_, lean_object* v_shouldExport_1366_){
_start:
{
uint8_t v_shouldExport_boxed_1367_; lean_object* v_res_1368_; 
v_shouldExport_boxed_1367_ = lean_unbox(v_shouldExport_1366_);
v_res_1368_ = l_Lake_Module_nativeFacets(v_self_1365_, v_shouldExport_boxed_1367_);
return v_res_1368_;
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
