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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fswap(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
uint8_t l_Lean_Name_lt(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
extern uint32_t l_System_FilePath_pathSeparator;
lean_object* lean_string_push(lean_object*, uint32_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
lean_object* lean_io_read_dir(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_IO_FS_DirEntry_path(lean_object*);
uint8_t l_System_FilePath_isDir(lean_object*);
lean_object* l_System_FilePath_extension(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_System_FilePath_withExtension(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_LeanLib_getModuleArray___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_LeanLib_getModuleArray___closed__0 = (const lean_object*)&l_Lake_LeanLib_getModuleArray___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray(lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_132_) == 0)
{
return v_x_131_;
}
else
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
if (lean_obj_tag(v___x_156_) == 0)
{
lean_object* v___x_157_; 
lean_dec_ref(v_self_138_);
v___x_157_ = lean_box(0);
return v___x_157_;
}
else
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
if (lean_obj_tag(v___x_172_) == 0)
{
lean_object* v___x_173_; 
v___x_173_ = l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg(v___x_171_);
if (lean_obj_tag(v___x_173_) == 0)
{
lean_object* v___x_174_; 
lean_dec_ref(v_self_138_);
v___x_174_ = lean_box(0);
return v___x_174_;
}
else
{
lean_object* v_val_175_; 
v_val_175_ = lean_ctor_get(v___x_173_, 0);
lean_inc(v_val_175_);
lean_dec_ref_known(v___x_173_, 1);
v_val_140_ = v_val_175_;
goto v___jp_139_;
}
}
else
{
lean_object* v_val_176_; 
lean_dec_ref(v___x_171_);
v_val_176_ = lean_ctor_get(v___x_172_, 0);
lean_inc(v_val_176_);
lean_dec_ref_known(v___x_172_, 1);
v_val_140_ = v_val_176_;
goto v___jp_139_;
}
}
}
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
if (lean_obj_tag(v___x_221_) == 0)
{
v_i_214_ = v_n_219_;
goto _start;
}
else
{
lean_dec(v_n_219_);
lean_dec(v_mod_212_);
return v___x_221_;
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
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(lean_object* v_x_253_, lean_object* v_x_254_){
_start:
{
if (lean_obj_tag(v_x_253_) == 0)
{
if (lean_obj_tag(v_x_254_) == 0)
{
uint8_t v___x_255_; 
v___x_255_ = 1;
return v___x_255_;
}
else
{
uint8_t v___x_256_; 
v___x_256_ = 0;
return v___x_256_;
}
}
else
{
if (lean_obj_tag(v_x_254_) == 0)
{
uint8_t v___x_257_; 
v___x_257_ = 0;
return v___x_257_;
}
else
{
lean_object* v_val_258_; lean_object* v_val_259_; uint8_t v___x_260_; 
v_val_258_ = lean_ctor_get(v_x_253_, 0);
v_val_259_ = lean_ctor_get(v_x_254_, 0);
v___x_260_ = lean_string_dec_eq(v_val_258_, v_val_259_);
return v___x_260_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0___boxed(lean_object* v_x_261_, lean_object* v_x_262_){
_start:
{
uint8_t v_res_263_; lean_object* v_r_264_; 
v_res_263_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(v_x_261_, v_x_262_);
lean_dec(v_x_262_);
lean_dec(v_x_261_);
v_r_264_ = lean_box(v_res_263_);
return v_r_264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(lean_object* v___x_265_, lean_object* v_f_266_, lean_object* v_x_267_, lean_object* v___y_268_){
_start:
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = l_Lean_Name_append(v___x_265_, v_x_267_);
v___x_271_ = lean_apply_3(v_f_266_, v___x_270_, v___y_268_, lean_box(0));
return v___x_271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed(lean_object* v___x_272_, lean_object* v_f_273_, lean_object* v_x_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0(v___x_272_, v_f_273_, v_x_274_, v___y_275_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(lean_object* v_f_281_, lean_object* v_as_282_, size_t v_sz_283_, size_t v_i_284_, lean_object* v_b_285_, lean_object* v___y_286_){
_start:
{
lean_object* v_a_289_; lean_object* v_snd_290_; uint8_t v___x_294_; 
v___x_294_ = lean_usize_dec_lt(v_i_284_, v_sz_283_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; 
lean_dec_ref(v_f_281_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v_b_285_);
lean_ctor_set(v___x_295_, 1, v___y_286_);
v___x_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_296_, 0, v___x_295_);
return v___x_296_;
}
else
{
lean_object* v___x_297_; lean_object* v_a_298_; lean_object* v___x_299_; uint8_t v___x_300_; 
v___x_297_ = lean_box(0);
v_a_298_ = lean_array_uget_borrowed(v_as_282_, v_i_284_);
lean_inc(v_a_298_);
v___x_299_ = l_IO_FS_DirEntry_path(v_a_298_);
v___x_300_ = l_System_FilePath_isDir(v___x_299_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; lean_object* v___x_302_; uint8_t v___x_303_; 
v___x_301_ = l_System_FilePath_extension(v___x_299_);
v___x_302_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__1));
v___x_303_ = l_instBEqOption_beq___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__0(v___x_301_, v___x_302_);
lean_dec(v___x_301_);
if (v___x_303_ == 0)
{
v_a_289_ = v___x_297_;
v_snd_290_ = v___y_286_;
goto v___jp_288_;
}
else
{
lean_object* v_fileName_304_; lean_object* v___x_305_; lean_object* v___x_306_; lean_object* v___x_307_; lean_object* v___x_308_; lean_object* v___x_309_; 
v_fileName_304_ = lean_ctor_get(v_a_298_, 1);
v___x_305_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
lean_inc_ref(v_fileName_304_);
v___x_306_ = l_System_FilePath_withExtension(v_fileName_304_, v___x_305_);
v___x_307_ = lean_box(0);
v___x_308_ = l_Lean_Name_str___override(v___x_307_, v___x_306_);
lean_inc_ref(v_f_281_);
v___x_309_ = lean_apply_3(v_f_281_, v___x_308_, v___y_286_, lean_box(0));
if (lean_obj_tag(v___x_309_) == 0)
{
lean_object* v_a_310_; lean_object* v_snd_311_; 
v_a_310_ = lean_ctor_get(v___x_309_, 0);
lean_inc(v_a_310_);
lean_dec_ref_known(v___x_309_, 1);
v_snd_311_ = lean_ctor_get(v_a_310_, 1);
lean_inc(v_snd_311_);
lean_dec(v_a_310_);
v_a_289_ = v___x_297_;
v_snd_290_ = v_snd_311_;
goto v___jp_288_;
}
else
{
lean_dec_ref(v_f_281_);
return v___x_309_;
}
}
}
else
{
lean_object* v_fileName_312_; lean_object* v___x_313_; lean_object* v___x_314_; lean_object* v___f_315_; lean_object* v___x_316_; 
v_fileName_312_ = lean_ctor_get(v_a_298_, 1);
v___x_313_ = lean_box(0);
lean_inc_ref(v_fileName_312_);
v___x_314_ = l_Lean_Name_str___override(v___x_313_, v_fileName_312_);
lean_inc_ref(v_f_281_);
v___f_315_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___lam__0___boxed), 5, 2);
lean_closure_set(v___f_315_, 0, v___x_314_);
lean_closure_set(v___f_315_, 1, v_f_281_);
v___x_316_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_299_, v___f_315_, v___y_286_);
lean_dec_ref(v___x_299_);
if (lean_obj_tag(v___x_316_) == 0)
{
lean_object* v_a_317_; lean_object* v_snd_318_; 
v_a_317_ = lean_ctor_get(v___x_316_, 0);
lean_inc(v_a_317_);
lean_dec_ref_known(v___x_316_, 1);
v_snd_318_ = lean_ctor_get(v_a_317_, 1);
lean_inc(v_snd_318_);
lean_dec(v_a_317_);
v_a_289_ = v___x_297_;
v_snd_290_ = v_snd_318_;
goto v___jp_288_;
}
else
{
lean_dec_ref(v_f_281_);
return v___x_316_;
}
}
}
v___jp_288_:
{
size_t v___x_291_; size_t v___x_292_; 
v___x_291_ = ((size_t)1ULL);
v___x_292_ = lean_usize_add(v_i_284_, v___x_291_);
v_i_284_ = v___x_292_;
v_b_285_ = v_a_289_;
v___y_286_ = v_snd_290_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(lean_object* v_dir_319_, lean_object* v_f_320_, lean_object* v___y_321_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = lean_io_read_dir(v_dir_319_);
if (lean_obj_tag(v___x_323_) == 0)
{
lean_object* v_a_324_; lean_object* v___x_325_; size_t v_sz_326_; size_t v___x_327_; lean_object* v___x_328_; 
v_a_324_ = lean_ctor_get(v___x_323_, 0);
lean_inc(v_a_324_);
lean_dec_ref_known(v___x_323_, 1);
v___x_325_ = lean_box(0);
v_sz_326_ = lean_array_size(v_a_324_);
v___x_327_ = ((size_t)0ULL);
v___x_328_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(v_f_320_, v_a_324_, v_sz_326_, v___x_327_, v___x_325_, v___y_321_);
lean_dec(v_a_324_);
if (lean_obj_tag(v___x_328_) == 0)
{
lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_345_; 
v_a_329_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_345_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_345_ == 0)
{
v___x_331_ = v___x_328_;
v_isShared_332_ = v_isSharedCheck_345_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_dec(v___x_328_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_345_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v_snd_333_; lean_object* v___x_335_; uint8_t v_isShared_336_; uint8_t v_isSharedCheck_343_; 
v_snd_333_ = lean_ctor_get(v_a_329_, 1);
v_isSharedCheck_343_ = !lean_is_exclusive(v_a_329_);
if (v_isSharedCheck_343_ == 0)
{
lean_object* v_unused_344_; 
v_unused_344_ = lean_ctor_get(v_a_329_, 0);
lean_dec(v_unused_344_);
v___x_335_ = v_a_329_;
v_isShared_336_ = v_isSharedCheck_343_;
goto v_resetjp_334_;
}
else
{
lean_inc(v_snd_333_);
lean_dec(v_a_329_);
v___x_335_ = lean_box(0);
v_isShared_336_ = v_isSharedCheck_343_;
goto v_resetjp_334_;
}
v_resetjp_334_:
{
lean_object* v___x_338_; 
if (v_isShared_336_ == 0)
{
lean_ctor_set(v___x_335_, 0, v___x_325_);
v___x_338_ = v___x_335_;
goto v_reusejp_337_;
}
else
{
lean_object* v_reuseFailAlloc_342_; 
v_reuseFailAlloc_342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_342_, 0, v___x_325_);
lean_ctor_set(v_reuseFailAlloc_342_, 1, v_snd_333_);
v___x_338_ = v_reuseFailAlloc_342_;
goto v_reusejp_337_;
}
v_reusejp_337_:
{
lean_object* v___x_340_; 
if (v_isShared_332_ == 0)
{
lean_ctor_set(v___x_331_, 0, v___x_338_);
v___x_340_ = v___x_331_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v___x_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
}
}
}
else
{
return v___x_328_;
}
}
else
{
lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
lean_dec_ref(v___y_321_);
lean_dec_ref(v_f_320_);
v_a_346_ = lean_ctor_get(v___x_323_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_323_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_323_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_dec(v___x_323_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0___boxed(lean_object* v_dir_354_, lean_object* v_f_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v_dir_354_, v_f_355_, v___y_356_);
lean_dec_ref(v_dir_354_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___boxed(lean_object* v_f_359_, lean_object* v_as_360_, lean_object* v_sz_361_, lean_object* v_i_362_, lean_object* v_b_363_, lean_object* v___y_364_, lean_object* v___y_365_){
_start:
{
size_t v_sz_boxed_366_; size_t v_i_boxed_367_; lean_object* v_res_368_; 
v_sz_boxed_366_ = lean_unbox_usize(v_sz_361_);
lean_dec(v_sz_361_);
v_i_boxed_367_ = lean_unbox_usize(v_i_362_);
lean_dec(v_i_362_);
v_res_368_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1(v_f_359_, v_as_360_, v_sz_boxed_366_, v_i_boxed_367_, v_b_363_, v___y_364_);
lean_dec_ref(v_as_360_);
return v_res_368_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(lean_object* v_a_369_, lean_object* v___f_370_, lean_object* v_x_371_, lean_object* v___y_372_){
_start:
{
lean_object* v___x_374_; lean_object* v___x_375_; 
v___x_374_ = l_Lean_Name_append(v_a_369_, v_x_371_);
v___x_375_ = lean_apply_3(v___f_370_, v___x_374_, v___y_372_, lean_box(0));
return v___x_375_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed(lean_object* v_a_376_, lean_object* v___f_377_, lean_object* v_x_378_, lean_object* v___y_379_, lean_object* v___y_380_){
_start:
{
lean_object* v_res_381_; 
v_res_381_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1(v_a_376_, v___f_377_, v_x_378_, v___y_379_);
return v_res_381_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(lean_object* v_self_382_, lean_object* v_mod_383_, lean_object* v___y_384_){
_start:
{
lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; 
v___x_386_ = lean_box(0);
v___x_387_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_387_, 0, v_self_382_);
lean_ctor_set(v___x_387_, 1, v_mod_383_);
v___x_388_ = lean_array_push(v___y_384_, v___x_387_);
v___x_389_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_389_, 0, v___x_386_);
lean_ctor_set(v___x_389_, 1, v___x_388_);
v___x_390_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_390_, 0, v___x_389_);
return v___x_390_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed(lean_object* v_self_391_, lean_object* v_mod_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
lean_object* v_res_395_; 
v_res_395_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_391_, v_mod_392_, v___y_393_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(lean_object* v_self_396_, lean_object* v_as_397_, size_t v_i_398_, size_t v_stop_399_, lean_object* v_b_400_, lean_object* v___y_401_){
_start:
{
lean_object* v___y_404_; uint8_t v___x_411_; 
v___x_411_ = lean_usize_dec_eq(v_i_398_, v_stop_399_);
if (v___x_411_ == 0)
{
lean_object* v_pkg_412_; lean_object* v_config_413_; lean_object* v_config_414_; lean_object* v_dir_415_; lean_object* v_srcDir_416_; lean_object* v_srcDir_417_; lean_object* v___f_418_; lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; 
v_pkg_412_ = lean_ctor_get(v_self_396_, 0);
v_config_413_ = lean_ctor_get(v_pkg_412_, 6);
v_config_414_ = lean_ctor_get(v_self_396_, 2);
v_dir_415_ = lean_ctor_get(v_pkg_412_, 4);
v_srcDir_416_ = lean_ctor_get(v_config_413_, 4);
v_srcDir_417_ = lean_ctor_get(v_config_414_, 1);
lean_inc_ref(v_self_396_);
v___f_418_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0___boxed), 4, 1);
lean_closure_set(v___f_418_, 0, v_self_396_);
v___x_419_ = lean_array_uget_borrowed(v_as_397_, v_i_398_);
lean_inc_ref(v_srcDir_416_);
v___x_420_ = l_System_FilePath_normalize(v_srcDir_416_);
lean_inc_ref(v_dir_415_);
v___x_421_ = l_Lake_joinRelative(v_dir_415_, v___x_420_);
lean_inc_ref(v_srcDir_417_);
v___x_422_ = l_System_FilePath_normalize(v_srcDir_417_);
v___x_423_ = l_Lake_joinRelative(v___x_421_, v___x_422_);
switch(lean_obj_tag(v___x_419_))
{
case 0:
{
lean_object* v_a_424_; lean_object* v___x_425_; 
lean_dec_ref(v___x_423_);
lean_dec_ref(v___f_418_);
v_a_424_ = lean_ctor_get(v___x_419_, 0);
lean_inc(v_a_424_);
lean_inc_ref(v_self_396_);
v___x_425_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_396_, v_a_424_, v___y_401_);
v___y_404_ = v___x_425_;
goto v___jp_403_;
}
case 1:
{
lean_object* v_a_426_; lean_object* v___f_427_; lean_object* v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; 
v_a_426_ = lean_ctor_get(v___x_419_, 0);
lean_inc_n(v_a_426_, 2);
v___f_427_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed), 5, 2);
lean_closure_set(v___f_427_, 0, v_a_426_);
lean_closure_set(v___f_427_, 1, v___f_418_);
v___x_428_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_429_ = l_Lean_modToFilePath(v___x_423_, v_a_426_, v___x_428_);
lean_dec_ref(v___x_423_);
v___x_430_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_429_, v___f_427_, v___y_401_);
lean_dec_ref(v___x_429_);
v___y_404_ = v___x_430_;
goto v___jp_403_;
}
default: 
{
lean_object* v_a_431_; lean_object* v___f_432_; lean_object* v___x_433_; 
v_a_431_ = lean_ctor_get(v___x_419_, 0);
lean_inc_n(v_a_431_, 2);
v___f_432_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__1___boxed), 5, 2);
lean_closure_set(v___f_432_, 0, v_a_431_);
lean_closure_set(v___f_432_, 1, v___f_418_);
lean_inc_ref(v_self_396_);
v___x_433_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___lam__0(v_self_396_, v_a_431_, v___y_401_);
if (lean_obj_tag(v___x_433_) == 0)
{
lean_object* v_a_434_; lean_object* v_snd_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
v_a_434_ = lean_ctor_get(v___x_433_, 0);
lean_inc(v_a_434_);
lean_dec_ref_known(v___x_433_, 1);
v_snd_435_ = lean_ctor_get(v_a_434_, 1);
lean_inc(v_snd_435_);
lean_dec(v_a_434_);
v___x_436_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
lean_inc(v_a_431_);
v___x_437_ = l_Lean_modToFilePath(v___x_423_, v_a_431_, v___x_436_);
lean_dec_ref(v___x_423_);
v___x_438_ = l_Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0(v___x_437_, v___f_432_, v_snd_435_);
lean_dec_ref(v___x_437_);
v___y_404_ = v___x_438_;
goto v___jp_403_;
}
else
{
lean_dec_ref(v___f_432_);
lean_dec_ref(v___x_423_);
lean_dec_ref(v_self_396_);
return v___x_433_;
}
}
}
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; 
lean_dec_ref(v_self_396_);
v___x_439_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_439_, 0, v_b_400_);
lean_ctor_set(v___x_439_, 1, v___y_401_);
v___x_440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_440_, 0, v___x_439_);
return v___x_440_;
}
v___jp_403_:
{
if (lean_obj_tag(v___y_404_) == 0)
{
lean_object* v_a_405_; lean_object* v_fst_406_; lean_object* v_snd_407_; size_t v___x_408_; size_t v___x_409_; 
v_a_405_ = lean_ctor_get(v___y_404_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v___y_404_, 1);
v_fst_406_ = lean_ctor_get(v_a_405_, 0);
lean_inc(v_fst_406_);
v_snd_407_ = lean_ctor_get(v_a_405_, 1);
lean_inc(v_snd_407_);
lean_dec(v_a_405_);
v___x_408_ = ((size_t)1ULL);
v___x_409_ = lean_usize_add(v_i_398_, v___x_408_);
v_i_398_ = v___x_409_;
v_b_400_ = v_fst_406_;
v___y_401_ = v_snd_407_;
goto _start;
}
else
{
lean_dec_ref(v_self_396_);
return v___y_404_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2___boxed(lean_object* v_self_441_, lean_object* v_as_442_, lean_object* v_i_443_, lean_object* v_stop_444_, lean_object* v_b_445_, lean_object* v___y_446_, lean_object* v___y_447_){
_start:
{
size_t v_i_boxed_448_; size_t v_stop_boxed_449_; lean_object* v_res_450_; 
v_i_boxed_448_ = lean_unbox_usize(v_i_443_);
lean_dec(v_i_443_);
v_stop_boxed_449_ = lean_unbox_usize(v_stop_444_);
lean_dec(v_stop_444_);
v_res_450_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(v_self_441_, v_as_442_, v_i_boxed_448_, v_stop_boxed_449_, v_b_445_, v___y_446_);
lean_dec_ref(v_as_442_);
return v_res_450_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg(lean_object* v_hi_451_, lean_object* v_pivot_452_, lean_object* v_as_453_, lean_object* v_i_454_, lean_object* v_k_455_){
_start:
{
uint8_t v___x_456_; 
v___x_456_ = lean_nat_dec_lt(v_k_455_, v_hi_451_);
if (v___x_456_ == 0)
{
lean_object* v___x_457_; lean_object* v___x_458_; 
lean_dec(v_k_455_);
v___x_457_ = lean_array_fswap(v_as_453_, v_i_454_, v_hi_451_);
v___x_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_458_, 0, v_i_454_);
lean_ctor_set(v___x_458_, 1, v___x_457_);
return v___x_458_;
}
else
{
lean_object* v___x_459_; lean_object* v_name_460_; lean_object* v_name_461_; uint8_t v___x_462_; 
v___x_459_ = lean_array_fget_borrowed(v_as_453_, v_k_455_);
v_name_460_ = lean_ctor_get(v___x_459_, 1);
v_name_461_ = lean_ctor_get(v_pivot_452_, 1);
v___x_462_ = l_Lean_Name_lt(v_name_460_, v_name_461_);
if (v___x_462_ == 0)
{
lean_object* v___x_463_; lean_object* v___x_464_; 
v___x_463_ = lean_unsigned_to_nat(1u);
v___x_464_ = lean_nat_add(v_k_455_, v___x_463_);
lean_dec(v_k_455_);
v_k_455_ = v___x_464_;
goto _start;
}
else
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; 
v___x_466_ = lean_array_fswap(v_as_453_, v_i_454_, v_k_455_);
v___x_467_ = lean_unsigned_to_nat(1u);
v___x_468_ = lean_nat_add(v_i_454_, v___x_467_);
lean_dec(v_i_454_);
v___x_469_ = lean_nat_add(v_k_455_, v___x_467_);
lean_dec(v_k_455_);
v_as_453_ = v___x_466_;
v_i_454_ = v___x_468_;
v_k_455_ = v___x_469_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg___boxed(lean_object* v_hi_471_, lean_object* v_pivot_472_, lean_object* v_as_473_, lean_object* v_i_474_, lean_object* v_k_475_){
_start:
{
lean_object* v_res_476_; 
v_res_476_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg(v_hi_471_, v_pivot_472_, v_as_473_, v_i_474_, v_k_475_);
lean_dec_ref(v_pivot_472_);
lean_dec(v_hi_471_);
return v_res_476_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0(lean_object* v_x1_477_, lean_object* v_x2_478_){
_start:
{
lean_object* v_name_479_; lean_object* v_name_480_; uint8_t v___x_481_; 
v_name_479_ = lean_ctor_get(v_x1_477_, 1);
v_name_480_ = lean_ctor_get(v_x2_478_, 1);
v___x_481_ = l_Lean_Name_lt(v_name_479_, v_name_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0___boxed(lean_object* v_x1_482_, lean_object* v_x2_483_){
_start:
{
uint8_t v_res_484_; lean_object* v_r_485_; 
v_res_484_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0(v_x1_482_, v_x2_483_);
lean_dec_ref(v_x2_483_);
lean_dec_ref(v_x1_482_);
v_r_485_ = lean_box(v_res_484_);
return v_r_485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(lean_object* v_n_486_, lean_object* v_as_487_, lean_object* v_lo_488_, lean_object* v_hi_489_){
_start:
{
lean_object* v___y_491_; uint8_t v___x_501_; 
v___x_501_ = lean_nat_dec_lt(v_lo_488_, v_hi_489_);
if (v___x_501_ == 0)
{
lean_dec(v_lo_488_);
return v_as_487_;
}
else
{
lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v_mid_504_; lean_object* v___y_506_; lean_object* v___y_512_; lean_object* v___x_517_; lean_object* v___x_518_; uint8_t v___x_519_; 
v___x_502_ = lean_nat_add(v_lo_488_, v_hi_489_);
v___x_503_ = lean_unsigned_to_nat(1u);
v_mid_504_ = lean_nat_shiftr(v___x_502_, v___x_503_);
lean_dec(v___x_502_);
v___x_517_ = lean_array_fget_borrowed(v_as_487_, v_mid_504_);
v___x_518_ = lean_array_fget_borrowed(v_as_487_, v_lo_488_);
v___x_519_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0(v___x_517_, v___x_518_);
if (v___x_519_ == 0)
{
v___y_512_ = v_as_487_;
goto v___jp_511_;
}
else
{
lean_object* v___x_520_; 
v___x_520_ = lean_array_fswap(v_as_487_, v_lo_488_, v_mid_504_);
v___y_512_ = v___x_520_;
goto v___jp_511_;
}
v___jp_505_:
{
lean_object* v___x_507_; lean_object* v___x_508_; uint8_t v___x_509_; 
v___x_507_ = lean_array_fget_borrowed(v___y_506_, v_mid_504_);
v___x_508_ = lean_array_fget_borrowed(v___y_506_, v_hi_489_);
v___x_509_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0(v___x_507_, v___x_508_);
if (v___x_509_ == 0)
{
lean_dec(v_mid_504_);
v___y_491_ = v___y_506_;
goto v___jp_490_;
}
else
{
lean_object* v___x_510_; 
v___x_510_ = lean_array_fswap(v___y_506_, v_mid_504_, v_hi_489_);
lean_dec(v_mid_504_);
v___y_491_ = v___x_510_;
goto v___jp_490_;
}
}
v___jp_511_:
{
lean_object* v___x_513_; lean_object* v___x_514_; uint8_t v___x_515_; 
v___x_513_ = lean_array_fget_borrowed(v___y_512_, v_hi_489_);
v___x_514_ = lean_array_fget_borrowed(v___y_512_, v_lo_488_);
v___x_515_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___lam__0(v___x_513_, v___x_514_);
if (v___x_515_ == 0)
{
v___y_506_ = v___y_512_;
goto v___jp_505_;
}
else
{
lean_object* v___x_516_; 
v___x_516_ = lean_array_fswap(v___y_512_, v_lo_488_, v_hi_489_);
v___y_506_ = v___x_516_;
goto v___jp_505_;
}
}
}
v___jp_490_:
{
lean_object* v_pivot_492_; lean_object* v___x_493_; lean_object* v_fst_494_; lean_object* v_snd_495_; uint8_t v___x_496_; 
v_pivot_492_ = lean_array_fget(v___y_491_, v_hi_489_);
lean_inc_n(v_lo_488_, 2);
v___x_493_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg(v_hi_489_, v_pivot_492_, v___y_491_, v_lo_488_, v_lo_488_);
lean_dec(v_pivot_492_);
v_fst_494_ = lean_ctor_get(v___x_493_, 0);
lean_inc(v_fst_494_);
v_snd_495_ = lean_ctor_get(v___x_493_, 1);
lean_inc(v_snd_495_);
lean_dec_ref(v___x_493_);
v___x_496_ = lean_nat_dec_le(v_hi_489_, v_fst_494_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; lean_object* v___x_498_; lean_object* v___x_499_; 
v___x_497_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_n_486_, v_snd_495_, v_lo_488_, v_fst_494_);
v___x_498_ = lean_unsigned_to_nat(1u);
v___x_499_ = lean_nat_add(v_fst_494_, v___x_498_);
lean_dec(v_fst_494_);
v_as_487_ = v___x_497_;
v_lo_488_ = v___x_499_;
goto _start;
}
else
{
lean_dec(v_fst_494_);
lean_dec(v_lo_488_);
return v_snd_495_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg___boxed(lean_object* v_n_521_, lean_object* v_as_522_, lean_object* v_lo_523_, lean_object* v_hi_524_){
_start:
{
lean_object* v_res_525_; 
v_res_525_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_n_521_, v_as_522_, v_lo_523_, v_hi_524_);
lean_dec(v_hi_524_);
lean_dec(v_n_521_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_getModuleArray(lean_object* v_self_528_){
_start:
{
lean_object* v___y_531_; lean_object* v___y_532_; lean_object* v___y_533_; lean_object* v___y_534_; lean_object* v___y_538_; lean_object* v___y_539_; lean_object* v___y_540_; lean_object* v___y_541_; lean_object* v_config_543_; lean_object* v_globs_544_; lean_object* v___x_545_; lean_object* v_snd_547_; lean_object* v___x_554_; lean_object* v___x_555_; uint8_t v___x_556_; 
v_config_543_ = lean_ctor_get(v_self_528_, 2);
v_globs_544_ = lean_ctor_get(v_config_543_, 3);
lean_inc_ref(v_globs_544_);
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_554_ = lean_array_get_size(v_globs_544_);
v___x_555_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__0));
v___x_556_ = lean_nat_dec_lt(v___x_545_, v___x_554_);
if (v___x_556_ == 0)
{
lean_dec_ref(v_globs_544_);
lean_dec_ref(v_self_528_);
v_snd_547_ = v___x_555_;
goto v___jp_546_;
}
else
{
lean_object* v___x_557_; size_t v___x_558_; size_t v___x_559_; lean_object* v___x_560_; 
v___x_557_ = lean_box(0);
v___x_558_ = ((size_t)0ULL);
v___x_559_ = lean_usize_of_nat(v___x_554_);
v___x_560_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_LeanLib_getModuleArray_spec__2(v_self_528_, v_globs_544_, v___x_558_, v___x_559_, v___x_557_, v___x_555_);
lean_dec_ref(v_globs_544_);
if (lean_obj_tag(v___x_560_) == 0)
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
v___jp_530_:
{
lean_object* v___x_535_; lean_object* v___x_536_; 
v___x_535_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v___y_533_, v___y_532_, v___y_531_, v___y_534_);
lean_dec(v___y_534_);
lean_dec(v___y_533_);
v___x_536_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_536_, 0, v___x_535_);
return v___x_536_;
}
v___jp_537_:
{
uint8_t v___x_542_; 
v___x_542_ = lean_nat_dec_le(v___y_541_, v___y_538_);
if (v___x_542_ == 0)
{
lean_dec(v___y_538_);
lean_inc(v___y_541_);
v___y_531_ = v___y_541_;
v___y_532_ = v___y_539_;
v___y_533_ = v___y_540_;
v___y_534_ = v___y_541_;
goto v___jp_530_;
}
else
{
v___y_531_ = v___y_541_;
v___y_532_ = v___y_539_;
v___y_533_ = v___y_540_;
v___y_534_ = v___y_538_;
goto v___jp_530_;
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
v___y_538_ = v___x_551_;
v___y_539_ = v_snd_547_;
v___y_540_ = v___x_548_;
v___y_541_ = v___x_551_;
goto v___jp_537_;
}
else
{
v___y_538_ = v___x_551_;
v___y_539_ = v_snd_547_;
v___y_540_ = v___x_548_;
v___y_541_ = v___x_545_;
goto v___jp_537_;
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1(lean_object* v_n_574_, lean_object* v_as_575_, lean_object* v_lo_576_, lean_object* v_hi_577_, lean_object* v_w_578_, lean_object* v_hlo_579_, lean_object* v_hhi_580_){
_start:
{
lean_object* v___x_581_; 
v___x_581_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___redArg(v_n_574_, v_as_575_, v_lo_576_, v_hi_577_);
return v___x_581_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1___boxed(lean_object* v_n_582_, lean_object* v_as_583_, lean_object* v_lo_584_, lean_object* v_hi_585_, lean_object* v_w_586_, lean_object* v_hlo_587_, lean_object* v_hhi_588_){
_start:
{
lean_object* v_res_589_; 
v_res_589_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1(v_n_582_, v_as_583_, v_lo_584_, v_hi_585_, v_w_586_, v_hlo_587_, v_hhi_588_);
lean_dec(v_hi_585_);
lean_dec(v_n_582_);
return v_res_589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3(lean_object* v_n_590_, lean_object* v_lo_591_, lean_object* v_hi_592_, lean_object* v_hhi_593_, lean_object* v_pivot_594_, lean_object* v_as_595_, lean_object* v_i_596_, lean_object* v_k_597_, lean_object* v_ilo_598_, lean_object* v_ik_599_, lean_object* v_w_600_){
_start:
{
lean_object* v___x_601_; 
v___x_601_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___redArg(v_hi_592_, v_pivot_594_, v_as_595_, v_i_596_, v_k_597_);
return v___x_601_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3___boxed(lean_object* v_n_602_, lean_object* v_lo_603_, lean_object* v_hi_604_, lean_object* v_hhi_605_, lean_object* v_pivot_606_, lean_object* v_as_607_, lean_object* v_i_608_, lean_object* v_k_609_, lean_object* v_ilo_610_, lean_object* v_ik_611_, lean_object* v_w_612_){
_start:
{
lean_object* v_res_613_; 
v_res_613_ = l___private_Init_Data_Array_QSort_Basic_0__Array_qpartition_loop___at___00__private_Init_Data_Array_QSort_Basic_0__Array_qsort_sort___at___00Lake_LeanLib_getModuleArray_spec__1_spec__3(v_n_602_, v_lo_603_, v_hi_604_, v_hhi_605_, v_pivot_606_, v_as_607_, v_i_608_, v_k_609_, v_ilo_610_, v_ik_611_, v_w_612_);
lean_dec_ref(v_pivot_606_);
lean_dec(v_hi_604_);
lean_dec(v_lo_603_);
lean_dec(v_n_602_);
return v_res_613_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(lean_object* v_self_614_, lean_object* v_as_615_, size_t v_i_616_, size_t v_stop_617_, lean_object* v_b_618_){
_start:
{
lean_object* v___y_620_; uint8_t v___x_624_; 
v___x_624_ = lean_usize_dec_eq(v_i_616_, v_stop_617_);
if (v___x_624_ == 0)
{
lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_625_ = lean_array_uget_borrowed(v_as_615_, v_i_616_);
lean_inc_ref(v_self_614_);
lean_inc(v___x_625_);
v___x_626_ = l_Lake_LeanLib_findModule_x3f(v___x_625_, v_self_614_);
if (lean_obj_tag(v___x_626_) == 0)
{
v___y_620_ = v_b_618_;
goto v___jp_619_;
}
else
{
lean_object* v_val_627_; lean_object* v___x_628_; 
v_val_627_ = lean_ctor_get(v___x_626_, 0);
lean_inc(v_val_627_);
lean_dec_ref_known(v___x_626_, 1);
v___x_628_ = lean_array_push(v_b_618_, v_val_627_);
v___y_620_ = v___x_628_;
goto v___jp_619_;
}
}
else
{
lean_dec_ref(v_self_614_);
return v_b_618_;
}
v___jp_619_:
{
size_t v___x_621_; size_t v___x_622_; 
v___x_621_ = ((size_t)1ULL);
v___x_622_ = lean_usize_add(v_i_616_, v___x_621_);
v_i_616_ = v___x_622_;
v_b_618_ = v___y_620_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0___boxed(lean_object* v_self_629_, lean_object* v_as_630_, lean_object* v_i_631_, lean_object* v_stop_632_, lean_object* v_b_633_){
_start:
{
size_t v_i_boxed_634_; size_t v_stop_boxed_635_; lean_object* v_res_636_; 
v_i_boxed_634_ = lean_unbox_usize(v_i_631_);
lean_dec(v_i_631_);
v_stop_boxed_635_ = lean_unbox_usize(v_stop_632_);
lean_dec(v_stop_632_);
v_res_636_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_629_, v_as_630_, v_i_boxed_634_, v_stop_boxed_635_, v_b_633_);
lean_dec_ref(v_as_630_);
return v_res_636_;
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(lean_object* v_self_637_, lean_object* v_as_638_, lean_object* v_start_639_, lean_object* v_stop_640_){
_start:
{
lean_object* v___x_641_; uint8_t v___x_642_; 
v___x_641_ = ((lean_object*)(l_Lake_LeanLib_getModuleArray___closed__0));
v___x_642_ = lean_nat_dec_lt(v_start_639_, v_stop_640_);
if (v___x_642_ == 0)
{
lean_dec_ref(v_self_637_);
return v___x_641_;
}
else
{
lean_object* v___x_643_; uint8_t v___x_644_; 
v___x_643_ = lean_array_get_size(v_as_638_);
v___x_644_ = lean_nat_dec_le(v_stop_640_, v___x_643_);
if (v___x_644_ == 0)
{
uint8_t v___x_645_; 
v___x_645_ = lean_nat_dec_lt(v_start_639_, v___x_643_);
if (v___x_645_ == 0)
{
lean_dec_ref(v_self_637_);
return v___x_641_;
}
else
{
size_t v___x_646_; size_t v___x_647_; lean_object* v___x_648_; 
v___x_646_ = lean_usize_of_nat(v_start_639_);
v___x_647_ = lean_usize_of_nat(v___x_643_);
v___x_648_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_637_, v_as_638_, v___x_646_, v___x_647_, v___x_641_);
return v___x_648_;
}
}
else
{
size_t v___x_649_; size_t v___x_650_; lean_object* v___x_651_; 
v___x_649_ = lean_usize_of_nat(v_start_639_);
v___x_650_ = lean_usize_of_nat(v_stop_640_);
v___x_651_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0_spec__0(v_self_637_, v_as_638_, v___x_649_, v___x_650_, v___x_641_);
return v___x_651_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0___boxed(lean_object* v_self_652_, lean_object* v_as_653_, lean_object* v_start_654_, lean_object* v_stop_655_){
_start:
{
lean_object* v_res_656_; 
v_res_656_ = l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(v_self_652_, v_as_653_, v_start_654_, v_stop_655_);
lean_dec(v_stop_655_);
lean_dec(v_start_654_);
lean_dec_ref(v_as_653_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_rootModules(lean_object* v_self_657_){
_start:
{
lean_object* v_config_658_; lean_object* v_roots_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_662_; 
v_config_658_ = lean_ctor_get(v_self_657_, 2);
v_roots_659_ = lean_ctor_get(v_config_658_, 2);
lean_inc_ref(v_roots_659_);
v___x_660_ = lean_unsigned_to_nat(0u);
v___x_661_ = lean_array_get_size(v_roots_659_);
v___x_662_ = l_Array_filterMapM___at___00Lake_LeanLib_rootModules_spec__0(v_self_657_, v_roots_659_, v___x_660_, v___x_661_);
lean_dec_ref(v_roots_659_);
return v___x_662_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_pkg(lean_object* v_self_663_){
_start:
{
lean_object* v_lib_664_; lean_object* v_pkg_665_; 
v_lib_664_ = lean_ctor_get(v_self_663_, 0);
v_pkg_665_ = lean_ctor_get(v_lib_664_, 0);
lean_inc_ref(v_pkg_665_);
return v_pkg_665_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_pkg___boxed(lean_object* v_self_666_){
_start:
{
lean_object* v_res_667_; 
v_res_667_ = l_Lake_Module_pkg(v_self_666_);
lean_dec_ref(v_self_666_);
return v_res_667_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_rootDir(lean_object* v_self_668_){
_start:
{
lean_object* v_lib_669_; lean_object* v_pkg_670_; lean_object* v_config_671_; lean_object* v_config_672_; lean_object* v_dir_673_; lean_object* v_srcDir_674_; lean_object* v_srcDir_675_; lean_object* v___x_676_; lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_679_; 
v_lib_669_ = lean_ctor_get(v_self_668_, 0);
lean_inc_ref(v_lib_669_);
lean_dec_ref(v_self_668_);
v_pkg_670_ = lean_ctor_get(v_lib_669_, 0);
lean_inc_ref(v_pkg_670_);
v_config_671_ = lean_ctor_get(v_pkg_670_, 6);
lean_inc_ref(v_config_671_);
v_config_672_ = lean_ctor_get(v_lib_669_, 2);
lean_inc(v_config_672_);
lean_dec_ref(v_lib_669_);
v_dir_673_ = lean_ctor_get(v_pkg_670_, 4);
lean_inc_ref(v_dir_673_);
lean_dec_ref(v_pkg_670_);
v_srcDir_674_ = lean_ctor_get(v_config_671_, 4);
lean_inc_ref(v_srcDir_674_);
lean_dec_ref(v_config_671_);
v_srcDir_675_ = lean_ctor_get(v_config_672_, 1);
lean_inc_ref(v_srcDir_675_);
lean_dec(v_config_672_);
v___x_676_ = l_System_FilePath_normalize(v_srcDir_674_);
v___x_677_ = l_Lake_joinRelative(v_dir_673_, v___x_676_);
v___x_678_ = l_System_FilePath_normalize(v_srcDir_675_);
v___x_679_ = l_Lake_joinRelative(v___x_677_, v___x_678_);
return v___x_679_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_fileName(lean_object* v_ext_680_, lean_object* v_self_681_){
_start:
{
lean_object* v_name_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v_name_682_ = lean_ctor_get(v_self_681_, 1);
v___x_683_ = l_Lean_Name_getString_x21(v_name_682_);
v___x_684_ = l_System_FilePath_addExtension(v___x_683_, v_ext_680_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_fileName___boxed(lean_object* v_ext_685_, lean_object* v_self_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_Lake_Module_fileName(v_ext_685_, v_self_686_);
lean_dec_ref(v_self_686_);
lean_dec_ref(v_ext_685_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_filePath(lean_object* v_dir_688_, lean_object* v_ext_689_, lean_object* v_self_690_){
_start:
{
lean_object* v_name_691_; lean_object* v___x_692_; 
v_name_691_ = lean_ctor_get(v_self_690_, 1);
lean_inc(v_name_691_);
lean_dec_ref(v_self_690_);
v___x_692_ = l_Lean_modToFilePath(v_dir_688_, v_name_691_, v_ext_689_);
return v___x_692_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_filePath___boxed(lean_object* v_dir_693_, lean_object* v_ext_694_, lean_object* v_self_695_){
_start:
{
lean_object* v_res_696_; 
v_res_696_ = l_Lake_Module_filePath(v_dir_693_, v_ext_694_, v_self_695_);
lean_dec_ref(v_ext_694_);
lean_dec_ref(v_dir_693_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_srcPath(lean_object* v_ext_697_, lean_object* v_self_698_){
_start:
{
lean_object* v_lib_699_; lean_object* v_pkg_700_; lean_object* v_config_701_; lean_object* v_config_702_; lean_object* v_name_703_; lean_object* v_dir_704_; lean_object* v_srcDir_705_; lean_object* v_srcDir_706_; lean_object* v___x_707_; lean_object* v___x_708_; lean_object* v___x_709_; lean_object* v___x_710_; lean_object* v___x_711_; 
v_lib_699_ = lean_ctor_get(v_self_698_, 0);
v_pkg_700_ = lean_ctor_get(v_lib_699_, 0);
lean_inc_ref(v_pkg_700_);
v_config_701_ = lean_ctor_get(v_pkg_700_, 6);
lean_inc_ref(v_config_701_);
v_config_702_ = lean_ctor_get(v_lib_699_, 2);
lean_inc(v_config_702_);
v_name_703_ = lean_ctor_get(v_self_698_, 1);
lean_inc(v_name_703_);
lean_dec_ref(v_self_698_);
v_dir_704_ = lean_ctor_get(v_pkg_700_, 4);
lean_inc_ref(v_dir_704_);
lean_dec_ref(v_pkg_700_);
v_srcDir_705_ = lean_ctor_get(v_config_701_, 4);
lean_inc_ref(v_srcDir_705_);
lean_dec_ref(v_config_701_);
v_srcDir_706_ = lean_ctor_get(v_config_702_, 1);
lean_inc_ref(v_srcDir_706_);
lean_dec(v_config_702_);
v___x_707_ = l_System_FilePath_normalize(v_srcDir_705_);
v___x_708_ = l_Lake_joinRelative(v_dir_704_, v___x_707_);
v___x_709_ = l_System_FilePath_normalize(v_srcDir_706_);
v___x_710_ = l_Lake_joinRelative(v___x_708_, v___x_709_);
v___x_711_ = l_Lean_modToFilePath(v___x_710_, v_name_703_, v_ext_697_);
lean_dec_ref(v___x_710_);
return v___x_711_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_srcPath___boxed(lean_object* v_ext_712_, lean_object* v_self_713_){
_start:
{
lean_object* v_res_714_; 
v_res_714_ = l_Lake_Module_srcPath(v_ext_712_, v_self_713_);
lean_dec_ref(v_ext_712_);
return v_res_714_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanFile(lean_object* v_self_715_){
_start:
{
lean_object* v_lib_716_; lean_object* v_pkg_717_; lean_object* v_config_718_; lean_object* v_config_719_; lean_object* v_name_720_; lean_object* v_dir_721_; lean_object* v_srcDir_722_; lean_object* v_srcDir_723_; lean_object* v___x_724_; lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_728_; lean_object* v___x_729_; 
v_lib_716_ = lean_ctor_get(v_self_715_, 0);
v_pkg_717_ = lean_ctor_get(v_lib_716_, 0);
lean_inc_ref(v_pkg_717_);
v_config_718_ = lean_ctor_get(v_pkg_717_, 6);
lean_inc_ref(v_config_718_);
v_config_719_ = lean_ctor_get(v_lib_716_, 2);
lean_inc(v_config_719_);
v_name_720_ = lean_ctor_get(v_self_715_, 1);
lean_inc(v_name_720_);
lean_dec_ref(v_self_715_);
v_dir_721_ = lean_ctor_get(v_pkg_717_, 4);
lean_inc_ref(v_dir_721_);
lean_dec_ref(v_pkg_717_);
v_srcDir_722_ = lean_ctor_get(v_config_718_, 4);
lean_inc_ref(v_srcDir_722_);
lean_dec_ref(v_config_718_);
v_srcDir_723_ = lean_ctor_get(v_config_719_, 1);
lean_inc_ref(v_srcDir_723_);
lean_dec(v_config_719_);
v___x_724_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0));
v___x_725_ = l_System_FilePath_normalize(v_srcDir_722_);
v___x_726_ = l_Lake_joinRelative(v_dir_721_, v___x_725_);
v___x_727_ = l_System_FilePath_normalize(v_srcDir_723_);
v___x_728_ = l_Lake_joinRelative(v___x_726_, v___x_727_);
v___x_729_ = l_Lean_modToFilePath(v___x_728_, v_name_720_, v___x_724_);
lean_dec_ref(v___x_728_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_relLeanFile(lean_object* v_self_730_){
_start:
{
lean_object* v_lib_731_; lean_object* v_pkg_732_; lean_object* v_config_733_; lean_object* v_config_734_; lean_object* v_name_735_; lean_object* v_dir_736_; lean_object* v_srcDir_737_; lean_object* v_srcDir_738_; lean_object* v___x_739_; lean_object* v___x_740_; lean_object* v___x_741_; lean_object* v___x_742_; lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v_lib_731_ = lean_ctor_get(v_self_730_, 0);
v_pkg_732_ = lean_ctor_get(v_lib_731_, 0);
lean_inc_ref(v_pkg_732_);
v_config_733_ = lean_ctor_get(v_pkg_732_, 6);
lean_inc_ref(v_config_733_);
v_config_734_ = lean_ctor_get(v_lib_731_, 2);
lean_inc(v_config_734_);
v_name_735_ = lean_ctor_get(v_self_730_, 1);
lean_inc(v_name_735_);
lean_dec_ref(v_self_730_);
v_dir_736_ = lean_ctor_get(v_pkg_732_, 4);
lean_inc_ref_n(v_dir_736_, 2);
lean_dec_ref(v_pkg_732_);
v_srcDir_737_ = lean_ctor_get(v_config_733_, 4);
lean_inc_ref(v_srcDir_737_);
lean_dec_ref(v_config_733_);
v_srcDir_738_ = lean_ctor_get(v_config_734_, 1);
lean_inc_ref(v_srcDir_738_);
lean_dec(v_config_734_);
v___x_739_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_forEachModuleInDir___at___00Lake_LeanLib_getModuleArray_spec__0_spec__1___closed__0));
v___x_740_ = l_System_FilePath_normalize(v_srcDir_737_);
v___x_741_ = l_Lake_joinRelative(v_dir_736_, v___x_740_);
v___x_742_ = l_System_FilePath_normalize(v_srcDir_738_);
v___x_743_ = l_Lake_joinRelative(v___x_741_, v___x_742_);
v___x_744_ = l_Lean_modToFilePath(v___x_743_, v_name_735_, v___x_739_);
lean_dec_ref(v___x_743_);
v___x_745_ = l_Lake_relPathFrom(v_dir_736_, v___x_744_);
lean_dec_ref(v_dir_736_);
return v___x_745_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath(lean_object* v_ext_746_, lean_object* v_self_747_){
_start:
{
lean_object* v_lib_748_; lean_object* v_pkg_749_; lean_object* v_config_750_; lean_object* v_name_751_; lean_object* v_dir_752_; lean_object* v_buildDir_753_; lean_object* v_leanLibDir_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_759_; 
v_lib_748_ = lean_ctor_get(v_self_747_, 0);
v_pkg_749_ = lean_ctor_get(v_lib_748_, 0);
lean_inc_ref(v_pkg_749_);
v_config_750_ = lean_ctor_get(v_pkg_749_, 6);
lean_inc_ref(v_config_750_);
v_name_751_ = lean_ctor_get(v_self_747_, 1);
lean_inc(v_name_751_);
lean_dec_ref(v_self_747_);
v_dir_752_ = lean_ctor_get(v_pkg_749_, 4);
lean_inc_ref(v_dir_752_);
lean_dec_ref(v_pkg_749_);
v_buildDir_753_ = lean_ctor_get(v_config_750_, 5);
lean_inc_ref(v_buildDir_753_);
v_leanLibDir_754_ = lean_ctor_get(v_config_750_, 6);
lean_inc_ref(v_leanLibDir_754_);
lean_dec_ref(v_config_750_);
v___x_755_ = l_System_FilePath_normalize(v_buildDir_753_);
v___x_756_ = l_Lake_joinRelative(v_dir_752_, v___x_755_);
v___x_757_ = l_System_FilePath_normalize(v_leanLibDir_754_);
v___x_758_ = l_Lake_joinRelative(v___x_756_, v___x_757_);
v___x_759_ = l_Lean_modToFilePath(v___x_758_, v_name_751_, v_ext_746_);
lean_dec_ref(v___x_758_);
return v___x_759_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibPath___boxed(lean_object* v_ext_760_, lean_object* v_self_761_){
_start:
{
lean_object* v_res_762_; 
v_res_762_ = l_Lake_Module_leanLibPath(v_ext_760_, v_self_761_);
lean_dec_ref(v_ext_760_);
return v_res_762_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanLibDir(lean_object* v_self_763_){
_start:
{
lean_object* v_lib_764_; lean_object* v_pkg_765_; lean_object* v_config_766_; lean_object* v_name_767_; lean_object* v_dir_768_; lean_object* v_buildDir_769_; lean_object* v_leanLibDir_770_; lean_object* v___x_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; 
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
v___x_771_ = l_System_FilePath_normalize(v_buildDir_769_);
v___x_772_ = l_Lake_joinRelative(v_dir_768_, v___x_771_);
v___x_773_ = l_System_FilePath_normalize(v_leanLibDir_770_);
v___x_774_ = l_Lake_joinRelative(v___x_772_, v___x_773_);
v___x_775_ = l_Lean_Name_getPrefix(v_name_767_);
lean_dec(v_name_767_);
v___x_776_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_777_ = l_Lean_modToFilePath(v___x_774_, v___x_775_, v___x_776_);
lean_dec_ref(v___x_774_);
return v___x_777_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanFile(lean_object* v_self_779_){
_start:
{
lean_object* v_lib_780_; lean_object* v_pkg_781_; lean_object* v_config_782_; lean_object* v_name_783_; lean_object* v_dir_784_; lean_object* v_buildDir_785_; lean_object* v_leanLibDir_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; 
v_lib_780_ = lean_ctor_get(v_self_779_, 0);
v_pkg_781_ = lean_ctor_get(v_lib_780_, 0);
lean_inc_ref(v_pkg_781_);
v_config_782_ = lean_ctor_get(v_pkg_781_, 6);
lean_inc_ref(v_config_782_);
v_name_783_ = lean_ctor_get(v_self_779_, 1);
lean_inc(v_name_783_);
lean_dec_ref(v_self_779_);
v_dir_784_ = lean_ctor_get(v_pkg_781_, 4);
lean_inc_ref(v_dir_784_);
lean_dec_ref(v_pkg_781_);
v_buildDir_785_ = lean_ctor_get(v_config_782_, 5);
lean_inc_ref(v_buildDir_785_);
v_leanLibDir_786_ = lean_ctor_get(v_config_782_, 6);
lean_inc_ref(v_leanLibDir_786_);
lean_dec_ref(v_config_782_);
v___x_787_ = ((lean_object*)(l_Lake_Module_oleanFile___closed__0));
v___x_788_ = l_System_FilePath_normalize(v_buildDir_785_);
v___x_789_ = l_Lake_joinRelative(v_dir_784_, v___x_788_);
v___x_790_ = l_System_FilePath_normalize(v_leanLibDir_786_);
v___x_791_ = l_Lake_joinRelative(v___x_789_, v___x_790_);
v___x_792_ = l_Lean_modToFilePath(v___x_791_, v_name_783_, v___x_787_);
lean_dec_ref(v___x_791_);
return v___x_792_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanServerFile(lean_object* v_self_794_){
_start:
{
lean_object* v_lib_795_; lean_object* v_pkg_796_; lean_object* v_config_797_; lean_object* v_name_798_; lean_object* v_dir_799_; lean_object* v_buildDir_800_; lean_object* v_leanLibDir_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; 
v_lib_795_ = lean_ctor_get(v_self_794_, 0);
v_pkg_796_ = lean_ctor_get(v_lib_795_, 0);
lean_inc_ref(v_pkg_796_);
v_config_797_ = lean_ctor_get(v_pkg_796_, 6);
lean_inc_ref(v_config_797_);
v_name_798_ = lean_ctor_get(v_self_794_, 1);
lean_inc(v_name_798_);
lean_dec_ref(v_self_794_);
v_dir_799_ = lean_ctor_get(v_pkg_796_, 4);
lean_inc_ref(v_dir_799_);
lean_dec_ref(v_pkg_796_);
v_buildDir_800_ = lean_ctor_get(v_config_797_, 5);
lean_inc_ref(v_buildDir_800_);
v_leanLibDir_801_ = lean_ctor_get(v_config_797_, 6);
lean_inc_ref(v_leanLibDir_801_);
lean_dec_ref(v_config_797_);
v___x_802_ = ((lean_object*)(l_Lake_Module_oleanServerFile___closed__0));
v___x_803_ = l_System_FilePath_normalize(v_buildDir_800_);
v___x_804_ = l_Lake_joinRelative(v_dir_799_, v___x_803_);
v___x_805_ = l_System_FilePath_normalize(v_leanLibDir_801_);
v___x_806_ = l_Lake_joinRelative(v___x_804_, v___x_805_);
v___x_807_ = l_Lean_modToFilePath(v___x_806_, v_name_798_, v___x_802_);
lean_dec_ref(v___x_806_);
return v___x_807_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_oleanPrivateFile(lean_object* v_self_809_){
_start:
{
lean_object* v_lib_810_; lean_object* v_pkg_811_; lean_object* v_config_812_; lean_object* v_name_813_; lean_object* v_dir_814_; lean_object* v_buildDir_815_; lean_object* v_leanLibDir_816_; lean_object* v___x_817_; lean_object* v___x_818_; lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; 
v_lib_810_ = lean_ctor_get(v_self_809_, 0);
v_pkg_811_ = lean_ctor_get(v_lib_810_, 0);
lean_inc_ref(v_pkg_811_);
v_config_812_ = lean_ctor_get(v_pkg_811_, 6);
lean_inc_ref(v_config_812_);
v_name_813_ = lean_ctor_get(v_self_809_, 1);
lean_inc(v_name_813_);
lean_dec_ref(v_self_809_);
v_dir_814_ = lean_ctor_get(v_pkg_811_, 4);
lean_inc_ref(v_dir_814_);
lean_dec_ref(v_pkg_811_);
v_buildDir_815_ = lean_ctor_get(v_config_812_, 5);
lean_inc_ref(v_buildDir_815_);
v_leanLibDir_816_ = lean_ctor_get(v_config_812_, 6);
lean_inc_ref(v_leanLibDir_816_);
lean_dec_ref(v_config_812_);
v___x_817_ = ((lean_object*)(l_Lake_Module_oleanPrivateFile___closed__0));
v___x_818_ = l_System_FilePath_normalize(v_buildDir_815_);
v___x_819_ = l_Lake_joinRelative(v_dir_814_, v___x_818_);
v___x_820_ = l_System_FilePath_normalize(v_leanLibDir_816_);
v___x_821_ = l_Lake_joinRelative(v___x_819_, v___x_820_);
v___x_822_ = l_Lean_modToFilePath(v___x_821_, v_name_813_, v___x_817_);
lean_dec_ref(v___x_821_);
return v___x_822_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_ileanFile(lean_object* v_self_824_){
_start:
{
lean_object* v_lib_825_; lean_object* v_pkg_826_; lean_object* v_config_827_; lean_object* v_name_828_; lean_object* v_dir_829_; lean_object* v_buildDir_830_; lean_object* v_leanLibDir_831_; lean_object* v___x_832_; lean_object* v___x_833_; lean_object* v___x_834_; lean_object* v___x_835_; lean_object* v___x_836_; lean_object* v___x_837_; 
v_lib_825_ = lean_ctor_get(v_self_824_, 0);
v_pkg_826_ = lean_ctor_get(v_lib_825_, 0);
lean_inc_ref(v_pkg_826_);
v_config_827_ = lean_ctor_get(v_pkg_826_, 6);
lean_inc_ref(v_config_827_);
v_name_828_ = lean_ctor_get(v_self_824_, 1);
lean_inc(v_name_828_);
lean_dec_ref(v_self_824_);
v_dir_829_ = lean_ctor_get(v_pkg_826_, 4);
lean_inc_ref(v_dir_829_);
lean_dec_ref(v_pkg_826_);
v_buildDir_830_ = lean_ctor_get(v_config_827_, 5);
lean_inc_ref(v_buildDir_830_);
v_leanLibDir_831_ = lean_ctor_get(v_config_827_, 6);
lean_inc_ref(v_leanLibDir_831_);
lean_dec_ref(v_config_827_);
v___x_832_ = ((lean_object*)(l_Lake_Module_ileanFile___closed__0));
v___x_833_ = l_System_FilePath_normalize(v_buildDir_830_);
v___x_834_ = l_Lake_joinRelative(v_dir_829_, v___x_833_);
v___x_835_ = l_System_FilePath_normalize(v_leanLibDir_831_);
v___x_836_ = l_Lake_joinRelative(v___x_834_, v___x_835_);
v___x_837_ = l_Lean_modToFilePath(v___x_836_, v_name_828_, v___x_832_);
lean_dec_ref(v___x_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irSigFile(lean_object* v_self_839_){
_start:
{
lean_object* v_lib_840_; lean_object* v_pkg_841_; lean_object* v_config_842_; lean_object* v_name_843_; lean_object* v_dir_844_; lean_object* v_buildDir_845_; lean_object* v_leanLibDir_846_; lean_object* v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; 
v_lib_840_ = lean_ctor_get(v_self_839_, 0);
v_pkg_841_ = lean_ctor_get(v_lib_840_, 0);
lean_inc_ref(v_pkg_841_);
v_config_842_ = lean_ctor_get(v_pkg_841_, 6);
lean_inc_ref(v_config_842_);
v_name_843_ = lean_ctor_get(v_self_839_, 1);
lean_inc(v_name_843_);
lean_dec_ref(v_self_839_);
v_dir_844_ = lean_ctor_get(v_pkg_841_, 4);
lean_inc_ref(v_dir_844_);
lean_dec_ref(v_pkg_841_);
v_buildDir_845_ = lean_ctor_get(v_config_842_, 5);
lean_inc_ref(v_buildDir_845_);
v_leanLibDir_846_ = lean_ctor_get(v_config_842_, 6);
lean_inc_ref(v_leanLibDir_846_);
lean_dec_ref(v_config_842_);
v___x_847_ = ((lean_object*)(l_Lake_Module_irSigFile___closed__0));
v___x_848_ = l_System_FilePath_normalize(v_buildDir_845_);
v___x_849_ = l_Lake_joinRelative(v_dir_844_, v___x_848_);
v___x_850_ = l_System_FilePath_normalize(v_leanLibDir_846_);
v___x_851_ = l_Lake_joinRelative(v___x_849_, v___x_850_);
v___x_852_ = l_Lean_modToFilePath(v___x_851_, v_name_843_, v___x_847_);
lean_dec_ref(v___x_851_);
return v___x_852_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irFile(lean_object* v_self_854_){
_start:
{
lean_object* v_lib_855_; lean_object* v_pkg_856_; lean_object* v_config_857_; lean_object* v_name_858_; lean_object* v_dir_859_; lean_object* v_buildDir_860_; lean_object* v_leanLibDir_861_; lean_object* v___x_862_; lean_object* v___x_863_; lean_object* v___x_864_; lean_object* v___x_865_; lean_object* v___x_866_; lean_object* v___x_867_; 
v_lib_855_ = lean_ctor_get(v_self_854_, 0);
v_pkg_856_ = lean_ctor_get(v_lib_855_, 0);
lean_inc_ref(v_pkg_856_);
v_config_857_ = lean_ctor_get(v_pkg_856_, 6);
lean_inc_ref(v_config_857_);
v_name_858_ = lean_ctor_get(v_self_854_, 1);
lean_inc(v_name_858_);
lean_dec_ref(v_self_854_);
v_dir_859_ = lean_ctor_get(v_pkg_856_, 4);
lean_inc_ref(v_dir_859_);
lean_dec_ref(v_pkg_856_);
v_buildDir_860_ = lean_ctor_get(v_config_857_, 5);
lean_inc_ref(v_buildDir_860_);
v_leanLibDir_861_ = lean_ctor_get(v_config_857_, 6);
lean_inc_ref(v_leanLibDir_861_);
lean_dec_ref(v_config_857_);
v___x_862_ = ((lean_object*)(l_Lake_Module_irFile___closed__0));
v___x_863_ = l_System_FilePath_normalize(v_buildDir_860_);
v___x_864_ = l_Lake_joinRelative(v_dir_859_, v___x_863_);
v___x_865_ = l_System_FilePath_normalize(v_leanLibDir_861_);
v___x_866_ = l_Lake_joinRelative(v___x_864_, v___x_865_);
v___x_867_ = l_Lean_modToFilePath(v___x_866_, v_name_858_, v___x_862_);
lean_dec_ref(v___x_866_);
return v___x_867_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_traceFile(lean_object* v_self_869_){
_start:
{
lean_object* v_lib_870_; lean_object* v_pkg_871_; lean_object* v_config_872_; lean_object* v_name_873_; lean_object* v_dir_874_; lean_object* v_buildDir_875_; lean_object* v_leanLibDir_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; lean_object* v___x_880_; lean_object* v___x_881_; lean_object* v___x_882_; 
v_lib_870_ = lean_ctor_get(v_self_869_, 0);
v_pkg_871_ = lean_ctor_get(v_lib_870_, 0);
lean_inc_ref(v_pkg_871_);
v_config_872_ = lean_ctor_get(v_pkg_871_, 6);
lean_inc_ref(v_config_872_);
v_name_873_ = lean_ctor_get(v_self_869_, 1);
lean_inc(v_name_873_);
lean_dec_ref(v_self_869_);
v_dir_874_ = lean_ctor_get(v_pkg_871_, 4);
lean_inc_ref(v_dir_874_);
lean_dec_ref(v_pkg_871_);
v_buildDir_875_ = lean_ctor_get(v_config_872_, 5);
lean_inc_ref(v_buildDir_875_);
v_leanLibDir_876_ = lean_ctor_get(v_config_872_, 6);
lean_inc_ref(v_leanLibDir_876_);
lean_dec_ref(v_config_872_);
v___x_877_ = ((lean_object*)(l_Lake_Module_traceFile___closed__0));
v___x_878_ = l_System_FilePath_normalize(v_buildDir_875_);
v___x_879_ = l_Lake_joinRelative(v_dir_874_, v___x_878_);
v___x_880_ = l_System_FilePath_normalize(v_leanLibDir_876_);
v___x_881_ = l_Lake_joinRelative(v___x_879_, v___x_880_);
v___x_882_ = l_Lean_modToFilePath(v___x_881_, v_name_873_, v___x_877_);
lean_dec_ref(v___x_881_);
return v___x_882_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irTraceFile(lean_object* v_self_884_){
_start:
{
lean_object* v_lib_885_; lean_object* v_pkg_886_; lean_object* v_config_887_; lean_object* v_name_888_; lean_object* v_dir_889_; lean_object* v_buildDir_890_; lean_object* v_leanLibDir_891_; lean_object* v___x_892_; lean_object* v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; lean_object* v___x_896_; lean_object* v___x_897_; 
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
v_leanLibDir_891_ = lean_ctor_get(v_config_887_, 6);
lean_inc_ref(v_leanLibDir_891_);
lean_dec_ref(v_config_887_);
v___x_892_ = ((lean_object*)(l_Lake_Module_irTraceFile___closed__0));
v___x_893_ = l_System_FilePath_normalize(v_buildDir_890_);
v___x_894_ = l_Lake_joinRelative(v_dir_889_, v___x_893_);
v___x_895_ = l_System_FilePath_normalize(v_leanLibDir_891_);
v___x_896_ = l_Lake_joinRelative(v___x_894_, v___x_895_);
v___x_897_ = l_Lean_modToFilePath(v___x_896_, v_name_888_, v___x_892_);
lean_dec_ref(v___x_896_);
return v___x_897_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irPath(lean_object* v_ext_898_, lean_object* v_self_899_){
_start:
{
lean_object* v_lib_900_; lean_object* v_pkg_901_; lean_object* v_config_902_; lean_object* v_name_903_; lean_object* v_dir_904_; lean_object* v_buildDir_905_; lean_object* v_irDir_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___x_911_; 
v_lib_900_ = lean_ctor_get(v_self_899_, 0);
v_pkg_901_ = lean_ctor_get(v_lib_900_, 0);
lean_inc_ref(v_pkg_901_);
v_config_902_ = lean_ctor_get(v_pkg_901_, 6);
lean_inc_ref(v_config_902_);
v_name_903_ = lean_ctor_get(v_self_899_, 1);
lean_inc(v_name_903_);
lean_dec_ref(v_self_899_);
v_dir_904_ = lean_ctor_get(v_pkg_901_, 4);
lean_inc_ref(v_dir_904_);
lean_dec_ref(v_pkg_901_);
v_buildDir_905_ = lean_ctor_get(v_config_902_, 5);
lean_inc_ref(v_buildDir_905_);
v_irDir_906_ = lean_ctor_get(v_config_902_, 9);
lean_inc_ref(v_irDir_906_);
lean_dec_ref(v_config_902_);
v___x_907_ = l_System_FilePath_normalize(v_buildDir_905_);
v___x_908_ = l_Lake_joinRelative(v_dir_904_, v___x_907_);
v___x_909_ = l_System_FilePath_normalize(v_irDir_906_);
v___x_910_ = l_Lake_joinRelative(v___x_908_, v___x_909_);
v___x_911_ = l_Lean_modToFilePath(v___x_910_, v_name_903_, v_ext_898_);
lean_dec_ref(v___x_910_);
return v___x_911_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irPath___boxed(lean_object* v_ext_912_, lean_object* v_self_913_){
_start:
{
lean_object* v_res_914_; 
v_res_914_ = l_Lake_Module_irPath(v_ext_912_, v_self_913_);
lean_dec_ref(v_ext_912_);
return v_res_914_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irDir(lean_object* v_self_915_){
_start:
{
lean_object* v_lib_916_; lean_object* v_pkg_917_; lean_object* v_config_918_; lean_object* v_name_919_; lean_object* v_dir_920_; lean_object* v_buildDir_921_; lean_object* v_irDir_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_929_; 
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
v___x_923_ = l_System_FilePath_normalize(v_buildDir_921_);
v___x_924_ = l_Lake_joinRelative(v_dir_920_, v___x_923_);
v___x_925_ = l_System_FilePath_normalize(v_irDir_922_);
v___x_926_ = l_Lake_joinRelative(v___x_924_, v___x_925_);
v___x_927_ = l_Lean_Name_getPrefix(v_name_919_);
lean_dec(v_name_919_);
v___x_928_ = ((lean_object*)(l_String_dropSuffix_x3f___at___00Lake_LeanLib_findModuleBySrc_x3f_spec__3___redArg___closed__0));
v___x_929_ = l_Lean_modToFilePath(v___x_926_, v___x_927_, v___x_928_);
lean_dec_ref(v___x_926_);
return v___x_929_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_setupFile(lean_object* v_self_931_){
_start:
{
lean_object* v_lib_932_; lean_object* v_pkg_933_; lean_object* v_config_934_; lean_object* v_name_935_; lean_object* v_dir_936_; lean_object* v_buildDir_937_; lean_object* v_irDir_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; 
v_lib_932_ = lean_ctor_get(v_self_931_, 0);
v_pkg_933_ = lean_ctor_get(v_lib_932_, 0);
lean_inc_ref(v_pkg_933_);
v_config_934_ = lean_ctor_get(v_pkg_933_, 6);
lean_inc_ref(v_config_934_);
v_name_935_ = lean_ctor_get(v_self_931_, 1);
lean_inc(v_name_935_);
lean_dec_ref(v_self_931_);
v_dir_936_ = lean_ctor_get(v_pkg_933_, 4);
lean_inc_ref(v_dir_936_);
lean_dec_ref(v_pkg_933_);
v_buildDir_937_ = lean_ctor_get(v_config_934_, 5);
lean_inc_ref(v_buildDir_937_);
v_irDir_938_ = lean_ctor_get(v_config_934_, 9);
lean_inc_ref(v_irDir_938_);
lean_dec_ref(v_config_934_);
v___x_939_ = ((lean_object*)(l_Lake_Module_setupFile___closed__0));
v___x_940_ = l_System_FilePath_normalize(v_buildDir_937_);
v___x_941_ = l_Lake_joinRelative(v_dir_936_, v___x_940_);
v___x_942_ = l_System_FilePath_normalize(v_irDir_938_);
v___x_943_ = l_Lake_joinRelative(v___x_941_, v___x_942_);
v___x_944_ = l_Lean_modToFilePath(v___x_943_, v_name_935_, v___x_939_);
lean_dec_ref(v___x_943_);
return v___x_944_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_irSetupFile(lean_object* v_self_946_){
_start:
{
lean_object* v_lib_947_; lean_object* v_pkg_948_; lean_object* v_config_949_; lean_object* v_name_950_; lean_object* v_dir_951_; lean_object* v_buildDir_952_; lean_object* v_irDir_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; 
v_lib_947_ = lean_ctor_get(v_self_946_, 0);
v_pkg_948_ = lean_ctor_get(v_lib_947_, 0);
lean_inc_ref(v_pkg_948_);
v_config_949_ = lean_ctor_get(v_pkg_948_, 6);
lean_inc_ref(v_config_949_);
v_name_950_ = lean_ctor_get(v_self_946_, 1);
lean_inc(v_name_950_);
lean_dec_ref(v_self_946_);
v_dir_951_ = lean_ctor_get(v_pkg_948_, 4);
lean_inc_ref(v_dir_951_);
lean_dec_ref(v_pkg_948_);
v_buildDir_952_ = lean_ctor_get(v_config_949_, 5);
lean_inc_ref(v_buildDir_952_);
v_irDir_953_ = lean_ctor_get(v_config_949_, 9);
lean_inc_ref(v_irDir_953_);
lean_dec_ref(v_config_949_);
v___x_954_ = ((lean_object*)(l_Lake_Module_irSetupFile___closed__0));
v___x_955_ = l_System_FilePath_normalize(v_buildDir_952_);
v___x_956_ = l_Lake_joinRelative(v_dir_951_, v___x_955_);
v___x_957_ = l_System_FilePath_normalize(v_irDir_953_);
v___x_958_ = l_Lake_joinRelative(v___x_956_, v___x_957_);
v___x_959_ = l_Lean_modToFilePath(v___x_958_, v_name_950_, v___x_954_);
lean_dec_ref(v___x_958_);
return v___x_959_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_cFile(lean_object* v_self_961_){
_start:
{
lean_object* v_lib_962_; lean_object* v_pkg_963_; lean_object* v_config_964_; lean_object* v_name_965_; lean_object* v_dir_966_; lean_object* v_buildDir_967_; lean_object* v_irDir_968_; lean_object* v___x_969_; lean_object* v___x_970_; lean_object* v___x_971_; lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; 
v_lib_962_ = lean_ctor_get(v_self_961_, 0);
v_pkg_963_ = lean_ctor_get(v_lib_962_, 0);
lean_inc_ref(v_pkg_963_);
v_config_964_ = lean_ctor_get(v_pkg_963_, 6);
lean_inc_ref(v_config_964_);
v_name_965_ = lean_ctor_get(v_self_961_, 1);
lean_inc(v_name_965_);
lean_dec_ref(v_self_961_);
v_dir_966_ = lean_ctor_get(v_pkg_963_, 4);
lean_inc_ref(v_dir_966_);
lean_dec_ref(v_pkg_963_);
v_buildDir_967_ = lean_ctor_get(v_config_964_, 5);
lean_inc_ref(v_buildDir_967_);
v_irDir_968_ = lean_ctor_get(v_config_964_, 9);
lean_inc_ref(v_irDir_968_);
lean_dec_ref(v_config_964_);
v___x_969_ = ((lean_object*)(l_Lake_Module_cFile___closed__0));
v___x_970_ = l_System_FilePath_normalize(v_buildDir_967_);
v___x_971_ = l_Lake_joinRelative(v_dir_966_, v___x_970_);
v___x_972_ = l_System_FilePath_normalize(v_irDir_968_);
v___x_973_ = l_Lake_joinRelative(v___x_971_, v___x_972_);
v___x_974_ = l_Lean_modToFilePath(v___x_973_, v_name_965_, v___x_969_);
lean_dec_ref(v___x_973_);
return v___x_974_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_coExportFile(lean_object* v_self_976_){
_start:
{
lean_object* v_lib_977_; lean_object* v_pkg_978_; lean_object* v_config_979_; lean_object* v_name_980_; lean_object* v_dir_981_; lean_object* v_buildDir_982_; lean_object* v_irDir_983_; lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; lean_object* v___x_987_; lean_object* v___x_988_; lean_object* v___x_989_; 
v_lib_977_ = lean_ctor_get(v_self_976_, 0);
v_pkg_978_ = lean_ctor_get(v_lib_977_, 0);
lean_inc_ref(v_pkg_978_);
v_config_979_ = lean_ctor_get(v_pkg_978_, 6);
lean_inc_ref(v_config_979_);
v_name_980_ = lean_ctor_get(v_self_976_, 1);
lean_inc(v_name_980_);
lean_dec_ref(v_self_976_);
v_dir_981_ = lean_ctor_get(v_pkg_978_, 4);
lean_inc_ref(v_dir_981_);
lean_dec_ref(v_pkg_978_);
v_buildDir_982_ = lean_ctor_get(v_config_979_, 5);
lean_inc_ref(v_buildDir_982_);
v_irDir_983_ = lean_ctor_get(v_config_979_, 9);
lean_inc_ref(v_irDir_983_);
lean_dec_ref(v_config_979_);
v___x_984_ = ((lean_object*)(l_Lake_Module_coExportFile___closed__0));
v___x_985_ = l_System_FilePath_normalize(v_buildDir_982_);
v___x_986_ = l_Lake_joinRelative(v_dir_981_, v___x_985_);
v___x_987_ = l_System_FilePath_normalize(v_irDir_983_);
v___x_988_ = l_Lake_joinRelative(v___x_986_, v___x_987_);
v___x_989_ = l_Lean_modToFilePath(v___x_988_, v_name_980_, v___x_984_);
lean_dec_ref(v___x_988_);
return v___x_989_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_coNoExportFile(lean_object* v_self_991_){
_start:
{
lean_object* v_lib_992_; lean_object* v_pkg_993_; lean_object* v_config_994_; lean_object* v_name_995_; lean_object* v_dir_996_; lean_object* v_buildDir_997_; lean_object* v_irDir_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; 
v_lib_992_ = lean_ctor_get(v_self_991_, 0);
v_pkg_993_ = lean_ctor_get(v_lib_992_, 0);
lean_inc_ref(v_pkg_993_);
v_config_994_ = lean_ctor_get(v_pkg_993_, 6);
lean_inc_ref(v_config_994_);
v_name_995_ = lean_ctor_get(v_self_991_, 1);
lean_inc(v_name_995_);
lean_dec_ref(v_self_991_);
v_dir_996_ = lean_ctor_get(v_pkg_993_, 4);
lean_inc_ref(v_dir_996_);
lean_dec_ref(v_pkg_993_);
v_buildDir_997_ = lean_ctor_get(v_config_994_, 5);
lean_inc_ref(v_buildDir_997_);
v_irDir_998_ = lean_ctor_get(v_config_994_, 9);
lean_inc_ref(v_irDir_998_);
lean_dec_ref(v_config_994_);
v___x_999_ = ((lean_object*)(l_Lake_Module_coNoExportFile___closed__0));
v___x_1000_ = l_System_FilePath_normalize(v_buildDir_997_);
v___x_1001_ = l_Lake_joinRelative(v_dir_996_, v___x_1000_);
v___x_1002_ = l_System_FilePath_normalize(v_irDir_998_);
v___x_1003_ = l_Lake_joinRelative(v___x_1001_, v___x_1002_);
v___x_1004_ = l_Lean_modToFilePath(v___x_1003_, v_name_995_, v___x_999_);
lean_dec_ref(v___x_1003_);
return v___x_1004_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcFile(lean_object* v_self_1006_){
_start:
{
lean_object* v_lib_1007_; lean_object* v_pkg_1008_; lean_object* v_config_1009_; lean_object* v_name_1010_; lean_object* v_dir_1011_; lean_object* v_buildDir_1012_; lean_object* v_irDir_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; 
v_lib_1007_ = lean_ctor_get(v_self_1006_, 0);
v_pkg_1008_ = lean_ctor_get(v_lib_1007_, 0);
lean_inc_ref(v_pkg_1008_);
v_config_1009_ = lean_ctor_get(v_pkg_1008_, 6);
lean_inc_ref(v_config_1009_);
v_name_1010_ = lean_ctor_get(v_self_1006_, 1);
lean_inc(v_name_1010_);
lean_dec_ref(v_self_1006_);
v_dir_1011_ = lean_ctor_get(v_pkg_1008_, 4);
lean_inc_ref(v_dir_1011_);
lean_dec_ref(v_pkg_1008_);
v_buildDir_1012_ = lean_ctor_get(v_config_1009_, 5);
lean_inc_ref(v_buildDir_1012_);
v_irDir_1013_ = lean_ctor_get(v_config_1009_, 9);
lean_inc_ref(v_irDir_1013_);
lean_dec_ref(v_config_1009_);
v___x_1014_ = ((lean_object*)(l_Lake_Module_bcFile___closed__0));
v___x_1015_ = l_System_FilePath_normalize(v_buildDir_1012_);
v___x_1016_ = l_Lake_joinRelative(v_dir_1011_, v___x_1015_);
v___x_1017_ = l_System_FilePath_normalize(v_irDir_1013_);
v___x_1018_ = l_Lake_joinRelative(v___x_1016_, v___x_1017_);
v___x_1019_ = l_Lean_modToFilePath(v___x_1018_, v_name_1010_, v___x_1014_);
lean_dec_ref(v___x_1018_);
return v___x_1019_;
}
}
static uint8_t _init_l_Lake_Module_bcFile_x3f___closed__0(void){
_start:
{
lean_object* v___x_1020_; uint8_t v___x_1021_; 
v___x_1020_ = lean_box(0);
v___x_1021_ = lean_internal_has_llvm_backend(v___x_1020_);
return v___x_1021_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcFile_x3f(lean_object* v_self_1022_){
_start:
{
uint8_t v___x_1023_; 
v___x_1023_ = lean_uint8_once(&l_Lake_Module_bcFile_x3f___closed__0, &l_Lake_Module_bcFile_x3f___closed__0_once, _init_l_Lake_Module_bcFile_x3f___closed__0);
if (v___x_1023_ == 0)
{
lean_object* v___x_1024_; 
lean_dec_ref(v_self_1022_);
v___x_1024_ = lean_box(0);
return v___x_1024_;
}
else
{
lean_object* v_lib_1025_; lean_object* v_pkg_1026_; lean_object* v_config_1027_; lean_object* v_name_1028_; lean_object* v_dir_1029_; lean_object* v_buildDir_1030_; lean_object* v_irDir_1031_; lean_object* v___x_1032_; lean_object* v___x_1033_; lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; 
v_lib_1025_ = lean_ctor_get(v_self_1022_, 0);
v_pkg_1026_ = lean_ctor_get(v_lib_1025_, 0);
lean_inc_ref(v_pkg_1026_);
v_config_1027_ = lean_ctor_get(v_pkg_1026_, 6);
lean_inc_ref(v_config_1027_);
v_name_1028_ = lean_ctor_get(v_self_1022_, 1);
lean_inc(v_name_1028_);
lean_dec_ref(v_self_1022_);
v_dir_1029_ = lean_ctor_get(v_pkg_1026_, 4);
lean_inc_ref(v_dir_1029_);
lean_dec_ref(v_pkg_1026_);
v_buildDir_1030_ = lean_ctor_get(v_config_1027_, 5);
lean_inc_ref(v_buildDir_1030_);
v_irDir_1031_ = lean_ctor_get(v_config_1027_, 9);
lean_inc_ref(v_irDir_1031_);
lean_dec_ref(v_config_1027_);
v___x_1032_ = ((lean_object*)(l_Lake_Module_bcFile___closed__0));
v___x_1033_ = l_System_FilePath_normalize(v_buildDir_1030_);
v___x_1034_ = l_Lake_joinRelative(v_dir_1029_, v___x_1033_);
v___x_1035_ = l_System_FilePath_normalize(v_irDir_1031_);
v___x_1036_ = l_Lake_joinRelative(v___x_1034_, v___x_1035_);
v___x_1037_ = l_Lean_modToFilePath(v___x_1036_, v_name_1028_, v___x_1032_);
lean_dec_ref(v___x_1036_);
v___x_1038_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1037_);
return v___x_1038_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_bcoFile(lean_object* v_self_1040_){
_start:
{
lean_object* v_lib_1041_; lean_object* v_pkg_1042_; lean_object* v_config_1043_; lean_object* v_name_1044_; lean_object* v_dir_1045_; lean_object* v_buildDir_1046_; lean_object* v_irDir_1047_; lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v_lib_1041_ = lean_ctor_get(v_self_1040_, 0);
v_pkg_1042_ = lean_ctor_get(v_lib_1041_, 0);
lean_inc_ref(v_pkg_1042_);
v_config_1043_ = lean_ctor_get(v_pkg_1042_, 6);
lean_inc_ref(v_config_1043_);
v_name_1044_ = lean_ctor_get(v_self_1040_, 1);
lean_inc(v_name_1044_);
lean_dec_ref(v_self_1040_);
v_dir_1045_ = lean_ctor_get(v_pkg_1042_, 4);
lean_inc_ref(v_dir_1045_);
lean_dec_ref(v_pkg_1042_);
v_buildDir_1046_ = lean_ctor_get(v_config_1043_, 5);
lean_inc_ref(v_buildDir_1046_);
v_irDir_1047_ = lean_ctor_get(v_config_1043_, 9);
lean_inc_ref(v_irDir_1047_);
lean_dec_ref(v_config_1043_);
v___x_1048_ = ((lean_object*)(l_Lake_Module_bcoFile___closed__0));
v___x_1049_ = l_System_FilePath_normalize(v_buildDir_1046_);
v___x_1050_ = l_Lake_joinRelative(v_dir_1045_, v___x_1049_);
v___x_1051_ = l_System_FilePath_normalize(v_irDir_1047_);
v___x_1052_ = l_Lake_joinRelative(v___x_1050_, v___x_1051_);
v___x_1053_ = l_Lean_modToFilePath(v___x_1052_, v_name_1044_, v___x_1048_);
lean_dec_ref(v___x_1052_);
return v___x_1053_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_ltarFile(lean_object* v_self_1055_){
_start:
{
lean_object* v_lib_1056_; lean_object* v_pkg_1057_; lean_object* v_config_1058_; lean_object* v_name_1059_; lean_object* v_dir_1060_; lean_object* v_buildDir_1061_; lean_object* v_irDir_1062_; lean_object* v___x_1063_; lean_object* v___x_1064_; lean_object* v___x_1065_; lean_object* v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; 
v_lib_1056_ = lean_ctor_get(v_self_1055_, 0);
v_pkg_1057_ = lean_ctor_get(v_lib_1056_, 0);
lean_inc_ref(v_pkg_1057_);
v_config_1058_ = lean_ctor_get(v_pkg_1057_, 6);
lean_inc_ref(v_config_1058_);
v_name_1059_ = lean_ctor_get(v_self_1055_, 1);
lean_inc(v_name_1059_);
lean_dec_ref(v_self_1055_);
v_dir_1060_ = lean_ctor_get(v_pkg_1057_, 4);
lean_inc_ref(v_dir_1060_);
lean_dec_ref(v_pkg_1057_);
v_buildDir_1061_ = lean_ctor_get(v_config_1058_, 5);
lean_inc_ref(v_buildDir_1061_);
v_irDir_1062_ = lean_ctor_get(v_config_1058_, 9);
lean_inc_ref(v_irDir_1062_);
lean_dec_ref(v_config_1058_);
v___x_1063_ = ((lean_object*)(l_Lake_Module_ltarFile___closed__0));
v___x_1064_ = l_System_FilePath_normalize(v_buildDir_1061_);
v___x_1065_ = l_Lake_joinRelative(v_dir_1060_, v___x_1064_);
v___x_1066_ = l_System_FilePath_normalize(v_irDir_1062_);
v___x_1067_ = l_Lake_joinRelative(v___x_1065_, v___x_1066_);
v___x_1068_ = l_Lean_modToFilePath(v___x_1067_, v_name_1059_, v___x_1063_);
lean_dec_ref(v___x_1067_);
return v___x_1068_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibName(lean_object* v_self_1071_){
_start:
{
lean_object* v_lib_1072_; lean_object* v_name_1073_; lean_object* v_pkg_1074_; lean_object* v___x_1075_; lean_object* v___x_1076_; 
v_lib_1072_ = lean_ctor_get(v_self_1071_, 0);
lean_inc_ref(v_lib_1072_);
v_name_1073_ = lean_ctor_get(v_self_1071_, 1);
lean_inc(v_name_1073_);
lean_dec_ref(v_self_1071_);
v_pkg_1074_ = lean_ctor_get(v_lib_1072_, 0);
lean_inc_ref(v_pkg_1074_);
lean_dec_ref(v_lib_1072_);
v___x_1075_ = l_Lake_Package_id_x3f(v_pkg_1074_);
v___x_1076_ = l_Lean_mkModuleInitializationStem(v_name_1073_, v___x_1075_);
lean_dec(v___x_1075_);
lean_dec(v_name_1073_);
return v___x_1076_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibFile(lean_object* v_self_1078_){
_start:
{
lean_object* v_lib_1079_; lean_object* v_pkg_1080_; lean_object* v_config_1081_; lean_object* v_name_1082_; lean_object* v_dir_1083_; lean_object* v_buildDir_1084_; lean_object* v_leanLibDir_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; lean_object* v___x_1091_; lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; 
v_lib_1079_ = lean_ctor_get(v_self_1078_, 0);
v_pkg_1080_ = lean_ctor_get(v_lib_1079_, 0);
lean_inc_ref(v_pkg_1080_);
v_config_1081_ = lean_ctor_get(v_pkg_1080_, 6);
v_name_1082_ = lean_ctor_get(v_self_1078_, 1);
lean_inc(v_name_1082_);
lean_dec_ref(v_self_1078_);
v_dir_1083_ = lean_ctor_get(v_pkg_1080_, 4);
v_buildDir_1084_ = lean_ctor_get(v_config_1081_, 5);
v_leanLibDir_1085_ = lean_ctor_get(v_config_1081_, 6);
lean_inc_ref(v_buildDir_1084_);
v___x_1086_ = l_System_FilePath_normalize(v_buildDir_1084_);
lean_inc_ref(v_dir_1083_);
v___x_1087_ = l_Lake_joinRelative(v_dir_1083_, v___x_1086_);
lean_inc_ref(v_leanLibDir_1085_);
v___x_1088_ = l_System_FilePath_normalize(v_leanLibDir_1085_);
v___x_1089_ = l_Lake_joinRelative(v___x_1087_, v___x_1088_);
v___x_1090_ = l_Lake_Package_id_x3f(v_pkg_1080_);
v___x_1091_ = l_Lean_mkModuleInitializationStem(v_name_1082_, v___x_1090_);
lean_dec(v___x_1090_);
lean_dec(v_name_1082_);
v___x_1092_ = ((lean_object*)(l_Lake_Module_dynlibFile___closed__0));
v___x_1093_ = lean_string_append(v___x_1091_, v___x_1092_);
v___x_1094_ = l_Lake_sharedLibExt;
v___x_1095_ = lean_string_append(v___x_1093_, v___x_1094_);
v___x_1096_ = l_Lake_joinRelative(v___x_1089_, v___x_1095_);
return v___x_1096_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions(lean_object* v_self_1097_){
_start:
{
lean_object* v_lib_1098_; lean_object* v_pkg_1099_; lean_object* v_config_1100_; lean_object* v_toLeanConfig_1101_; lean_object* v_config_1102_; lean_object* v_toLeanConfig_1103_; uint8_t v_buildType_1104_; lean_object* v_leanOptions_1105_; lean_object* v_moreServerOptions_1106_; uint8_t v_buildType_1107_; lean_object* v_leanOptions_1108_; lean_object* v_moreServerOptions_1109_; lean_object* v___x_1110_; uint8_t v___y_1112_; uint8_t v___x_1120_; 
v_lib_1098_ = lean_ctor_get(v_self_1097_, 0);
v_pkg_1099_ = lean_ctor_get(v_lib_1098_, 0);
v_config_1100_ = lean_ctor_get(v_pkg_1099_, 6);
v_toLeanConfig_1101_ = lean_ctor_get(v_config_1100_, 1);
v_config_1102_ = lean_ctor_get(v_lib_1098_, 2);
v_toLeanConfig_1103_ = lean_ctor_get(v_config_1102_, 0);
v_buildType_1104_ = lean_ctor_get_uint8(v_toLeanConfig_1101_, sizeof(void*)*13);
v_leanOptions_1105_ = lean_ctor_get(v_toLeanConfig_1101_, 0);
v_moreServerOptions_1106_ = lean_ctor_get(v_toLeanConfig_1101_, 4);
v_buildType_1107_ = lean_ctor_get_uint8(v_toLeanConfig_1103_, sizeof(void*)*13);
v_leanOptions_1108_ = lean_ctor_get(v_toLeanConfig_1103_, 0);
v_moreServerOptions_1109_ = lean_ctor_get(v_toLeanConfig_1103_, 4);
v___x_1110_ = lean_box(1);
v___x_1120_ = l_Lake_instOrdBuildType_ord(v_buildType_1104_, v_buildType_1107_);
if (v___x_1120_ == 2)
{
v___y_1112_ = v_buildType_1107_;
goto v___jp_1111_;
}
else
{
v___y_1112_ = v_buildType_1104_;
goto v___jp_1111_;
}
v___jp_1111_:
{
lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___x_1116_; lean_object* v___x_1117_; lean_object* v___x_1118_; lean_object* v___x_1119_; 
v___x_1113_ = l_Lake_BuildType_leanOptions(v___y_1112_);
v___x_1114_ = l_Lean_LeanOptions_append(v___x_1110_, v___x_1113_);
v___x_1115_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1105_);
v___x_1116_ = l_Lean_LeanOptions_appendArray(v___x_1115_, v_moreServerOptions_1106_);
v___x_1117_ = l_Lean_LeanOptions_append(v___x_1114_, v___x_1116_);
v___x_1118_ = l_Lean_LeanOptions_appendArray(v___x_1117_, v_leanOptions_1108_);
v___x_1119_ = l_Lean_LeanOptions_appendArray(v___x_1118_, v_moreServerOptions_1109_);
return v___x_1119_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_serverOptions___boxed(lean_object* v_self_1121_){
_start:
{
lean_object* v_res_1122_; 
v_res_1122_ = l_Lake_Module_serverOptions(v_self_1121_);
lean_dec_ref(v_self_1121_);
return v_res_1122_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_buildType(lean_object* v_self_1123_){
_start:
{
lean_object* v_lib_1124_; lean_object* v_pkg_1125_; lean_object* v_config_1126_; lean_object* v_toLeanConfig_1127_; lean_object* v_config_1128_; lean_object* v_toLeanConfig_1129_; uint8_t v_buildType_1130_; uint8_t v_buildType_1131_; uint8_t v___x_1132_; 
v_lib_1124_ = lean_ctor_get(v_self_1123_, 0);
v_pkg_1125_ = lean_ctor_get(v_lib_1124_, 0);
v_config_1126_ = lean_ctor_get(v_pkg_1125_, 6);
v_toLeanConfig_1127_ = lean_ctor_get(v_config_1126_, 1);
v_config_1128_ = lean_ctor_get(v_lib_1124_, 2);
v_toLeanConfig_1129_ = lean_ctor_get(v_config_1128_, 0);
v_buildType_1130_ = lean_ctor_get_uint8(v_toLeanConfig_1127_, sizeof(void*)*13);
v_buildType_1131_ = lean_ctor_get_uint8(v_toLeanConfig_1129_, sizeof(void*)*13);
v___x_1132_ = l_Lake_instOrdBuildType_ord(v_buildType_1130_, v_buildType_1131_);
if (v___x_1132_ == 2)
{
return v_buildType_1131_;
}
else
{
return v_buildType_1130_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_buildType___boxed(lean_object* v_self_1133_){
_start:
{
uint8_t v_res_1134_; lean_object* v_r_1135_; 
v_res_1134_ = l_Lake_Module_buildType(v_self_1133_);
lean_dec_ref(v_self_1133_);
v_r_1135_ = lean_box(v_res_1134_);
return v_r_1135_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_backend(lean_object* v_self_1136_){
_start:
{
lean_object* v_lib_1137_; lean_object* v_config_1138_; lean_object* v_toLeanConfig_1139_; lean_object* v_pkg_1140_; lean_object* v_config_1141_; lean_object* v_toLeanConfig_1142_; uint8_t v_backend_1143_; uint8_t v_backend_1144_; uint8_t v___x_1145_; 
v_lib_1137_ = lean_ctor_get(v_self_1136_, 0);
v_config_1138_ = lean_ctor_get(v_lib_1137_, 2);
v_toLeanConfig_1139_ = lean_ctor_get(v_config_1138_, 0);
v_pkg_1140_ = lean_ctor_get(v_lib_1137_, 0);
v_config_1141_ = lean_ctor_get(v_pkg_1140_, 6);
v_toLeanConfig_1142_ = lean_ctor_get(v_config_1141_, 1);
v_backend_1143_ = lean_ctor_get_uint8(v_toLeanConfig_1139_, sizeof(void*)*13 + 1);
v_backend_1144_ = lean_ctor_get_uint8(v_toLeanConfig_1142_, sizeof(void*)*13 + 1);
v___x_1145_ = l_Lake_Backend_orPreferLeft(v_backend_1143_, v_backend_1144_);
return v___x_1145_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_backend___boxed(lean_object* v_self_1146_){
_start:
{
uint8_t v_res_1147_; lean_object* v_r_1148_; 
v_res_1147_ = l_Lake_Module_backend(v_self_1146_);
lean_dec_ref(v_self_1146_);
v_r_1148_ = lean_box(v_res_1147_);
return v_r_1148_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_allowImportAll(lean_object* v_self_1149_){
_start:
{
lean_object* v_lib_1150_; lean_object* v_config_1151_; uint8_t v_allowImportAll_1152_; 
v_lib_1150_ = lean_ctor_get(v_self_1149_, 0);
v_config_1151_ = lean_ctor_get(v_lib_1150_, 2);
v_allowImportAll_1152_ = lean_ctor_get_uint8(v_config_1151_, sizeof(void*)*9 + 3);
if (v_allowImportAll_1152_ == 0)
{
lean_object* v_pkg_1153_; lean_object* v_config_1154_; uint8_t v_allowImportAll_1155_; 
v_pkg_1153_ = lean_ctor_get(v_lib_1150_, 0);
v_config_1154_ = lean_ctor_get(v_pkg_1153_, 6);
v_allowImportAll_1155_ = lean_ctor_get_uint8(v_config_1154_, sizeof(void*)*29 + 5);
return v_allowImportAll_1155_;
}
else
{
return v_allowImportAll_1152_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_allowImportAll___boxed(lean_object* v_self_1156_){
_start:
{
uint8_t v_res_1157_; lean_object* v_r_1158_; 
v_res_1157_ = l_Lake_Module_allowImportAll(v_self_1156_);
lean_dec_ref(v_self_1156_);
v_r_1158_ = lean_box(v_res_1157_);
return v_r_1158_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_requiresModuleSystem(lean_object* v_self_1159_){
_start:
{
lean_object* v_lib_1160_; lean_object* v_config_1161_; lean_object* v_toLeanConfig_1162_; uint8_t v_requiresModuleSystem_1163_; 
v_lib_1160_ = lean_ctor_get(v_self_1159_, 0);
v_config_1161_ = lean_ctor_get(v_lib_1160_, 2);
v_toLeanConfig_1162_ = lean_ctor_get(v_config_1161_, 0);
v_requiresModuleSystem_1163_ = lean_ctor_get_uint8(v_toLeanConfig_1162_, sizeof(void*)*13 + 3);
if (v_requiresModuleSystem_1163_ == 0)
{
lean_object* v_pkg_1164_; lean_object* v_config_1165_; lean_object* v_toLeanConfig_1166_; uint8_t v_requiresModuleSystem_1167_; 
v_pkg_1164_ = lean_ctor_get(v_lib_1160_, 0);
v_config_1165_ = lean_ctor_get(v_pkg_1164_, 6);
v_toLeanConfig_1166_ = lean_ctor_get(v_config_1165_, 1);
v_requiresModuleSystem_1167_ = lean_ctor_get_uint8(v_toLeanConfig_1166_, sizeof(void*)*13 + 3);
return v_requiresModuleSystem_1167_;
}
else
{
return v_requiresModuleSystem_1163_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_requiresModuleSystem___boxed(lean_object* v_self_1168_){
_start:
{
uint8_t v_res_1169_; lean_object* v_r_1170_; 
v_res_1169_ = l_Lake_Module_requiresModuleSystem(v_self_1168_);
lean_dec_ref(v_self_1168_);
v_r_1170_ = lean_box(v_res_1169_);
return v_r_1170_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_allowNonModules(lean_object* v_self_1171_){
_start:
{
lean_object* v_lib_1172_; lean_object* v_config_1173_; lean_object* v_toLeanConfig_1174_; uint8_t v_allowNonModules_1175_; 
v_lib_1172_ = lean_ctor_get(v_self_1171_, 0);
v_config_1173_ = lean_ctor_get(v_lib_1172_, 2);
v_toLeanConfig_1174_ = lean_ctor_get(v_config_1173_, 0);
v_allowNonModules_1175_ = lean_ctor_get_uint8(v_toLeanConfig_1174_, sizeof(void*)*13 + 4);
if (v_allowNonModules_1175_ == 0)
{
lean_object* v_pkg_1176_; lean_object* v_config_1177_; lean_object* v_toLeanConfig_1178_; uint8_t v_allowNonModules_1179_; 
v_pkg_1176_ = lean_ctor_get(v_lib_1172_, 0);
v_config_1177_ = lean_ctor_get(v_pkg_1176_, 6);
v_toLeanConfig_1178_ = lean_ctor_get(v_config_1177_, 1);
v_allowNonModules_1179_ = lean_ctor_get_uint8(v_toLeanConfig_1178_, sizeof(void*)*13 + 4);
return v_allowNonModules_1179_;
}
else
{
return v_allowNonModules_1175_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_allowNonModules___boxed(lean_object* v_self_1180_){
_start:
{
uint8_t v_res_1181_; lean_object* v_r_1182_; 
v_res_1181_ = l_Lake_Module_allowNonModules(v_self_1180_);
lean_dec_ref(v_self_1180_);
v_r_1182_ = lean_box(v_res_1181_);
return v_r_1182_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_dynlibs(lean_object* v_self_1183_){
_start:
{
lean_object* v_lib_1184_; lean_object* v_pkg_1185_; lean_object* v_config_1186_; lean_object* v_toLeanConfig_1187_; lean_object* v_config_1188_; lean_object* v_toLeanConfig_1189_; lean_object* v_dynlibs_1190_; lean_object* v_dynlibs_1191_; lean_object* v___x_1192_; 
v_lib_1184_ = lean_ctor_get(v_self_1183_, 0);
lean_inc_ref(v_lib_1184_);
lean_dec_ref(v_self_1183_);
v_pkg_1185_ = lean_ctor_get(v_lib_1184_, 0);
v_config_1186_ = lean_ctor_get(v_pkg_1185_, 6);
v_toLeanConfig_1187_ = lean_ctor_get(v_config_1186_, 1);
lean_inc_ref(v_toLeanConfig_1187_);
v_config_1188_ = lean_ctor_get(v_lib_1184_, 2);
lean_inc(v_config_1188_);
lean_dec_ref(v_lib_1184_);
v_toLeanConfig_1189_ = lean_ctor_get(v_config_1188_, 0);
lean_inc_ref(v_toLeanConfig_1189_);
lean_dec(v_config_1188_);
v_dynlibs_1190_ = lean_ctor_get(v_toLeanConfig_1187_, 11);
lean_inc_ref(v_dynlibs_1190_);
lean_dec_ref(v_toLeanConfig_1187_);
v_dynlibs_1191_ = lean_ctor_get(v_toLeanConfig_1189_, 11);
lean_inc_ref(v_dynlibs_1191_);
lean_dec_ref(v_toLeanConfig_1189_);
v___x_1192_ = l_Array_append___redArg(v_dynlibs_1190_, v_dynlibs_1191_);
lean_dec_ref(v_dynlibs_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_plugins(lean_object* v_self_1193_){
_start:
{
lean_object* v_lib_1194_; lean_object* v_pkg_1195_; lean_object* v_config_1196_; lean_object* v_toLeanConfig_1197_; lean_object* v_config_1198_; lean_object* v_toLeanConfig_1199_; lean_object* v_plugins_1200_; lean_object* v_plugins_1201_; lean_object* v___x_1202_; 
v_lib_1194_ = lean_ctor_get(v_self_1193_, 0);
lean_inc_ref(v_lib_1194_);
lean_dec_ref(v_self_1193_);
v_pkg_1195_ = lean_ctor_get(v_lib_1194_, 0);
v_config_1196_ = lean_ctor_get(v_pkg_1195_, 6);
v_toLeanConfig_1197_ = lean_ctor_get(v_config_1196_, 1);
lean_inc_ref(v_toLeanConfig_1197_);
v_config_1198_ = lean_ctor_get(v_lib_1194_, 2);
lean_inc(v_config_1198_);
lean_dec_ref(v_lib_1194_);
v_toLeanConfig_1199_ = lean_ctor_get(v_config_1198_, 0);
lean_inc_ref(v_toLeanConfig_1199_);
lean_dec(v_config_1198_);
v_plugins_1200_ = lean_ctor_get(v_toLeanConfig_1197_, 12);
lean_inc_ref(v_plugins_1200_);
lean_dec_ref(v_toLeanConfig_1197_);
v_plugins_1201_ = lean_ctor_get(v_toLeanConfig_1199_, 12);
lean_inc_ref(v_plugins_1201_);
lean_dec_ref(v_toLeanConfig_1199_);
v___x_1202_ = l_Array_append___redArg(v_plugins_1200_, v_plugins_1201_);
lean_dec_ref(v_plugins_1201_);
return v___x_1202_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions(lean_object* v_self_1203_){
_start:
{
lean_object* v_lib_1204_; lean_object* v_pkg_1205_; lean_object* v_config_1206_; lean_object* v_toLeanConfig_1207_; lean_object* v_config_1208_; lean_object* v_toLeanConfig_1209_; uint8_t v_buildType_1210_; lean_object* v_leanOptions_1211_; uint8_t v_buildType_1212_; lean_object* v_leanOptions_1213_; uint8_t v___y_1215_; uint8_t v___x_1220_; 
v_lib_1204_ = lean_ctor_get(v_self_1203_, 0);
v_pkg_1205_ = lean_ctor_get(v_lib_1204_, 0);
v_config_1206_ = lean_ctor_get(v_pkg_1205_, 6);
v_toLeanConfig_1207_ = lean_ctor_get(v_config_1206_, 1);
v_config_1208_ = lean_ctor_get(v_lib_1204_, 2);
v_toLeanConfig_1209_ = lean_ctor_get(v_config_1208_, 0);
v_buildType_1210_ = lean_ctor_get_uint8(v_toLeanConfig_1207_, sizeof(void*)*13);
v_leanOptions_1211_ = lean_ctor_get(v_toLeanConfig_1207_, 0);
v_buildType_1212_ = lean_ctor_get_uint8(v_toLeanConfig_1209_, sizeof(void*)*13);
v_leanOptions_1213_ = lean_ctor_get(v_toLeanConfig_1209_, 0);
v___x_1220_ = l_Lake_instOrdBuildType_ord(v_buildType_1210_, v_buildType_1212_);
if (v___x_1220_ == 2)
{
v___y_1215_ = v_buildType_1212_;
goto v___jp_1214_;
}
else
{
v___y_1215_ = v_buildType_1210_;
goto v___jp_1214_;
}
v___jp_1214_:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; 
v___x_1216_ = l_Lake_BuildType_leanOptions(v___y_1215_);
v___x_1217_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1211_);
v___x_1218_ = l_Lean_LeanOptions_append(v___x_1216_, v___x_1217_);
v___x_1219_ = l_Lean_LeanOptions_appendArray(v___x_1218_, v_leanOptions_1213_);
return v___x_1219_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanOptions___boxed(lean_object* v_self_1221_){
_start:
{
lean_object* v_res_1222_; 
v_res_1222_ = l_Lake_Module_leanOptions(v_self_1221_);
lean_dec_ref(v_self_1221_);
return v_res_1222_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_postponeCompile(lean_object* v_self_1223_){
_start:
{
lean_object* v___x_1224_; lean_object* v_lib_1225_; lean_object* v_pkg_1226_; lean_object* v_config_1227_; lean_object* v_toLeanConfig_1228_; lean_object* v_config_1229_; lean_object* v_toLeanConfig_1230_; uint8_t v_buildType_1231_; lean_object* v_leanOptions_1232_; uint8_t v_buildType_1233_; lean_object* v_leanOptions_1234_; uint8_t v___y_1236_; uint8_t v___x_1245_; 
v___x_1224_ = l_Lean_KVMap_instValueBool;
v_lib_1225_ = lean_ctor_get(v_self_1223_, 0);
v_pkg_1226_ = lean_ctor_get(v_lib_1225_, 0);
v_config_1227_ = lean_ctor_get(v_pkg_1226_, 6);
v_toLeanConfig_1228_ = lean_ctor_get(v_config_1227_, 1);
v_config_1229_ = lean_ctor_get(v_lib_1225_, 2);
v_toLeanConfig_1230_ = lean_ctor_get(v_config_1229_, 0);
v_buildType_1231_ = lean_ctor_get_uint8(v_toLeanConfig_1228_, sizeof(void*)*13);
v_leanOptions_1232_ = lean_ctor_get(v_toLeanConfig_1228_, 0);
v_buildType_1233_ = lean_ctor_get_uint8(v_toLeanConfig_1230_, sizeof(void*)*13);
v_leanOptions_1234_ = lean_ctor_get(v_toLeanConfig_1230_, 0);
v___x_1245_ = l_Lake_instOrdBuildType_ord(v_buildType_1231_, v_buildType_1233_);
if (v___x_1245_ == 2)
{
v___y_1236_ = v_buildType_1233_;
goto v___jp_1235_;
}
else
{
v___y_1236_ = v_buildType_1231_;
goto v___jp_1235_;
}
v___jp_1235_:
{
lean_object* v___x_1237_; lean_object* v___x_1238_; lean_object* v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; uint8_t v___x_1244_; 
v___x_1237_ = l_Lake_BuildType_leanOptions(v___y_1236_);
v___x_1238_ = l_Lean_LeanOptions_ofArray(v_leanOptions_1232_);
v___x_1239_ = l_Lean_LeanOptions_append(v___x_1237_, v___x_1238_);
v___x_1240_ = l_Lean_LeanOptions_appendArray(v___x_1239_, v_leanOptions_1234_);
v___x_1241_ = l_Lean_LeanOptions_toOptions(v___x_1240_);
v___x_1242_ = l_Lean_Compiler_compiler_postponeCompile;
v___x_1243_ = l_Lean_Option_get___redArg(v___x_1224_, v___x_1241_, v___x_1242_);
lean_dec_ref(v___x_1241_);
v___x_1244_ = lean_unbox(v___x_1243_);
lean_dec(v___x_1243_);
return v___x_1244_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_postponeCompile___boxed(lean_object* v_self_1246_){
_start:
{
uint8_t v_res_1247_; lean_object* v_r_1248_; 
v_res_1247_ = l_Lake_Module_postponeCompile(v_self_1246_);
lean_dec_ref(v_self_1246_);
v_r_1248_ = lean_box(v_res_1247_);
return v_r_1248_;
}
}
static lean_object* _init_l_Lake_Module_leanArgs___closed__0(void){
_start:
{
lean_object* v___x_1249_; 
v___x_1249_ = l_Lake_BuildType_leanArgs___redArg();
return v___x_1249_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs(lean_object* v_self_1250_){
_start:
{
lean_object* v_lib_1251_; lean_object* v_pkg_1252_; lean_object* v_config_1253_; lean_object* v_toLeanConfig_1254_; lean_object* v_config_1255_; lean_object* v_toLeanConfig_1256_; lean_object* v_moreLeanArgs_1257_; lean_object* v_moreLeanArgs_1258_; lean_object* v___x_1259_; lean_object* v___x_1260_; lean_object* v___x_1261_; 
v_lib_1251_ = lean_ctor_get(v_self_1250_, 0);
v_pkg_1252_ = lean_ctor_get(v_lib_1251_, 0);
v_config_1253_ = lean_ctor_get(v_pkg_1252_, 6);
v_toLeanConfig_1254_ = lean_ctor_get(v_config_1253_, 1);
v_config_1255_ = lean_ctor_get(v_lib_1251_, 2);
v_toLeanConfig_1256_ = lean_ctor_get(v_config_1255_, 0);
v_moreLeanArgs_1257_ = lean_ctor_get(v_toLeanConfig_1254_, 1);
v_moreLeanArgs_1258_ = lean_ctor_get(v_toLeanConfig_1256_, 1);
v___x_1259_ = lean_obj_once(&l_Lake_Module_leanArgs___closed__0, &l_Lake_Module_leanArgs___closed__0_once, _init_l_Lake_Module_leanArgs___closed__0);
v___x_1260_ = l_Array_append___redArg(v___x_1259_, v_moreLeanArgs_1257_);
v___x_1261_ = l_Array_append___redArg(v___x_1260_, v_moreLeanArgs_1258_);
return v___x_1261_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanArgs___boxed(lean_object* v_self_1262_){
_start:
{
lean_object* v_res_1263_; 
v_res_1263_ = l_Lake_Module_leanArgs(v_self_1262_);
lean_dec_ref(v_self_1262_);
return v_res_1263_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLeanArgs(lean_object* v_self_1264_){
_start:
{
lean_object* v_lib_1265_; lean_object* v_pkg_1266_; lean_object* v_config_1267_; lean_object* v_toLeanConfig_1268_; lean_object* v_config_1269_; lean_object* v_toLeanConfig_1270_; lean_object* v_weakLeanArgs_1271_; lean_object* v_weakLeanArgs_1272_; lean_object* v___x_1273_; 
v_lib_1265_ = lean_ctor_get(v_self_1264_, 0);
lean_inc_ref(v_lib_1265_);
lean_dec_ref(v_self_1264_);
v_pkg_1266_ = lean_ctor_get(v_lib_1265_, 0);
v_config_1267_ = lean_ctor_get(v_pkg_1266_, 6);
v_toLeanConfig_1268_ = lean_ctor_get(v_config_1267_, 1);
lean_inc_ref(v_toLeanConfig_1268_);
v_config_1269_ = lean_ctor_get(v_lib_1265_, 2);
lean_inc(v_config_1269_);
lean_dec_ref(v_lib_1265_);
v_toLeanConfig_1270_ = lean_ctor_get(v_config_1269_, 0);
lean_inc_ref(v_toLeanConfig_1270_);
lean_dec(v_config_1269_);
v_weakLeanArgs_1271_ = lean_ctor_get(v_toLeanConfig_1268_, 2);
lean_inc_ref(v_weakLeanArgs_1271_);
lean_dec_ref(v_toLeanConfig_1268_);
v_weakLeanArgs_1272_ = lean_ctor_get(v_toLeanConfig_1270_, 2);
lean_inc_ref(v_weakLeanArgs_1272_);
lean_dec_ref(v_toLeanConfig_1270_);
v___x_1273_ = l_Array_append___redArg(v_weakLeanArgs_1271_, v_weakLeanArgs_1272_);
lean_dec_ref(v_weakLeanArgs_1272_);
return v___x_1273_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs(lean_object* v_self_1274_){
_start:
{
lean_object* v_lib_1275_; lean_object* v_pkg_1276_; lean_object* v_config_1277_; lean_object* v_toLeanConfig_1278_; lean_object* v_config_1279_; lean_object* v_toLeanConfig_1280_; uint8_t v_buildType_1281_; lean_object* v_moreLeancArgs_1282_; uint8_t v_buildType_1283_; lean_object* v_moreLeancArgs_1284_; uint8_t v___y_1286_; uint8_t v___x_1290_; 
v_lib_1275_ = lean_ctor_get(v_self_1274_, 0);
v_pkg_1276_ = lean_ctor_get(v_lib_1275_, 0);
v_config_1277_ = lean_ctor_get(v_pkg_1276_, 6);
v_toLeanConfig_1278_ = lean_ctor_get(v_config_1277_, 1);
v_config_1279_ = lean_ctor_get(v_lib_1275_, 2);
v_toLeanConfig_1280_ = lean_ctor_get(v_config_1279_, 0);
v_buildType_1281_ = lean_ctor_get_uint8(v_toLeanConfig_1278_, sizeof(void*)*13);
v_moreLeancArgs_1282_ = lean_ctor_get(v_toLeanConfig_1278_, 3);
v_buildType_1283_ = lean_ctor_get_uint8(v_toLeanConfig_1280_, sizeof(void*)*13);
v_moreLeancArgs_1284_ = lean_ctor_get(v_toLeanConfig_1280_, 3);
v___x_1290_ = l_Lake_instOrdBuildType_ord(v_buildType_1281_, v_buildType_1283_);
if (v___x_1290_ == 2)
{
v___y_1286_ = v_buildType_1283_;
goto v___jp_1285_;
}
else
{
v___y_1286_ = v_buildType_1281_;
goto v___jp_1285_;
}
v___jp_1285_:
{
lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; 
v___x_1287_ = l_Lake_BuildType_leancArgs(v___y_1286_);
v___x_1288_ = l_Array_append___redArg(v___x_1287_, v_moreLeancArgs_1282_);
v___x_1289_ = l_Array_append___redArg(v___x_1288_, v_moreLeancArgs_1284_);
return v___x_1289_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leancArgs___boxed(lean_object* v_self_1291_){
_start:
{
lean_object* v_res_1292_; 
v_res_1292_ = l_Lake_Module_leancArgs(v_self_1291_);
lean_dec_ref(v_self_1291_);
return v_res_1292_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLeancArgs(lean_object* v_self_1293_){
_start:
{
lean_object* v_lib_1294_; lean_object* v_pkg_1295_; lean_object* v_config_1296_; lean_object* v_toLeanConfig_1297_; lean_object* v_config_1298_; lean_object* v_toLeanConfig_1299_; lean_object* v_weakLeancArgs_1300_; lean_object* v_weakLeancArgs_1301_; lean_object* v___x_1302_; 
v_lib_1294_ = lean_ctor_get(v_self_1293_, 0);
lean_inc_ref(v_lib_1294_);
lean_dec_ref(v_self_1293_);
v_pkg_1295_ = lean_ctor_get(v_lib_1294_, 0);
v_config_1296_ = lean_ctor_get(v_pkg_1295_, 6);
v_toLeanConfig_1297_ = lean_ctor_get(v_config_1296_, 1);
lean_inc_ref(v_toLeanConfig_1297_);
v_config_1298_ = lean_ctor_get(v_lib_1294_, 2);
lean_inc(v_config_1298_);
lean_dec_ref(v_lib_1294_);
v_toLeanConfig_1299_ = lean_ctor_get(v_config_1298_, 0);
lean_inc_ref(v_toLeanConfig_1299_);
lean_dec(v_config_1298_);
v_weakLeancArgs_1300_ = lean_ctor_get(v_toLeanConfig_1297_, 5);
lean_inc_ref(v_weakLeancArgs_1300_);
lean_dec_ref(v_toLeanConfig_1297_);
v_weakLeancArgs_1301_ = lean_ctor_get(v_toLeanConfig_1299_, 5);
lean_inc_ref(v_weakLeancArgs_1301_);
lean_dec_ref(v_toLeanConfig_1299_);
v___x_1302_ = l_Array_append___redArg(v_weakLeancArgs_1300_, v_weakLeancArgs_1301_);
lean_dec_ref(v_weakLeancArgs_1301_);
return v___x_1302_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_linkArgs(lean_object* v_self_1303_){
_start:
{
lean_object* v_lib_1304_; lean_object* v_pkg_1305_; lean_object* v_config_1306_; lean_object* v_toLeanConfig_1307_; lean_object* v_config_1308_; lean_object* v_toLeanConfig_1309_; lean_object* v_moreLinkArgs_1310_; lean_object* v_moreLinkArgs_1311_; lean_object* v___x_1312_; 
v_lib_1304_ = lean_ctor_get(v_self_1303_, 0);
lean_inc_ref(v_lib_1304_);
lean_dec_ref(v_self_1303_);
v_pkg_1305_ = lean_ctor_get(v_lib_1304_, 0);
v_config_1306_ = lean_ctor_get(v_pkg_1305_, 6);
v_toLeanConfig_1307_ = lean_ctor_get(v_config_1306_, 1);
lean_inc_ref(v_toLeanConfig_1307_);
v_config_1308_ = lean_ctor_get(v_lib_1304_, 2);
lean_inc(v_config_1308_);
lean_dec_ref(v_lib_1304_);
v_toLeanConfig_1309_ = lean_ctor_get(v_config_1308_, 0);
lean_inc_ref(v_toLeanConfig_1309_);
lean_dec(v_config_1308_);
v_moreLinkArgs_1310_ = lean_ctor_get(v_toLeanConfig_1307_, 8);
lean_inc_ref(v_moreLinkArgs_1310_);
lean_dec_ref(v_toLeanConfig_1307_);
v_moreLinkArgs_1311_ = lean_ctor_get(v_toLeanConfig_1309_, 8);
lean_inc_ref(v_moreLinkArgs_1311_);
lean_dec_ref(v_toLeanConfig_1309_);
v___x_1312_ = l_Array_append___redArg(v_moreLinkArgs_1310_, v_moreLinkArgs_1311_);
lean_dec_ref(v_moreLinkArgs_1311_);
return v___x_1312_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_weakLinkArgs(lean_object* v_self_1313_){
_start:
{
lean_object* v_lib_1314_; lean_object* v_pkg_1315_; lean_object* v_config_1316_; lean_object* v_toLeanConfig_1317_; lean_object* v_config_1318_; lean_object* v_toLeanConfig_1319_; lean_object* v_weakLinkArgs_1320_; lean_object* v_weakLinkArgs_1321_; lean_object* v___x_1322_; 
v_lib_1314_ = lean_ctor_get(v_self_1313_, 0);
lean_inc_ref(v_lib_1314_);
lean_dec_ref(v_self_1313_);
v_pkg_1315_ = lean_ctor_get(v_lib_1314_, 0);
v_config_1316_ = lean_ctor_get(v_pkg_1315_, 6);
v_toLeanConfig_1317_ = lean_ctor_get(v_config_1316_, 1);
lean_inc_ref(v_toLeanConfig_1317_);
v_config_1318_ = lean_ctor_get(v_lib_1314_, 2);
lean_inc(v_config_1318_);
lean_dec_ref(v_lib_1314_);
v_toLeanConfig_1319_ = lean_ctor_get(v_config_1318_, 0);
lean_inc_ref(v_toLeanConfig_1319_);
lean_dec(v_config_1318_);
v_weakLinkArgs_1320_ = lean_ctor_get(v_toLeanConfig_1317_, 9);
lean_inc_ref(v_weakLinkArgs_1320_);
lean_dec_ref(v_toLeanConfig_1317_);
v_weakLinkArgs_1321_ = lean_ctor_get(v_toLeanConfig_1319_, 9);
lean_inc_ref(v_weakLinkArgs_1321_);
lean_dec_ref(v_toLeanConfig_1319_);
v___x_1322_ = l_Array_append___redArg(v_weakLinkArgs_1320_, v_weakLinkArgs_1321_);
lean_dec_ref(v_weakLinkArgs_1321_);
return v___x_1322_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_leanIncludeDir_x3f(lean_object* v_self_1324_){
_start:
{
lean_object* v_lib_1325_; lean_object* v_pkg_1326_; lean_object* v_config_1327_; uint8_t v_bootstrap_1328_; 
v_lib_1325_ = lean_ctor_get(v_self_1324_, 0);
lean_inc_ref(v_lib_1325_);
lean_dec_ref(v_self_1324_);
v_pkg_1326_ = lean_ctor_get(v_lib_1325_, 0);
lean_inc_ref(v_pkg_1326_);
lean_dec_ref(v_lib_1325_);
v_config_1327_ = lean_ctor_get(v_pkg_1326_, 6);
lean_inc_ref(v_config_1327_);
v_bootstrap_1328_ = lean_ctor_get_uint8(v_config_1327_, sizeof(void*)*29);
if (v_bootstrap_1328_ == 0)
{
lean_object* v___x_1329_; 
lean_dec_ref(v_config_1327_);
lean_dec_ref(v_pkg_1326_);
v___x_1329_ = lean_box(0);
return v___x_1329_;
}
else
{
lean_object* v_dir_1330_; lean_object* v_buildDir_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v___x_1335_; lean_object* v___x_1336_; 
v_dir_1330_ = lean_ctor_get(v_pkg_1326_, 4);
lean_inc_ref(v_dir_1330_);
lean_dec_ref(v_pkg_1326_);
v_buildDir_1331_ = lean_ctor_get(v_config_1327_, 5);
lean_inc_ref(v_buildDir_1331_);
lean_dec_ref(v_config_1327_);
v___x_1332_ = l_System_FilePath_normalize(v_buildDir_1331_);
v___x_1333_ = l_Lake_joinRelative(v_dir_1330_, v___x_1332_);
v___x_1334_ = ((lean_object*)(l_Lake_Module_leanIncludeDir_x3f___closed__0));
v___x_1335_ = l_Lake_joinRelative(v___x_1333_, v___x_1334_);
v___x_1336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1336_, 0, v___x_1335_);
return v___x_1336_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent(lean_object* v_self_1337_){
_start:
{
lean_object* v_lib_1338_; lean_object* v_config_1339_; lean_object* v_toLeanConfig_1340_; lean_object* v_platformIndependent_1341_; 
v_lib_1338_ = lean_ctor_get(v_self_1337_, 0);
v_config_1339_ = lean_ctor_get(v_lib_1338_, 2);
v_toLeanConfig_1340_ = lean_ctor_get(v_config_1339_, 0);
v_platformIndependent_1341_ = lean_ctor_get(v_toLeanConfig_1340_, 10);
if (lean_obj_tag(v_platformIndependent_1341_) == 0)
{
lean_object* v_pkg_1342_; lean_object* v_config_1343_; lean_object* v_toLeanConfig_1344_; lean_object* v_platformIndependent_1345_; 
v_pkg_1342_ = lean_ctor_get(v_lib_1338_, 0);
v_config_1343_ = lean_ctor_get(v_pkg_1342_, 6);
v_toLeanConfig_1344_ = lean_ctor_get(v_config_1343_, 1);
v_platformIndependent_1345_ = lean_ctor_get(v_toLeanConfig_1344_, 10);
lean_inc(v_platformIndependent_1345_);
return v_platformIndependent_1345_;
}
else
{
lean_inc_ref(v_platformIndependent_1341_);
return v_platformIndependent_1341_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_platformIndependent___boxed(lean_object* v_self_1346_){
_start:
{
lean_object* v_res_1347_; 
v_res_1347_ = l_Lake_Module_platformIndependent(v_self_1346_);
lean_dec_ref(v_self_1346_);
return v_res_1347_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompileImports(lean_object* v_self_1348_){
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
if (v_precompileModules_1354_ == 0)
{
lean_object* v_toLeanConfig_1355_; uint8_t v_precompileImports_1356_; 
v_toLeanConfig_1355_ = lean_ctor_get(v_config_1351_, 1);
v_precompileImports_1356_ = lean_ctor_get_uint8(v_toLeanConfig_1355_, sizeof(void*)*13 + 2);
if (v_precompileImports_1356_ == 0)
{
lean_object* v_toLeanConfig_1357_; uint8_t v_precompileImports_1358_; 
v_toLeanConfig_1357_ = lean_ctor_get(v_config_1353_, 0);
v_precompileImports_1358_ = lean_ctor_get_uint8(v_toLeanConfig_1357_, sizeof(void*)*13 + 2);
return v_precompileImports_1358_;
}
else
{
return v_precompileImports_1356_;
}
}
else
{
return v_precompileModules_1354_;
}
}
else
{
return v_precompileModules_1352_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompileImports___boxed(lean_object* v_self_1359_){
_start:
{
uint8_t v_res_1360_; lean_object* v_r_1361_; 
v_res_1360_ = l_Lake_Module_shouldPrecompileImports(v_self_1359_);
lean_dec_ref(v_self_1359_);
v_r_1361_ = lean_box(v_res_1360_);
return v_r_1361_;
}
}
LEAN_EXPORT uint8_t l_Lake_Module_shouldPrecompile(lean_object* v_self_1362_){
_start:
{
lean_object* v_lib_1363_; lean_object* v_pkg_1364_; lean_object* v_config_1365_; uint8_t v_precompileModules_1366_; 
v_lib_1363_ = lean_ctor_get(v_self_1362_, 0);
v_pkg_1364_ = lean_ctor_get(v_lib_1363_, 0);
v_config_1365_ = lean_ctor_get(v_pkg_1364_, 6);
v_precompileModules_1366_ = lean_ctor_get_uint8(v_config_1365_, sizeof(void*)*29 + 1);
if (v_precompileModules_1366_ == 0)
{
lean_object* v_config_1367_; uint8_t v_precompileModules_1368_; 
v_config_1367_ = lean_ctor_get(v_lib_1363_, 2);
v_precompileModules_1368_ = lean_ctor_get_uint8(v_config_1367_, sizeof(void*)*9 + 2);
return v_precompileModules_1368_;
}
else
{
return v_precompileModules_1366_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Module_shouldPrecompile___boxed(lean_object* v_self_1369_){
_start:
{
uint8_t v_res_1370_; lean_object* v_r_1371_; 
v_res_1370_ = l_Lake_Module_shouldPrecompile(v_self_1369_);
lean_dec_ref(v_self_1369_);
v_r_1371_ = lean_box(v_res_1370_);
return v_r_1371_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets(lean_object* v_self_1372_, uint8_t v_shouldExport_1373_){
_start:
{
lean_object* v_lib_1374_; lean_object* v_config_1375_; lean_object* v_nativeFacets_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; 
v_lib_1374_ = lean_ctor_get(v_self_1372_, 0);
lean_inc_ref(v_lib_1374_);
lean_dec_ref(v_self_1372_);
v_config_1375_ = lean_ctor_get(v_lib_1374_, 2);
lean_inc(v_config_1375_);
lean_dec_ref(v_lib_1374_);
v_nativeFacets_1376_ = lean_ctor_get(v_config_1375_, 8);
lean_inc_ref(v_nativeFacets_1376_);
lean_dec(v_config_1375_);
v___x_1377_ = lean_box(v_shouldExport_1373_);
v___x_1378_ = lean_apply_1(v_nativeFacets_1376_, v___x_1377_);
return v___x_1378_;
}
}
LEAN_EXPORT lean_object* l_Lake_Module_nativeFacets___boxed(lean_object* v_self_1379_, lean_object* v_shouldExport_1380_){
_start:
{
uint8_t v_shouldExport_boxed_1381_; lean_object* v_res_1382_; 
v_shouldExport_boxed_1381_ = lean_unbox(v_shouldExport_1380_);
v_res_1382_ = l_Lake_Module_nativeFacets(v_self_1379_, v_shouldExport_boxed_1381_);
return v_res_1382_;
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
