// Lean compiler output
// Module: Lake.Build.Library
// Imports: public import Lake.Config.FacetConfig import Lake.Build.Common import Lake.Build.Targets import Lake.Build.Job.Register import Lake.Build.Target.Fetch import Lake.Build.Infos import Lake.Util.Proc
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
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lake_instDataKindFilePath;
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
lean_object* lean_string_append(lean_object*, lean_object*);
extern lean_object* l_Lake_LeanLib_modulesFacet;
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lake_compileStaticLib(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
extern uint8_t l_System_Platform_isOSX;
extern uint8_t l_System_Platform_isWindows;
lean_object* l_Lake_createParentDirs(lean_object*);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lake_proc(lean_object*, uint8_t, lean_object*, lean_object*);
lean_object* lean_io_prim_handle_mk(lean_object*, uint8_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_io_prim_handle_put_str(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lake_buildArtifactUnlessUpToDate(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_append___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Job_collectArray___redArg(lean_object*, lean_object*);
lean_object* l_Lake_Job_mapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l___private_Lake_Build_Target_Fetch_0__Lake_PartialBuildKey_fetchInCoreAux(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_PartialBuildKey_toString(lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
lean_object* l_Lake_LeanLib_libName(lean_object*);
lean_object* l_Lake_nameToStaticLib(lean_object*, uint8_t);
lean_object* l_Lake_Job_await___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_ModuleFacet_fetch___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
extern lean_object* l_Lake_instDataKindDynlib;
lean_object* l_Lake_nameToSharedLib(lean_object*, uint8_t);
uint8_t l_Lake_LeanLib_isPlugin(lean_object*);
lean_object* l_Lake_buildLeanSharedLib(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_ExternLib_dynlibFacet;
extern lean_object* l_Lake_ExternLib_keyword;
extern lean_object* l_Lean_NameSet_empty;
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
uint8_t l_Lean_NameSet_contains(lean_object*, lean_object*);
extern lean_object* l_Lake_LeanLib_sharedFacet;
lean_object* lean_mk_array(lean_object*, lean_object*);
extern lean_object* l_Lake_Module_transImportsFacet;
extern lean_object* l_Lake_Module_keyword;
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* l_Lake_Target_fetchIn___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_Module_irArtsFacet;
lean_object* l_Lake_Job_mix___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_instDataKindUnit;
lean_object* l_Lake_Job_mixArray___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_LeanLib_defaultFacet;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lake_LeanLib_getModuleArray(lean_object*);
extern lean_object* l_Lake_Module_importsFacet;
lean_object* l_Lake_Job_waitUnlessCanceled_x3f___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_Module_elabArtsFacet;
extern lean_object* l_Lake_LeanLib_elabArtsFacet;
extern lean_object* l_Lake_LeanLib_irArtsFacet;
extern lean_object* l_Lake_LeanLib_leanArtsFacet;
lean_object* l_Lake_mkRelPathString(lean_object*);
extern lean_object* l_Lake_LeanLib_staticFacet;
extern lean_object* l_Lake_LeanLib_staticExportFacet;
extern lean_object* l_Lake_Package_extraDepFacet;
extern lean_object* l_Lake_Package_keyword;
lean_object* l_Lake_Package_fetchTargetJob(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lake_LeanLib_extraDepFacet;
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
extern lean_object* l_instMonadBaseIO;
lean_object* l_Lake_EStateT_instMonad___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instMonad___redArg___lam__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_EStateT_instFunctor___redArg(lean_object*);
lean_object* l_Lake_EStateT_instPure___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ReaderT_instMonad___redArg(lean_object*);
lean_object* l_Lake_EquipT_instMonad___redArg(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = ": some modules have bad imports or could not be read"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__1 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__1;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__0_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lean_lib"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__1 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__1_value;
static const lean_ctor_object l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__1_value),LEAN_SCALAR_PTR_LITERAL(99, 123, 8, 14, 20, 41, 164, 170)}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2_value;
static const lean_closure_object l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__3 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__3_value;
static const lean_ctor_object l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 8, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2_value),((lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__3_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__4 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__4_value;
LEAN_EXPORT const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__1;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__2;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__3;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_elabArtsFacetConfig___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_elabArtsFacetConfig___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_elabArtsFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LeanLib_elabArtsFacetConfig___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_elabArtsFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_elabArtsFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_LeanLib_elabArtsFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_elabArtsFacetConfig___closed__1 = (const lean_object*)&l_Lake_LeanLib_elabArtsFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_LeanLib_elabArtsFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_elabArtsFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_LeanLib_elabArtsFacetConfig;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_irArtsFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_irArtsFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_irArtsFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_LeanLib_irArtsFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_irArtsFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanLib_irArtsFacetConfig;
LEAN_EXPORT lean_object* l_Lake_LeanLib_leanArtsFacetConfig___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_leanArtsFacetConfig___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_leanArtsFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LeanLib_leanArtsFacetConfig___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_leanArtsFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_leanArtsFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_LeanLib_leanArtsFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_leanArtsFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanLib_leanArtsFacetConfig;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "filelist"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__0_value;
static const lean_ctor_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + 8, .m_other = 0, .m_tag = 0}, .m_objs = {LEAN_SCALAR_PTR_LITERAL(1, 1, 1, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__1 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__1_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "libtool"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__2 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__2_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "-static"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__3 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__3_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "-o"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__4 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__4_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "-filelist"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__5 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__5_value;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__6;
static lean_once_cell_t l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7;
static const lean_array_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__8 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5(uint8_t, lean_object*, uint8_t, uint8_t, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "objs"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__0_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "export"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__1 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__1_value;
static const lean_array_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__2 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___boxed(lean_object**);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ":static"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__0_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = " (without exports)"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__1 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__1_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " (with exports)"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__2 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__2_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_staticFacetConfig_spec__1(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_staticFacetConfig_spec__1___boxed(lean_object*, lean_object*);
static const lean_string_object l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "type mismatch in target '"};
static const lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__0 = (const lean_object*)&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__0_value;
static const lean_string_object l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "': expected '"};
static const lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__1 = (const lean_object*)&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__1_value;
static lean_once_cell_t l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__2;
static const lean_string_object l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "', got "};
static const lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__3 = (const lean_object*)&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__3_value;
static const lean_string_object l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__4 = (const lean_object*)&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__4_value;
static const lean_string_object l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "unknown"};
static const lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__5 = (const lean_object*)&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__5_value;
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__0(uint8_t, lean_object*, lean_object*, uint8_t, uint8_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__1(uint8_t, lean_object*, uint8_t, uint8_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__4(uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__2(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticFacetConfig___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticFacetConfig___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_staticFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LeanLib_staticFacetConfig___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_staticFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_staticFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_LeanLib_staticFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_LeanLib_staticFacetConfig_spec__1___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_staticFacetConfig___closed__1 = (const lean_object*)&l_Lake_LeanLib_staticFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_LeanLib_staticFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_staticFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticFacetConfig;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticExportFacetConfig___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticExportFacetConfig___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_staticExportFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_LeanLib_staticExportFacetConfig___lam__0___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_staticExportFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_staticExportFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_LeanLib_staticExportFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_staticExportFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticExportFacetConfig;
static lean_once_cell_t l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___closed__0;
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__0 = (const lean_object*)&l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__0_value;
static lean_once_cell_t l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__1;
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__8(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_insert___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__7(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__6(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__4(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__9(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ":shared"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_sharedFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_sharedFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_sharedFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_LeanLib_sharedFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_sharedFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_sharedFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_LeanLib_sharedFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_sharedFacetConfig___closed__1 = (const lean_object*)&l_Lake_LeanLib_sharedFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_LeanLib_sharedFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_sharedFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_LeanLib_sharedFacetConfig;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__0_value;
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ":extraDep"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__1 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_extraDepFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_extraDepFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_extraDepFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_LeanLib_extraDepFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_extraDepFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanLib_extraDepFacetConfig;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "<collection>"};
static const lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___closed__0 = (const lean_object*)&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lake_LeanLib_defaultFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_LeanLib_defaultFacetConfig___closed__0 = (const lean_object*)&l_Lake_LeanLib_defaultFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_LeanLib_defaultFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_defaultFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_LeanLib_defaultFacetConfig;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__0;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__1;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__2;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__3;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__4;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__5;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__6;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__7;
static lean_once_cell_t l_Lake_LeanLib_initFacetConfigs___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_LeanLib_initFacetConfigs___closed__8;
LEAN_EXPORT lean_object* l_Lake_LeanLib_initFacetConfigs;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_initLibraryFacetConfigs;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg(lean_object* v_a_1_, lean_object* v_x_2_){
_start:
{
if (!lean_is_scalar(v_x_2_))
{
lean_object* v_key_4_; lean_object* v_tail_5_; lean_object* v_name_6_; lean_object* v_name_7_; uint8_t v___x_8_; 
v_key_4_ = lean_ctor_get(v_x_2_, 0);
v_tail_5_ = lean_ctor_get(v_x_2_, 2);
v_name_6_ = lean_ctor_get(v_key_4_, 1);
v_name_7_ = lean_ctor_get(v_a_1_, 1);
v___x_8_ = lean_name_eq(v_name_6_, v_name_7_);
if (v___x_8_ == 0)
{
v_x_2_ = v_tail_5_;
goto _start;
}
else
{
return v___x_8_;
}
}
else
{
uint8_t v___x_3_; 
v___x_3_ = 0;
return v___x_3_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg___boxed(lean_object* v_a_10_, lean_object* v_x_11_){
_start:
{
uint8_t v_res_12_; lean_object* v_r_13_; 
v_res_12_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg(v_a_10_, v_x_11_);
lean_dec(v_x_11_);
lean_dec_ref(v_a_10_);
v_r_13_ = lean_box(v_res_12_);
return v_r_13_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3_spec__5___redArg(lean_object* v_x_14_, lean_object* v_x_15_){
_start:
{
if (!lean_is_scalar(v_x_15_))
{
lean_object* v_key_16_; lean_object* v_value_17_; lean_object* v_tail_18_; lean_object* v___x_20_; uint8_t v_isShared_21_; uint8_t v_isSharedCheck_45_; 
v_key_16_ = lean_ctor_get(v_x_15_, 0);
v_value_17_ = lean_ctor_get(v_x_15_, 1);
v_tail_18_ = lean_ctor_get(v_x_15_, 2);
v_isSharedCheck_45_ = !lean_is_exclusive(v_x_15_);
if (v_isSharedCheck_45_ == 0)
{
v___x_20_ = v_x_15_;
v_isShared_21_ = v_isSharedCheck_45_;
goto v_resetjp_19_;
}
else
{
lean_inc(v_tail_18_);
lean_inc(v_value_17_);
lean_inc(v_key_16_);
lean_dec(v_x_15_);
v___x_20_ = lean_box(0);
v_isShared_21_ = v_isSharedCheck_45_;
goto v_resetjp_19_;
}
v_resetjp_19_:
{
lean_object* v_name_22_; lean_object* v___x_23_; uint64_t v___y_25_; 
v_name_22_ = lean_ctor_get(v_key_16_, 1);
v___x_23_ = lean_array_get_size(v_x_14_);
if (lean_obj_tag(v_name_22_) == 0)
{
uint64_t v___x_43_; 
v___x_43_ = 1723ULL;
v___y_25_ = v___x_43_;
goto v___jp_24_;
}
else
{
uint64_t v_hash_44_; 
v_hash_44_ = lean_ctor_get_uint64(v_name_22_, sizeof(void*)*2);
v___y_25_ = v_hash_44_;
goto v___jp_24_;
}
v___jp_24_:
{
uint64_t v___x_26_; uint64_t v___x_27_; uint64_t v_fold_28_; uint64_t v___x_29_; uint64_t v___x_30_; uint64_t v___x_31_; size_t v___x_32_; size_t v___x_33_; size_t v___x_34_; size_t v___x_35_; size_t v___x_36_; lean_object* v___x_37_; lean_object* v___x_39_; 
v___x_26_ = 32ULL;
v___x_27_ = lean_uint64_shift_right(v___y_25_, v___x_26_);
v_fold_28_ = lean_uint64_xor(v___y_25_, v___x_27_);
v___x_29_ = 16ULL;
v___x_30_ = lean_uint64_shift_right(v_fold_28_, v___x_29_);
v___x_31_ = lean_uint64_xor(v_fold_28_, v___x_30_);
v___x_32_ = lean_uint64_to_usize(v___x_31_);
v___x_33_ = lean_usize_of_nat(v___x_23_);
v___x_34_ = ((size_t)1ULL);
v___x_35_ = lean_usize_sub(v___x_33_, v___x_34_);
v___x_36_ = lean_usize_land(v___x_32_, v___x_35_);
v___x_37_ = lean_array_uget_borrowed(v_x_14_, v___x_36_);
lean_inc(v___x_37_);
if (v_isShared_21_ == 0)
{
lean_ctor_set(v___x_20_, 2, v___x_37_);
v___x_39_ = v___x_20_;
goto v_reusejp_38_;
}
else
{
lean_object* v_reuseFailAlloc_42_; 
v_reuseFailAlloc_42_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_42_, 0, v_key_16_);
lean_ctor_set(v_reuseFailAlloc_42_, 1, v_value_17_);
lean_ctor_set(v_reuseFailAlloc_42_, 2, v___x_37_);
v___x_39_ = v_reuseFailAlloc_42_;
goto v_reusejp_38_;
}
v_reusejp_38_:
{
lean_object* v___x_40_; 
v___x_40_ = lean_array_uset(v_x_14_, v___x_36_, v___x_39_);
v_x_14_ = v___x_40_;
v_x_15_ = v_tail_18_;
goto _start;
}
}
}
}
else
{
return v_x_14_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3___redArg(lean_object* v_i_46_, lean_object* v_source_47_, lean_object* v_target_48_){
_start:
{
lean_object* v___x_49_; uint8_t v___x_50_; 
v___x_49_ = lean_array_get_size(v_source_47_);
v___x_50_ = lean_nat_dec_lt(v_i_46_, v___x_49_);
if (v___x_50_ == 0)
{
lean_dec_ref(v_source_47_);
lean_dec(v_i_46_);
return v_target_48_;
}
else
{
lean_object* v_xs_51_; lean_object* v_es_52_; lean_object* v___x_53_; lean_object* v_source_54_; lean_object* v_target_55_; lean_object* v___x_56_; lean_object* v___x_57_; 
v_xs_51_ = lean_ensure_exclusive_array(v_source_47_);
v_es_52_ = lean_array_fget_borrowed(v_xs_51_, v_i_46_);
v___x_53_ = lean_box(0);
v_source_54_ = lean_array_fset_exclusive_no_dec(v_xs_51_, v_i_46_, v___x_53_);
v_target_55_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3_spec__5___redArg(v_target_48_, v_es_52_);
v___x_56_ = lean_unsigned_to_nat(1u);
v___x_57_ = lean_nat_add(v_i_46_, v___x_56_);
lean_dec(v_i_46_);
v_i_46_ = v___x_57_;
v_source_47_ = v_source_54_;
v_target_48_ = v_target_55_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2___redArg(lean_object* v_data_59_){
_start:
{
lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v_nbuckets_62_; lean_object* v___x_63_; lean_object* v___x_64_; lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_60_ = lean_array_get_size(v_data_59_);
v___x_61_ = lean_unsigned_to_nat(2u);
v_nbuckets_62_ = lean_nat_mul(v___x_60_, v___x_61_);
v___x_63_ = lean_unsigned_to_nat(0u);
v___x_64_ = lean_box(0);
v___x_65_ = lean_mk_array(v_nbuckets_62_, v___x_64_);
v___x_66_ = lean_array_propagate_mark(v_data_59_, v___x_65_);
v___x_67_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3___redArg(v___x_63_, v_data_59_, v___x_66_);
return v___x_67_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1___redArg(lean_object* v_m_68_, lean_object* v_a_69_, lean_object* v_b_70_){
_start:
{
lean_object* v_size_71_; lean_object* v_buckets_72_; lean_object* v_name_73_; lean_object* v___x_74_; uint64_t v___y_76_; 
v_size_71_ = lean_ctor_get(v_m_68_, 0);
v_buckets_72_ = lean_ctor_get(v_m_68_, 1);
v_name_73_ = lean_ctor_get(v_a_69_, 1);
v___x_74_ = lean_array_get_size(v_buckets_72_);
if (lean_obj_tag(v_name_73_) == 0)
{
uint64_t v___x_113_; 
v___x_113_ = 1723ULL;
v___y_76_ = v___x_113_;
goto v___jp_75_;
}
else
{
uint64_t v_hash_114_; 
v_hash_114_ = lean_ctor_get_uint64(v_name_73_, sizeof(void*)*2);
v___y_76_ = v_hash_114_;
goto v___jp_75_;
}
v___jp_75_:
{
uint64_t v___x_77_; uint64_t v___x_78_; uint64_t v_fold_79_; uint64_t v___x_80_; uint64_t v___x_81_; uint64_t v___x_82_; size_t v___x_83_; size_t v___x_84_; size_t v___x_85_; size_t v___x_86_; size_t v___x_87_; lean_object* v_bkt_88_; uint8_t v___x_89_; 
v___x_77_ = 32ULL;
v___x_78_ = lean_uint64_shift_right(v___y_76_, v___x_77_);
v_fold_79_ = lean_uint64_xor(v___y_76_, v___x_78_);
v___x_80_ = 16ULL;
v___x_81_ = lean_uint64_shift_right(v_fold_79_, v___x_80_);
v___x_82_ = lean_uint64_xor(v_fold_79_, v___x_81_);
v___x_83_ = lean_uint64_to_usize(v___x_82_);
v___x_84_ = lean_usize_of_nat(v___x_74_);
v___x_85_ = ((size_t)1ULL);
v___x_86_ = lean_usize_sub(v___x_84_, v___x_85_);
v___x_87_ = lean_usize_land(v___x_83_, v___x_86_);
v_bkt_88_ = lean_array_uget_borrowed(v_buckets_72_, v___x_87_);
v___x_89_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg(v_a_69_, v_bkt_88_);
if (v___x_89_ == 0)
{
lean_object* v___x_91_; uint8_t v_isShared_92_; uint8_t v_isSharedCheck_110_; 
lean_inc_ref(v_buckets_72_);
lean_inc(v_size_71_);
v_isSharedCheck_110_ = !lean_is_exclusive(v_m_68_);
if (v_isSharedCheck_110_ == 0)
{
lean_object* v_unused_111_; lean_object* v_unused_112_; 
v_unused_111_ = lean_ctor_get(v_m_68_, 1);
lean_dec(v_unused_111_);
v_unused_112_ = lean_ctor_get(v_m_68_, 0);
lean_dec(v_unused_112_);
v___x_91_ = v_m_68_;
v_isShared_92_ = v_isSharedCheck_110_;
goto v_resetjp_90_;
}
else
{
lean_dec(v_m_68_);
v___x_91_ = lean_box(0);
v_isShared_92_ = v_isSharedCheck_110_;
goto v_resetjp_90_;
}
v_resetjp_90_:
{
lean_object* v___x_93_; lean_object* v_size_x27_94_; lean_object* v___x_95_; lean_object* v_buckets_x27_96_; lean_object* v___x_97_; lean_object* v___x_98_; lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_93_ = lean_unsigned_to_nat(1u);
v_size_x27_94_ = lean_nat_add(v_size_71_, v___x_93_);
lean_dec(v_size_71_);
lean_inc(v_bkt_88_);
v___x_95_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_95_, 0, v_a_69_);
lean_ctor_set(v___x_95_, 1, v_b_70_);
lean_ctor_set(v___x_95_, 2, v_bkt_88_);
v_buckets_x27_96_ = lean_array_uset(v_buckets_72_, v___x_87_, v___x_95_);
v___x_97_ = lean_unsigned_to_nat(4u);
v___x_98_ = lean_nat_mul(v_size_x27_94_, v___x_97_);
v___x_99_ = lean_unsigned_to_nat(3u);
v___x_100_ = lean_nat_div(v___x_98_, v___x_99_);
lean_dec(v___x_98_);
v___x_101_ = lean_array_get_size(v_buckets_x27_96_);
v___x_102_ = lean_nat_dec_le(v___x_100_, v___x_101_);
lean_dec(v___x_100_);
if (v___x_102_ == 0)
{
lean_object* v_val_103_; lean_object* v___x_105_; 
v_val_103_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2___redArg(v_buckets_x27_96_);
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 1, v_val_103_);
lean_ctor_set(v___x_91_, 0, v_size_x27_94_);
v___x_105_ = v___x_91_;
goto v_reusejp_104_;
}
else
{
lean_object* v_reuseFailAlloc_106_; 
v_reuseFailAlloc_106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_106_, 0, v_size_x27_94_);
lean_ctor_set(v_reuseFailAlloc_106_, 1, v_val_103_);
v___x_105_ = v_reuseFailAlloc_106_;
goto v_reusejp_104_;
}
v_reusejp_104_:
{
return v___x_105_;
}
}
else
{
lean_object* v___x_108_; 
if (v_isShared_92_ == 0)
{
lean_ctor_set(v___x_91_, 1, v_buckets_x27_96_);
lean_ctor_set(v___x_91_, 0, v_size_x27_94_);
v___x_108_ = v___x_91_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_109_; 
v_reuseFailAlloc_109_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_109_, 0, v_size_x27_94_);
lean_ctor_set(v_reuseFailAlloc_109_, 1, v_buckets_x27_96_);
v___x_108_ = v_reuseFailAlloc_109_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
return v___x_108_;
}
}
}
}
else
{
lean_dec(v_b_70_);
lean_dec_ref(v_a_69_);
return v_m_68_;
}
}
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg(lean_object* v_m_115_, lean_object* v_a_116_){
_start:
{
lean_object* v_buckets_117_; lean_object* v_name_118_; lean_object* v___x_119_; uint64_t v___y_121_; 
v_buckets_117_ = lean_ctor_get(v_m_115_, 1);
v_name_118_ = lean_ctor_get(v_a_116_, 1);
v___x_119_ = lean_array_get_size(v_buckets_117_);
if (lean_obj_tag(v_name_118_) == 0)
{
uint64_t v___x_135_; 
v___x_135_ = 1723ULL;
v___y_121_ = v___x_135_;
goto v___jp_120_;
}
else
{
uint64_t v_hash_136_; 
v_hash_136_ = lean_ctor_get_uint64(v_name_118_, sizeof(void*)*2);
v___y_121_ = v_hash_136_;
goto v___jp_120_;
}
v___jp_120_:
{
uint64_t v___x_122_; uint64_t v___x_123_; uint64_t v_fold_124_; uint64_t v___x_125_; uint64_t v___x_126_; uint64_t v___x_127_; size_t v___x_128_; size_t v___x_129_; size_t v___x_130_; size_t v___x_131_; size_t v___x_132_; lean_object* v___x_133_; uint8_t v___x_134_; 
v___x_122_ = 32ULL;
v___x_123_ = lean_uint64_shift_right(v___y_121_, v___x_122_);
v_fold_124_ = lean_uint64_xor(v___y_121_, v___x_123_);
v___x_125_ = 16ULL;
v___x_126_ = lean_uint64_shift_right(v_fold_124_, v___x_125_);
v___x_127_ = lean_uint64_xor(v_fold_124_, v___x_126_);
v___x_128_ = lean_uint64_to_usize(v___x_127_);
v___x_129_ = lean_usize_of_nat(v___x_119_);
v___x_130_ = ((size_t)1ULL);
v___x_131_ = lean_usize_sub(v___x_129_, v___x_130_);
v___x_132_ = lean_usize_land(v___x_128_, v___x_131_);
v___x_133_ = lean_array_uget_borrowed(v_buckets_117_, v___x_132_);
v___x_134_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg(v_a_116_, v___x_133_);
return v___x_134_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg___boxed(lean_object* v_m_137_, lean_object* v_a_138_){
_start:
{
uint8_t v_res_139_; lean_object* v_r_140_; 
v_res_139_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg(v_m_137_, v_a_138_);
lean_dec_ref(v_a_138_);
lean_dec_ref(v_m_137_);
v_r_140_ = lean_box(v_res_139_);
return v_r_140_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1(void){
_start:
{
lean_object* v___x_142_; lean_object* v___x_143_; 
v___x_142_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__0));
v___x_143_ = l_Lake_BuildTrace_nil(v___x_142_);
return v___x_143_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go(lean_object* v_self_144_, lean_object* v_root_145_, lean_object* v_col_146_, uint8_t v_viaImport_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_, lean_object* v_a_151_, lean_object* v_a_152_, lean_object* v_a_153_){
_start:
{
lean_object* v_col_156_; lean_object* v___y_157_; lean_object* v_mods_159_; lean_object* v_modSet_160_; uint8_t v_hasErrors_161_; uint8_t v___x_162_; 
v_mods_159_ = lean_ctor_get(v_col_146_, 0);
v_modSet_160_ = lean_ctor_get(v_col_146_, 1);
v_hasErrors_161_ = lean_ctor_get_uint8(v_col_146_, sizeof(void*)*2);
v___x_162_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg(v_modSet_160_, v_root_145_);
if (v___x_162_ == 0)
{
lean_object* v___x_164_; uint8_t v_isShared_165_; uint8_t v_isSharedCheck_239_; 
lean_inc_ref(v_modSet_160_);
lean_inc_ref(v_mods_159_);
v_isSharedCheck_239_ = !lean_is_exclusive(v_col_146_);
if (v_isSharedCheck_239_ == 0)
{
lean_object* v_unused_240_; lean_object* v_unused_241_; 
v_unused_240_ = lean_ctor_get(v_col_146_, 1);
lean_dec(v_unused_240_);
v_unused_241_ = lean_ctor_get(v_col_146_, 0);
lean_dec(v_unused_241_);
v___x_164_ = v_col_146_;
v_isShared_165_ = v_isSharedCheck_239_;
goto v_resetjp_163_;
}
else
{
lean_dec(v_col_146_);
v___x_164_ = lean_box(0);
v_isShared_165_ = v_isSharedCheck_239_;
goto v_resetjp_163_;
}
v_resetjp_163_:
{
lean_object* v_lib_166_; lean_object* v_pkg_167_; lean_object* v_name_168_; lean_object* v_keyName_169_; uint8_t v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v_col_174_; 
v_lib_166_ = lean_ctor_get(v_root_145_, 0);
v_pkg_167_ = lean_ctor_get(v_lib_166_, 0);
v_name_168_ = lean_ctor_get(v_root_145_, 1);
v_keyName_169_ = lean_ctor_get(v_pkg_167_, 2);
v___x_170_ = 1;
v___x_171_ = lean_box(0);
lean_inc_ref(v_root_145_);
v___x_172_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1___redArg(v_modSet_160_, v_root_145_, v___x_171_);
lean_inc_ref(v___x_172_);
lean_inc_ref(v_mods_159_);
if (v_isShared_165_ == 0)
{
lean_ctor_set(v___x_164_, 1, v___x_172_);
v_col_174_ = v___x_164_;
goto v_reusejp_173_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_mods_159_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v___x_172_);
lean_ctor_set_uint8(v_reuseFailAlloc_238_, sizeof(void*)*2, v_hasErrors_161_);
v_col_174_ = v_reuseFailAlloc_238_;
goto v_reusejp_173_;
}
v_reusejp_173_:
{
lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_175_ = l_Lake_Module_importsFacet;
lean_inc(v_name_168_);
lean_inc(v_keyName_169_);
v___x_176_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_176_, 0, v_keyName_169_);
lean_ctor_set(v___x_176_, 1, v_name_168_);
v___x_177_ = l_Lake_Module_keyword;
lean_inc_ref(v_root_145_);
v___x_178_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_178_, 0, v___x_176_);
lean_ctor_set(v___x_178_, 1, v___x_177_);
lean_ctor_set(v___x_178_, 2, v_root_145_);
lean_ctor_set(v___x_178_, 3, v___x_175_);
lean_inc_ref(v_a_148_);
lean_inc_ref(v_a_152_);
lean_inc_ref(v_a_151_);
lean_inc(v_a_150_);
lean_inc(v_a_149_);
v___x_179_ = lean_apply_7(v_a_148_, v___x_178_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_a_153_, lean_box(0));
if (lean_ptr_tag(v___x_179_) == 0)
{
lean_object* v_a_180_; lean_object* v_a_181_; uint8_t v___x_182_; lean_object* v___x_183_; lean_object* v___x_184_; lean_object* v___x_185_; lean_object* v___x_186_; 
v_a_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc(v_a_180_);
v_a_181_ = lean_ctor_get(v___x_179_, 1);
lean_inc(v_a_181_);
lean_dec_ref_known(v___x_179_, 2);
v___x_182_ = 0;
v___x_183_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1);
v___x_184_ = lean_unsigned_to_nat(0u);
v___x_185_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_185_, 0, v_a_181_);
lean_ctor_set(v___x_185_, 1, v___x_183_);
lean_ctor_set(v___x_185_, 2, v___x_184_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*3, v___x_182_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*3 + 1, v___x_162_);
lean_ctor_set_uint8(v___x_185_, sizeof(void*)*3 + 2, v___x_162_);
v___x_186_ = l_Lake_Job_waitUnlessCanceled_x3f___redArg(v_a_180_, v___x_185_);
if (lean_ptr_tag(v___x_186_) == 0)
{
lean_object* v_a_187_; lean_object* v_a_188_; lean_object* v___x_190_; uint8_t v_isShared_191_; uint8_t v_isSharedCheck_218_; 
v_a_187_ = lean_ctor_get(v___x_186_, 1);
v_a_188_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_218_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_218_ == 0)
{
v___x_190_ = v___x_186_;
v_isShared_191_ = v_isSharedCheck_218_;
goto v_resetjp_189_;
}
else
{
lean_inc(v_a_187_);
lean_inc(v_a_188_);
lean_dec(v___x_186_);
v___x_190_ = lean_box(0);
v_isShared_191_ = v_isSharedCheck_218_;
goto v_resetjp_189_;
}
v_resetjp_189_:
{
lean_object* v_log_192_; lean_object* v___y_194_; 
v_log_192_ = lean_ctor_get(v_a_187_, 0);
lean_inc_ref(v_log_192_);
lean_dec(v_a_187_);
if (lean_obj_tag(v_a_188_) == 1)
{
lean_object* v_val_198_; size_t v_sz_199_; size_t v___x_200_; lean_object* v___x_201_; 
lean_del_object(v___x_190_);
lean_dec_ref(v___x_172_);
lean_dec_ref(v_mods_159_);
v_val_198_ = lean_ctor_get(v_a_188_, 0);
lean_inc(v_val_198_);
lean_dec_ref_known(v_a_188_, 1);
v_sz_199_ = lean_array_size(v_val_198_);
v___x_200_ = ((size_t)0ULL);
v___x_201_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__2(v_self_144_, v_val_198_, v_sz_199_, v___x_200_, v_col_174_, v_a_148_, v_a_149_, v_a_150_, v_a_151_, v_a_152_, v_log_192_);
lean_dec(v_val_198_);
if (lean_ptr_tag(v___x_201_) == 0)
{
lean_object* v_a_202_; lean_object* v_a_203_; lean_object* v_mods_204_; lean_object* v_modSet_205_; uint8_t v_hasErrors_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_214_; 
v_a_202_ = lean_ctor_get(v___x_201_, 0);
lean_inc(v_a_202_);
v_a_203_ = lean_ctor_get(v___x_201_, 1);
lean_inc(v_a_203_);
lean_dec_ref_known(v___x_201_, 2);
v_mods_204_ = lean_ctor_get(v_a_202_, 0);
v_modSet_205_ = lean_ctor_get(v_a_202_, 1);
v_hasErrors_206_ = lean_ctor_get_uint8(v_a_202_, sizeof(void*)*2);
v_isSharedCheck_214_ = !lean_is_exclusive(v_a_202_);
if (v_isSharedCheck_214_ == 0)
{
v___x_208_ = v_a_202_;
v_isShared_209_ = v_isSharedCheck_214_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_modSet_205_);
lean_inc(v_mods_204_);
lean_dec(v_a_202_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_214_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
lean_object* v___x_210_; lean_object* v___x_212_; 
v___x_210_ = lean_array_push(v_mods_204_, v_root_145_);
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 0, v___x_210_);
v___x_212_ = v___x_208_;
goto v_reusejp_211_;
}
else
{
lean_object* v_reuseFailAlloc_213_; 
v_reuseFailAlloc_213_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_reuseFailAlloc_213_, 0, v___x_210_);
lean_ctor_set(v_reuseFailAlloc_213_, 1, v_modSet_205_);
lean_ctor_set_uint8(v_reuseFailAlloc_213_, sizeof(void*)*2, v_hasErrors_206_);
v___x_212_ = v_reuseFailAlloc_213_;
goto v_reusejp_211_;
}
v_reusejp_211_:
{
v_col_156_ = v___x_212_;
v___y_157_ = v_a_203_;
goto v___jp_155_;
}
}
}
else
{
lean_dec_ref(v_root_145_);
return v___x_201_;
}
}
else
{
lean_dec(v_a_188_);
lean_dec_ref(v_col_174_);
lean_dec_ref(v_a_148_);
if (v_viaImport_147_ == 0)
{
lean_object* v___x_215_; lean_object* v___x_216_; 
v___x_215_ = lean_array_push(v_mods_159_, v_root_145_);
v___x_216_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_216_, 0, v___x_215_);
lean_ctor_set(v___x_216_, 1, v___x_172_);
lean_ctor_set_uint8(v___x_216_, sizeof(void*)*2, v___x_170_);
v___y_194_ = v___x_216_;
goto v___jp_193_;
}
else
{
lean_object* v___x_217_; 
lean_dec_ref(v_root_145_);
v___x_217_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_217_, 0, v_mods_159_);
lean_ctor_set(v___x_217_, 1, v___x_172_);
lean_ctor_set_uint8(v___x_217_, sizeof(void*)*2, v___x_170_);
v___y_194_ = v___x_217_;
goto v___jp_193_;
}
}
v___jp_193_:
{
lean_object* v___x_196_; 
if (v_isShared_191_ == 0)
{
lean_ctor_set(v___x_190_, 1, v_log_192_);
lean_ctor_set(v___x_190_, 0, v___y_194_);
v___x_196_ = v___x_190_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_197_; 
v_reuseFailAlloc_197_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_197_, 0, v___y_194_);
lean_ctor_set(v_reuseFailAlloc_197_, 1, v_log_192_);
v___x_196_ = v_reuseFailAlloc_197_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
return v___x_196_;
}
}
}
}
else
{
lean_object* v_a_219_; lean_object* v_a_220_; lean_object* v___x_222_; uint8_t v_isShared_223_; uint8_t v_isSharedCheck_228_; 
lean_dec_ref(v_col_174_);
lean_dec_ref(v___x_172_);
lean_dec_ref(v_mods_159_);
lean_dec_ref(v_a_148_);
lean_dec_ref(v_root_145_);
v_a_219_ = lean_ctor_get(v___x_186_, 1);
v_a_220_ = lean_ctor_get(v___x_186_, 0);
v_isSharedCheck_228_ = !lean_is_exclusive(v___x_186_);
if (v_isSharedCheck_228_ == 0)
{
v___x_222_ = v___x_186_;
v_isShared_223_ = v_isSharedCheck_228_;
goto v_resetjp_221_;
}
else
{
lean_inc(v_a_219_);
lean_inc(v_a_220_);
lean_dec(v___x_186_);
v___x_222_ = lean_box(0);
v_isShared_223_ = v_isSharedCheck_228_;
goto v_resetjp_221_;
}
v_resetjp_221_:
{
lean_object* v_log_224_; lean_object* v___x_226_; 
v_log_224_ = lean_ctor_get(v_a_219_, 0);
lean_inc_ref(v_log_224_);
lean_dec(v_a_219_);
if (v_isShared_223_ == 0)
{
lean_ctor_set(v___x_222_, 1, v_log_224_);
v___x_226_ = v___x_222_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_227_; 
v_reuseFailAlloc_227_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_227_, 0, v_a_220_);
lean_ctor_set(v_reuseFailAlloc_227_, 1, v_log_224_);
v___x_226_ = v_reuseFailAlloc_227_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
return v___x_226_;
}
}
}
}
else
{
lean_object* v_a_229_; lean_object* v_a_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_237_; 
lean_dec_ref(v_col_174_);
lean_dec_ref(v___x_172_);
lean_dec_ref(v_mods_159_);
lean_dec_ref(v_a_148_);
lean_dec_ref(v_root_145_);
v_a_229_ = lean_ctor_get(v___x_179_, 0);
v_a_230_ = lean_ctor_get(v___x_179_, 1);
v_isSharedCheck_237_ = !lean_is_exclusive(v___x_179_);
if (v_isSharedCheck_237_ == 0)
{
v___x_232_ = v___x_179_;
v_isShared_233_ = v_isSharedCheck_237_;
goto v_resetjp_231_;
}
else
{
lean_inc(v_a_230_);
lean_inc(v_a_229_);
lean_dec(v___x_179_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_237_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
lean_object* v___x_235_; 
if (v_isShared_233_ == 0)
{
v___x_235_ = v___x_232_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_236_; 
v_reuseFailAlloc_236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_236_, 0, v_a_229_);
lean_ctor_set(v_reuseFailAlloc_236_, 1, v_a_230_);
v___x_235_ = v_reuseFailAlloc_236_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
return v___x_235_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_a_148_);
lean_dec_ref(v_root_145_);
v_col_156_ = v_col_146_;
v___y_157_ = v_a_153_;
goto v___jp_155_;
}
v___jp_155_:
{
lean_object* v___x_158_; 
v___x_158_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_158_, 0, v_col_156_);
lean_ctor_set(v___x_158_, 1, v___y_157_);
return v___x_158_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__2(lean_object* v_self_242_, lean_object* v_as_243_, size_t v_sz_244_, size_t v_i_245_, lean_object* v_b_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v_a_255_; lean_object* v_a_256_; uint8_t v___x_260_; 
v___x_260_ = lean_usize_dec_lt(v_i_245_, v_sz_244_);
if (v___x_260_ == 0)
{
lean_object* v___x_261_; 
lean_dec_ref(v___y_247_);
v___x_261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_261_, 0, v_b_246_);
lean_ctor_set(v___x_261_, 1, v___y_252_);
return v___x_261_;
}
else
{
lean_object* v_a_262_; lean_object* v_lib_263_; lean_object* v_name_264_; lean_object* v_name_265_; uint8_t v___x_266_; 
v_a_262_ = lean_array_uget_borrowed(v_as_243_, v_i_245_);
v_lib_263_ = lean_ctor_get(v_a_262_, 0);
v_name_264_ = lean_ctor_get(v_lib_263_, 1);
v_name_265_ = lean_ctor_get(v_self_242_, 1);
v___x_266_ = lean_name_eq(v_name_264_, v_name_265_);
if (v___x_266_ == 0)
{
v_a_255_ = v_b_246_;
v_a_256_ = v___y_252_;
goto v___jp_254_;
}
else
{
lean_object* v___x_267_; 
lean_inc_ref(v___y_247_);
lean_inc(v_a_262_);
v___x_267_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go(v_self_242_, v_a_262_, v_b_246_, v___x_266_, v___y_247_, v___y_248_, v___y_249_, v___y_250_, v___y_251_, v___y_252_);
if (lean_ptr_tag(v___x_267_) == 0)
{
lean_object* v_a_268_; lean_object* v_a_269_; 
v_a_268_ = lean_ctor_get(v___x_267_, 0);
lean_inc(v_a_268_);
v_a_269_ = lean_ctor_get(v___x_267_, 1);
lean_inc(v_a_269_);
lean_dec_ref_known(v___x_267_, 2);
v_a_255_ = v_a_268_;
v_a_256_ = v_a_269_;
goto v___jp_254_;
}
else
{
lean_dec_ref(v___y_247_);
return v___x_267_;
}
}
}
v___jp_254_:
{
size_t v___x_257_; size_t v___x_258_; 
v___x_257_ = ((size_t)1ULL);
v___x_258_ = lean_usize_add(v_i_245_, v___x_257_);
v_i_245_ = v___x_258_;
v_b_246_ = v_a_255_;
v___y_252_ = v_a_256_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__2___boxed(lean_object* v_self_270_, lean_object* v_as_271_, lean_object* v_sz_272_, lean_object* v_i_273_, lean_object* v_b_274_, lean_object* v___y_275_, lean_object* v___y_276_, lean_object* v___y_277_, lean_object* v___y_278_, lean_object* v___y_279_, lean_object* v___y_280_, lean_object* v___y_281_){
_start:
{
size_t v_sz_boxed_282_; size_t v_i_boxed_283_; lean_object* v_res_284_; 
v_sz_boxed_282_ = lean_unbox_usize(v_sz_272_);
lean_dec(v_sz_272_);
v_i_boxed_283_ = lean_unbox_usize(v_i_273_);
lean_dec(v_i_273_);
v_res_284_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__2(v_self_270_, v_as_271_, v_sz_boxed_282_, v_i_boxed_283_, v_b_274_, v___y_275_, v___y_276_, v___y_277_, v___y_278_, v___y_279_, v___y_280_);
lean_dec_ref(v___y_279_);
lean_dec_ref(v___y_278_);
lean_dec(v___y_277_);
lean_dec(v___y_276_);
lean_dec_ref(v_as_271_);
lean_dec_ref(v_self_270_);
return v_res_284_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___boxed(lean_object* v_self_285_, lean_object* v_root_286_, lean_object* v_col_287_, lean_object* v_viaImport_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_){
_start:
{
uint8_t v_viaImport_boxed_296_; lean_object* v_res_297_; 
v_viaImport_boxed_296_ = lean_unbox(v_viaImport_288_);
v_res_297_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go(v_self_285_, v_root_286_, v_col_287_, v_viaImport_boxed_296_, v_a_289_, v_a_290_, v_a_291_, v_a_292_, v_a_293_, v_a_294_);
lean_dec_ref(v_a_293_);
lean_dec_ref(v_a_292_);
lean_dec(v_a_291_);
lean_dec(v_a_290_);
lean_dec_ref(v_self_285_);
return v_res_297_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0(lean_object* v_00_u03b2_298_, lean_object* v_m_299_, lean_object* v_a_300_){
_start:
{
uint8_t v___x_301_; 
v___x_301_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg(v_m_299_, v_a_300_);
return v___x_301_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___boxed(lean_object* v_00_u03b2_302_, lean_object* v_m_303_, lean_object* v_a_304_){
_start:
{
uint8_t v_res_305_; lean_object* v_r_306_; 
v_res_305_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0(v_00_u03b2_302_, v_m_303_, v_a_304_);
lean_dec_ref(v_a_304_);
lean_dec_ref(v_m_303_);
v_r_306_ = lean_box(v_res_305_);
return v_r_306_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1(lean_object* v_00_u03b2_307_, lean_object* v_m_308_, lean_object* v_a_309_, lean_object* v_b_310_){
_start:
{
lean_object* v___x_311_; 
v___x_311_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1___redArg(v_m_308_, v_a_309_, v_b_310_);
return v___x_311_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0(lean_object* v_00_u03b2_312_, lean_object* v_a_313_, lean_object* v_x_314_){
_start:
{
uint8_t v___x_315_; 
v___x_315_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___redArg(v_a_313_, v_x_314_);
return v___x_315_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0___boxed(lean_object* v_00_u03b2_316_, lean_object* v_a_317_, lean_object* v_x_318_){
_start:
{
uint8_t v_res_319_; lean_object* v_r_320_; 
v_res_319_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0_spec__0(v_00_u03b2_316_, v_a_317_, v_x_318_);
lean_dec(v_x_318_);
lean_dec_ref(v_a_317_);
v_r_320_ = lean_box(v_res_319_);
return v_r_320_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2(lean_object* v_00_u03b2_321_, lean_object* v_data_322_){
_start:
{
lean_object* v___x_323_; 
v___x_323_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2___redArg(v_data_322_);
return v___x_323_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_324_, lean_object* v_i_325_, lean_object* v_source_326_, lean_object* v_target_327_){
_start:
{
lean_object* v___x_328_; 
v___x_328_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3___redArg(v_i_325_, v_source_326_, v_target_327_);
return v___x_328_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3_spec__5(lean_object* v_00_u03b2_329_, lean_object* v_x_330_, lean_object* v_x_331_){
_start:
{
lean_object* v___x_332_; 
v___x_332_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1_spec__2_spec__3_spec__5___redArg(v_x_330_, v_x_331_);
return v___x_332_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_spec__0(lean_object* v_self_333_, lean_object* v_as_334_, size_t v_sz_335_, size_t v_i_336_, lean_object* v_b_337_, lean_object* v___y_338_, lean_object* v___y_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_){
_start:
{
uint8_t v___x_345_; 
v___x_345_ = lean_usize_dec_lt(v_i_336_, v_sz_335_);
if (v___x_345_ == 0)
{
lean_object* v___x_346_; 
lean_dec_ref(v___y_338_);
v___x_346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_346_, 0, v_b_337_);
lean_ctor_set(v___x_346_, 1, v___y_343_);
return v___x_346_;
}
else
{
uint8_t v___x_347_; lean_object* v_a_348_; lean_object* v___x_349_; 
v___x_347_ = 0;
v_a_348_ = lean_array_uget_borrowed(v_as_334_, v_i_336_);
lean_inc_ref(v___y_338_);
lean_inc(v_a_348_);
v___x_349_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go(v_self_333_, v_a_348_, v_b_337_, v___x_347_, v___y_338_, v___y_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_);
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v_a_350_; lean_object* v_a_351_; size_t v___x_352_; size_t v___x_353_; 
v_a_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_350_);
v_a_351_ = lean_ctor_get(v___x_349_, 1);
lean_inc(v_a_351_);
lean_dec_ref_known(v___x_349_, 2);
v___x_352_ = ((size_t)1ULL);
v___x_353_ = lean_usize_add(v_i_336_, v___x_352_);
v_i_336_ = v___x_353_;
v_b_337_ = v_a_350_;
v___y_343_ = v_a_351_;
goto _start;
}
else
{
lean_dec_ref(v___y_338_);
return v___x_349_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_spec__0___boxed(lean_object* v_self_355_, lean_object* v_as_356_, lean_object* v_sz_357_, lean_object* v_i_358_, lean_object* v_b_359_, lean_object* v___y_360_, lean_object* v___y_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_){
_start:
{
size_t v_sz_boxed_367_; size_t v_i_boxed_368_; lean_object* v_res_369_; 
v_sz_boxed_367_ = lean_unbox_usize(v_sz_357_);
lean_dec(v_sz_357_);
v_i_boxed_368_ = lean_unbox_usize(v_i_358_);
lean_dec(v_i_358_);
v_res_369_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_spec__0(v_self_355_, v_as_356_, v_sz_boxed_367_, v_i_boxed_368_, v_b_359_, v___y_360_, v___y_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
lean_dec_ref(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
lean_dec(v___y_361_);
lean_dec_ref(v_as_356_);
lean_dec_ref(v_self_355_);
return v_res_369_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0(lean_object* v_self_372_, lean_object* v_col_373_, lean_object* v___x_374_, uint8_t v___x_375_, lean_object* v___x_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___x_384_; 
lean_inc_ref(v_self_372_);
v___x_384_ = l_Lake_LeanLib_getModuleArray(v_self_372_);
if (lean_ptr_tag(v___x_384_) == 0)
{
lean_object* v_a_385_; size_t v_sz_386_; size_t v___x_387_; lean_object* v___x_388_; 
v_a_385_ = lean_ctor_get(v___x_384_, 0);
lean_inc(v_a_385_);
lean_dec_ref_known(v___x_384_, 1);
v_sz_386_ = lean_array_size(v_a_385_);
v___x_387_ = ((size_t)0ULL);
v___x_388_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_spec__0(v_self_372_, v_a_385_, v_sz_386_, v___x_387_, v_col_373_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_);
lean_dec(v_a_385_);
if (lean_ptr_tag(v___x_388_) == 0)
{
lean_object* v_a_389_; lean_object* v_a_390_; lean_object* v___x_392_; uint8_t v_isShared_393_; uint8_t v_isSharedCheck_416_; 
v_a_389_ = lean_ctor_get(v___x_388_, 0);
v_a_390_ = lean_ctor_get(v___x_388_, 1);
v_isSharedCheck_416_ = !lean_is_exclusive(v___x_388_);
if (v_isSharedCheck_416_ == 0)
{
v___x_392_ = v___x_388_;
v_isShared_393_ = v_isSharedCheck_416_;
goto v_resetjp_391_;
}
else
{
lean_inc(v_a_390_);
lean_inc(v_a_389_);
lean_dec(v___x_388_);
v___x_392_ = lean_box(0);
v_isShared_393_ = v_isSharedCheck_416_;
goto v_resetjp_391_;
}
v_resetjp_391_:
{
lean_object* v_mods_394_; uint8_t v_hasErrors_395_; lean_object* v___y_397_; 
v_mods_394_ = lean_ctor_get(v_a_389_, 0);
lean_inc_ref(v_mods_394_);
v_hasErrors_395_ = lean_ctor_get_uint8(v_a_389_, sizeof(void*)*2);
lean_dec(v_a_389_);
if (v_hasErrors_395_ == 0)
{
lean_dec_ref(v_self_372_);
v___y_397_ = v_a_390_;
goto v___jp_396_;
}
else
{
lean_object* v_name_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; uint8_t v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; 
v_name_409_ = lean_ctor_get(v_self_372_, 1);
lean_inc(v_name_409_);
lean_dec_ref(v_self_372_);
v___x_410_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_409_, v_hasErrors_395_);
v___x_411_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__1));
v___x_412_ = lean_string_append(v___x_410_, v___x_411_);
v___x_413_ = 3;
v___x_414_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_414_, 0, v___x_412_);
lean_ctor_set_uint8(v___x_414_, sizeof(void*)*1, v___x_413_);
v___x_415_ = lean_array_push(v_a_390_, v___x_414_);
v___y_397_ = v___x_415_;
goto v___jp_396_;
}
v___jp_396_:
{
lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_404_; 
v___x_398_ = lean_mk_empty_array_with_capacity(v___x_374_);
v___x_399_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
v___x_400_ = 0;
v___x_401_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1);
v___x_402_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_402_, 0, v___x_398_);
lean_ctor_set(v___x_402_, 1, v___x_401_);
lean_ctor_set(v___x_402_, 2, v___x_374_);
lean_ctor_set_uint8(v___x_402_, sizeof(void*)*3, v___x_400_);
lean_ctor_set_uint8(v___x_402_, sizeof(void*)*3 + 1, v___x_375_);
lean_ctor_set_uint8(v___x_402_, sizeof(void*)*3 + 2, v___x_375_);
if (v_isShared_393_ == 0)
{
lean_ctor_set(v___x_392_, 1, v___x_402_);
lean_ctor_set(v___x_392_, 0, v_mods_394_);
v___x_404_ = v___x_392_;
goto v_reusejp_403_;
}
else
{
lean_object* v_reuseFailAlloc_408_; 
v_reuseFailAlloc_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_408_, 0, v_mods_394_);
lean_ctor_set(v_reuseFailAlloc_408_, 1, v___x_402_);
v___x_404_ = v_reuseFailAlloc_408_;
goto v_reusejp_403_;
}
v_reusejp_403_:
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; 
v___x_405_ = lean_task_pure(v___x_404_);
v___x_406_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_406_, 0, v___x_405_);
lean_ctor_set(v___x_406_, 1, v___x_376_);
lean_ctor_set(v___x_406_, 2, v___x_399_);
lean_ctor_set_uint8(v___x_406_, sizeof(void*)*3, v___x_375_);
v___x_407_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v___y_397_);
return v___x_407_;
}
}
}
}
else
{
lean_object* v_a_417_; lean_object* v_a_418_; lean_object* v___x_420_; uint8_t v_isShared_421_; uint8_t v_isSharedCheck_425_; 
lean_dec(v___x_376_);
lean_dec(v___x_374_);
lean_dec_ref(v_self_372_);
v_a_417_ = lean_ctor_get(v___x_388_, 0);
v_a_418_ = lean_ctor_get(v___x_388_, 1);
v_isSharedCheck_425_ = !lean_is_exclusive(v___x_388_);
if (v_isSharedCheck_425_ == 0)
{
v___x_420_ = v___x_388_;
v_isShared_421_ = v_isSharedCheck_425_;
goto v_resetjp_419_;
}
else
{
lean_inc(v_a_418_);
lean_inc(v_a_417_);
lean_dec(v___x_388_);
v___x_420_ = lean_box(0);
v_isShared_421_ = v_isSharedCheck_425_;
goto v_resetjp_419_;
}
v_resetjp_419_:
{
lean_object* v___x_423_; 
if (v_isShared_421_ == 0)
{
v___x_423_ = v___x_420_;
goto v_reusejp_422_;
}
else
{
lean_object* v_reuseFailAlloc_424_; 
v_reuseFailAlloc_424_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_424_, 0, v_a_417_);
lean_ctor_set(v_reuseFailAlloc_424_, 1, v_a_418_);
v___x_423_ = v_reuseFailAlloc_424_;
goto v_reusejp_422_;
}
v_reusejp_422_:
{
return v___x_423_;
}
}
}
}
else
{
lean_object* v_a_426_; lean_object* v___x_427_; uint8_t v___x_428_; lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; 
lean_dec_ref(v___y_377_);
lean_dec(v___x_376_);
lean_dec(v___x_374_);
lean_dec_ref(v_col_373_);
lean_dec_ref(v_self_372_);
v_a_426_ = lean_ctor_get(v___x_384_, 0);
lean_inc(v_a_426_);
lean_dec_ref_known(v___x_384_, 1);
v___x_427_ = lean_io_error_to_string(v_a_426_);
v___x_428_ = 3;
v___x_429_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_429_, 0, v___x_427_);
lean_ctor_set_uint8(v___x_429_, sizeof(void*)*1, v___x_428_);
v___x_430_ = lean_array_get_size(v___y_382_);
v___x_431_ = lean_array_push(v___y_382_, v___x_429_);
v___x_432_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_432_, 0, v___x_430_);
lean_ctor_set(v___x_432_, 1, v___x_431_);
return v___x_432_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___boxed(lean_object* v_self_433_, lean_object* v_col_434_, lean_object* v___x_435_, lean_object* v___x_436_, lean_object* v___x_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
uint8_t v___x_5587__boxed_445_; lean_object* v_res_446_; 
v___x_5587__boxed_445_ = lean_unbox(v___x_436_);
v_res_446_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0(v_self_433_, v_col_434_, v___x_435_, v___x_5587__boxed_445_, v___x_437_, v___y_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
lean_dec_ref(v___y_442_);
lean_dec_ref(v___y_441_);
lean_dec(v___y_440_);
lean_dec(v___y_439_);
return v_res_446_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__1(void){
_start:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; 
v___x_449_ = lean_box(0);
v___x_450_ = lean_unsigned_to_nat(16u);
v___x_451_ = lean_mk_array(v___x_450_, v___x_449_);
return v___x_451_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2(void){
_start:
{
lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; 
v___x_452_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__1);
v___x_453_ = lean_unsigned_to_nat(0u);
v___x_454_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_454_, 0, v___x_453_);
lean_ctor_set(v___x_454_, 1, v___x_452_);
return v___x_454_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__3(void){
_start:
{
uint8_t v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v_col_458_; 
v___x_455_ = 0;
v___x_456_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2);
v___x_457_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__0));
v_col_458_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v_col_458_, 0, v___x_457_);
lean_ctor_set(v_col_458_, 1, v___x_456_);
lean_ctor_set_uint8(v_col_458_, sizeof(void*)*2, v___x_455_);
return v_col_458_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules(lean_object* v_self_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_){
_start:
{
lean_object* v___x_467_; lean_object* v___x_468_; uint8_t v___x_469_; lean_object* v_col_470_; lean_object* v___x_471_; lean_object* v___f_472_; lean_object* v___x_473_; 
v___x_467_ = lean_box(0);
v___x_468_ = lean_unsigned_to_nat(0u);
v___x_469_ = 0;
v_col_470_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__3, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__3_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__3);
v___x_471_ = lean_box(v___x_469_);
v___f_472_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___boxed), 12, 5);
lean_closure_set(v___f_472_, 0, v_self_459_);
lean_closure_set(v___f_472_, 1, v_col_470_);
lean_closure_set(v___f_472_, 2, v___x_468_);
lean_closure_set(v___f_472_, 3, v___x_471_);
lean_closure_set(v___f_472_, 4, v___x_467_);
v___x_473_ = l_Lake_ensureJob___redArg(v___x_467_, v___f_472_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_);
return v___x_473_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___boxed(lean_object* v_self_474_, lean_object* v_a_475_, lean_object* v_a_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
v_res_482_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules(v_self_474_, v_a_475_, v_a_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec_ref(v_a_478_);
lean_dec(v_a_477_);
lean_dec(v_a_476_);
return v_res_482_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0(lean_object* v_as_484_, size_t v_i_485_, size_t v_stop_486_, lean_object* v_b_487_){
_start:
{
uint8_t v___x_488_; 
v___x_488_ = lean_usize_dec_eq(v_i_485_, v_stop_486_);
if (v___x_488_ == 0)
{
lean_object* v___x_489_; lean_object* v_name_490_; uint8_t v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; size_t v___x_496_; size_t v___x_497_; 
v___x_489_ = lean_array_uget_borrowed(v_as_484_, v_i_485_);
v_name_490_ = lean_ctor_get(v___x_489_, 1);
v___x_491_ = 1;
lean_inc(v_name_490_);
v___x_492_ = l_Lean_Name_toString(v_name_490_, v___x_491_);
v___x_493_ = lean_string_append(v_b_487_, v___x_492_);
lean_dec_ref(v___x_492_);
v___x_494_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___closed__0));
v___x_495_ = lean_string_append(v___x_493_, v___x_494_);
v___x_496_ = ((size_t)1ULL);
v___x_497_ = lean_usize_add(v_i_485_, v___x_496_);
v_i_485_ = v___x_497_;
v_b_487_ = v___x_495_;
goto _start;
}
else
{
return v_b_487_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___boxed(lean_object* v_as_499_, lean_object* v_i_500_, lean_object* v_stop_501_, lean_object* v_b_502_){
_start:
{
size_t v_i_boxed_503_; size_t v_stop_boxed_504_; lean_object* v_res_505_; 
v_i_boxed_503_ = lean_unbox_usize(v_i_500_);
lean_dec(v_i_500_);
v_stop_boxed_504_ = lean_unbox_usize(v_stop_501_);
lean_dec(v_stop_501_);
v_res_505_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0(v_as_499_, v_i_boxed_503_, v_stop_boxed_504_, v_b_502_);
lean_dec_ref(v_as_499_);
return v_res_505_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1_spec__2(size_t v_sz_506_, size_t v_i_507_, lean_object* v_bs_508_){
_start:
{
uint8_t v___x_509_; 
v___x_509_ = lean_usize_dec_lt(v_i_507_, v_sz_506_);
if (v___x_509_ == 0)
{
return v_bs_508_;
}
else
{
lean_object* v_v_510_; lean_object* v_name_511_; lean_object* v___x_512_; lean_object* v_bs_x27_513_; lean_object* v___x_514_; lean_object* v___x_515_; size_t v___x_516_; size_t v___x_517_; lean_object* v___x_518_; 
v_v_510_ = lean_array_uget_borrowed(v_bs_508_, v_i_507_);
v_name_511_ = lean_ctor_get(v_v_510_, 1);
lean_inc(v_name_511_);
v___x_512_ = lean_unsigned_to_nat(0u);
v_bs_x27_513_ = lean_array_uset(v_bs_508_, v_i_507_, v___x_512_);
v___x_514_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_511_, v___x_509_);
v___x_515_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_515_, 0, v___x_514_);
v___x_516_ = ((size_t)1ULL);
v___x_517_ = lean_usize_add(v_i_507_, v___x_516_);
v___x_518_ = lean_array_uset(v_bs_x27_513_, v_i_507_, v___x_515_);
v_i_507_ = v___x_517_;
v_bs_508_ = v___x_518_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object* v_sz_520_, lean_object* v_i_521_, lean_object* v_bs_522_){
_start:
{
size_t v_sz_boxed_523_; size_t v_i_boxed_524_; lean_object* v_res_525_; 
v_sz_boxed_523_ = lean_unbox_usize(v_sz_520_);
lean_dec(v_sz_520_);
v_i_boxed_524_ = lean_unbox_usize(v_i_521_);
lean_dec(v_i_521_);
v_res_525_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1_spec__2(v_sz_boxed_523_, v_i_boxed_524_, v_bs_522_);
return v_res_525_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1(lean_object* v_a_526_){
_start:
{
size_t v_sz_527_; size_t v___x_528_; lean_object* v___x_529_; lean_object* v___x_530_; 
v_sz_527_ = lean_array_size(v_a_526_);
v___x_528_ = ((size_t)0ULL);
v___x_529_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1_spec__2(v_sz_527_, v___x_528_, v_a_526_);
v___x_530_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_530_, 0, v___x_529_);
return v___x_530_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0(uint8_t v_fmt_531_, lean_object* v_a_532_){
_start:
{
lean_object* v___y_534_; 
if (v_fmt_531_ == 0)
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; uint8_t v___x_544_; 
v___x_541_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
v___x_542_ = lean_unsigned_to_nat(0u);
v___x_543_ = lean_array_get_size(v_a_532_);
v___x_544_ = lean_nat_dec_lt(v___x_542_, v___x_543_);
if (v___x_544_ == 0)
{
lean_dec_ref(v_a_532_);
v___y_534_ = v___x_541_;
goto v___jp_533_;
}
else
{
size_t v___x_545_; size_t v___x_546_; lean_object* v___x_547_; 
v___x_545_ = ((size_t)0ULL);
v___x_546_ = lean_usize_of_nat(v___x_543_);
v___x_547_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0(v_a_532_, v___x_545_, v___x_546_, v___x_541_);
lean_dec_ref(v_a_532_);
v___y_534_ = v___x_547_;
goto v___jp_533_;
}
}
else
{
lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_548_ = l_Lean_Array_toJson___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__1(v_a_532_);
v___x_549_ = l_Lean_Json_compress(v___x_548_);
return v___x_549_;
}
v___jp_533_:
{
lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; 
v___x_535_ = lean_unsigned_to_nat(1u);
v___x_536_ = lean_unsigned_to_nat(0u);
v___x_537_ = lean_string_utf8_byte_size(v___y_534_);
lean_inc_ref(v___y_534_);
v___x_538_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_538_, 0, v___y_534_);
lean_ctor_set(v___x_538_, 1, v___x_536_);
lean_ctor_set(v___x_538_, 2, v___x_537_);
v___x_539_ = l_String_Slice_Pos_prevn(v___x_538_, v___x_537_, v___x_535_);
lean_dec_ref_known(v___x_538_, 3);
v___x_540_ = lean_string_utf8_extract_fast(v___y_534_, v___x_536_, v___x_539_);
lean_dec(v___x_539_);
lean_dec_ref(v___y_534_);
return v___x_540_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0___boxed(lean_object* v_fmt_550_, lean_object* v_a_551_){
_start:
{
uint8_t v_fmt_boxed_552_; lean_object* v_res_553_; 
v_fmt_boxed_552_ = lean_unbox(v_fmt_550_);
v_res_553_ = l_Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0(v_fmt_boxed_552_, v_a_551_);
return v_res_553_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts_spec__0(lean_object* v_as_567_, size_t v_i_568_, size_t v_stop_569_, lean_object* v_b_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_){
_start:
{
uint8_t v___x_578_; 
v___x_578_ = lean_usize_dec_eq(v_i_568_, v_stop_569_);
if (v___x_578_ == 0)
{
lean_object* v___x_579_; lean_object* v_lib_580_; lean_object* v_pkg_581_; lean_object* v_name_582_; lean_object* v_keyName_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; 
v___x_579_ = lean_array_uget_borrowed(v_as_567_, v_i_568_);
v_lib_580_ = lean_ctor_get(v___x_579_, 0);
v_pkg_581_ = lean_ctor_get(v_lib_580_, 0);
v_name_582_ = lean_ctor_get(v___x_579_, 1);
v_keyName_583_ = lean_ctor_get(v_pkg_581_, 2);
v___x_584_ = l_Lake_Module_elabArtsFacet;
lean_inc(v_name_582_);
lean_inc(v_keyName_583_);
v___x_585_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_585_, 0, v_keyName_583_);
lean_ctor_set(v___x_585_, 1, v_name_582_);
v___x_586_ = l_Lake_Module_keyword;
lean_inc(v___x_579_);
v___x_587_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_587_, 0, v___x_585_);
lean_ctor_set(v___x_587_, 1, v___x_586_);
lean_ctor_set(v___x_587_, 2, v___x_579_);
lean_ctor_set(v___x_587_, 3, v___x_584_);
lean_inc_ref(v___y_571_);
lean_inc_ref(v___y_575_);
lean_inc_ref(v___y_574_);
lean_inc(v___y_573_);
lean_inc(v___y_572_);
v___x_588_ = lean_apply_7(v___y_571_, v___x_587_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, lean_box(0));
if (lean_ptr_tag(v___x_588_) == 0)
{
lean_object* v_a_589_; lean_object* v_a_590_; lean_object* v___x_591_; size_t v___x_592_; size_t v___x_593_; 
v_a_589_ = lean_ctor_get(v___x_588_, 0);
lean_inc(v_a_589_);
v_a_590_ = lean_ctor_get(v___x_588_, 1);
lean_inc(v_a_590_);
lean_dec_ref_known(v___x_588_, 2);
v___x_591_ = l_Lake_Job_mix___redArg(v_b_570_, v_a_589_);
v___x_592_ = ((size_t)1ULL);
v___x_593_ = lean_usize_add(v_i_568_, v___x_592_);
v_i_568_ = v___x_593_;
v_b_570_ = v___x_591_;
v___y_576_ = v_a_590_;
goto _start;
}
else
{
lean_object* v_a_595_; lean_object* v_a_596_; lean_object* v___x_598_; uint8_t v_isShared_599_; uint8_t v_isSharedCheck_603_; 
lean_dec_ref(v___y_571_);
lean_dec_ref(v_b_570_);
v_a_595_ = lean_ctor_get(v___x_588_, 0);
v_a_596_ = lean_ctor_get(v___x_588_, 1);
v_isSharedCheck_603_ = !lean_is_exclusive(v___x_588_);
if (v_isSharedCheck_603_ == 0)
{
v___x_598_ = v___x_588_;
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
else
{
lean_inc(v_a_596_);
lean_inc(v_a_595_);
lean_dec(v___x_588_);
v___x_598_ = lean_box(0);
v_isShared_599_ = v_isSharedCheck_603_;
goto v_resetjp_597_;
}
v_resetjp_597_:
{
lean_object* v___x_601_; 
if (v_isShared_599_ == 0)
{
v___x_601_ = v___x_598_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v_a_595_);
lean_ctor_set(v_reuseFailAlloc_602_, 1, v_a_596_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
return v___x_601_;
}
}
}
}
else
{
lean_object* v___x_604_; 
lean_dec_ref(v___y_571_);
v___x_604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_604_, 0, v_b_570_);
lean_ctor_set(v___x_604_, 1, v___y_576_);
return v___x_604_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts_spec__0___boxed(lean_object* v_as_605_, lean_object* v_i_606_, lean_object* v_stop_607_, lean_object* v_b_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
size_t v_i_boxed_616_; size_t v_stop_boxed_617_; lean_object* v_res_618_; 
v_i_boxed_616_ = lean_unbox_usize(v_i_606_);
lean_dec(v_i_606_);
v_stop_boxed_617_ = lean_unbox_usize(v_stop_607_);
lean_dec(v_stop_607_);
v_res_618_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts_spec__0(v_as_605_, v_i_boxed_616_, v_stop_boxed_617_, v_b_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec_ref(v___y_612_);
lean_dec(v___y_611_);
lean_dec(v___y_610_);
lean_dec_ref(v_as_605_);
return v_res_618_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__1(void){
_start:
{
lean_object* v___x_621_; lean_object* v___x_622_; uint8_t v___x_623_; uint8_t v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; 
v___x_621_ = lean_unsigned_to_nat(0u);
v___x_622_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1);
v___x_623_ = 0;
v___x_624_ = 0;
v___x_625_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__0));
v___x_626_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_626_, 0, v___x_625_);
lean_ctor_set(v___x_626_, 1, v___x_622_);
lean_ctor_set(v___x_626_, 2, v___x_621_);
lean_ctor_set_uint8(v___x_626_, sizeof(void*)*3, v___x_624_);
lean_ctor_set_uint8(v___x_626_, sizeof(void*)*3 + 1, v___x_623_);
lean_ctor_set_uint8(v___x_626_, sizeof(void*)*3 + 2, v___x_623_);
return v___x_626_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__2(void){
_start:
{
lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; 
v___x_627_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__1);
v___x_628_ = lean_box(0);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v___x_628_);
lean_ctor_set(v___x_629_, 1, v___x_627_);
return v___x_629_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__3(void){
_start:
{
lean_object* v___x_630_; lean_object* v___x_631_; 
v___x_630_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__2, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__2_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__2);
v___x_631_ = lean_task_pure(v___x_630_);
return v___x_631_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4(void){
_start:
{
uint8_t v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___x_636_; 
v___x_632_ = 0;
v___x_633_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
v___x_634_ = lean_box(0);
v___x_635_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__3, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__3_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__3);
v___x_636_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_636_, 0, v___x_635_);
lean_ctor_set(v___x_636_, 1, v___x_634_);
lean_ctor_set(v___x_636_, 2, v___x_633_);
lean_ctor_set_uint8(v___x_636_, sizeof(void*)*3, v___x_632_);
return v___x_636_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0(lean_object* v___x_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
lean_object* v___x_645_; 
lean_inc_ref(v___y_638_);
lean_inc_ref(v___y_642_);
lean_inc_ref(v___y_641_);
lean_inc(v___y_640_);
lean_inc(v___y_639_);
v___x_645_ = lean_apply_7(v___y_638_, v___x_637_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, lean_box(0));
if (lean_ptr_tag(v___x_645_) == 0)
{
lean_object* v_a_646_; lean_object* v_a_647_; lean_object* v___x_648_; 
v_a_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_a_646_);
v_a_647_ = lean_ctor_get(v___x_645_, 1);
lean_inc(v_a_647_);
lean_dec_ref_known(v___x_645_, 2);
v___x_648_ = l_Lake_Job_await___redArg(v_a_646_, v_a_647_);
if (lean_ptr_tag(v___x_648_) == 0)
{
lean_object* v_a_649_; lean_object* v_a_650_; lean_object* v___x_652_; uint8_t v_isShared_653_; uint8_t v_isSharedCheck_664_; 
v_a_649_ = lean_ctor_get(v___x_648_, 0);
v_a_650_ = lean_ctor_get(v___x_648_, 1);
v_isSharedCheck_664_ = !lean_is_exclusive(v___x_648_);
if (v_isSharedCheck_664_ == 0)
{
v___x_652_ = v___x_648_;
v_isShared_653_ = v_isSharedCheck_664_;
goto v_resetjp_651_;
}
else
{
lean_inc(v_a_650_);
lean_inc(v_a_649_);
lean_dec(v___x_648_);
v___x_652_ = lean_box(0);
v_isShared_653_ = v_isSharedCheck_664_;
goto v_resetjp_651_;
}
v_resetjp_651_:
{
lean_object* v___x_654_; lean_object* v___x_655_; lean_object* v___x_656_; uint8_t v___x_657_; 
v___x_654_ = lean_unsigned_to_nat(0u);
v___x_655_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4);
v___x_656_ = lean_array_get_size(v_a_649_);
v___x_657_ = lean_nat_dec_lt(v___x_654_, v___x_656_);
if (v___x_657_ == 0)
{
lean_object* v___x_659_; 
lean_dec(v_a_649_);
lean_dec_ref(v___y_638_);
if (v_isShared_653_ == 0)
{
lean_ctor_set(v___x_652_, 0, v___x_655_);
v___x_659_ = v___x_652_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v___x_655_);
lean_ctor_set(v_reuseFailAlloc_660_, 1, v_a_650_);
v___x_659_ = v_reuseFailAlloc_660_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
return v___x_659_;
}
}
else
{
size_t v___x_661_; size_t v___x_662_; lean_object* v___x_663_; 
lean_del_object(v___x_652_);
v___x_661_ = ((size_t)0ULL);
v___x_662_ = lean_usize_of_nat(v___x_656_);
v___x_663_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts_spec__0(v_a_649_, v___x_661_, v___x_662_, v___x_655_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v_a_650_);
lean_dec(v_a_649_);
return v___x_663_;
}
}
}
else
{
lean_object* v_a_665_; lean_object* v_a_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_673_; 
lean_dec_ref(v___y_638_);
v_a_665_ = lean_ctor_get(v___x_648_, 0);
v_a_666_ = lean_ctor_get(v___x_648_, 1);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_648_);
if (v_isSharedCheck_673_ == 0)
{
v___x_668_ = v___x_648_;
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_a_666_);
lean_inc(v_a_665_);
lean_dec(v___x_648_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_671_; 
if (v_isShared_669_ == 0)
{
v___x_671_ = v___x_668_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_a_665_);
lean_ctor_set(v_reuseFailAlloc_672_, 1, v_a_666_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
}
else
{
lean_object* v_a_674_; lean_object* v_a_675_; lean_object* v___x_677_; uint8_t v_isShared_678_; uint8_t v_isSharedCheck_682_; 
lean_dec_ref(v___y_638_);
v_a_674_ = lean_ctor_get(v___x_645_, 0);
v_a_675_ = lean_ctor_get(v___x_645_, 1);
v_isSharedCheck_682_ = !lean_is_exclusive(v___x_645_);
if (v_isSharedCheck_682_ == 0)
{
v___x_677_ = v___x_645_;
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
else
{
lean_inc(v_a_675_);
lean_inc(v_a_674_);
lean_dec(v___x_645_);
v___x_677_ = lean_box(0);
v_isShared_678_ = v_isSharedCheck_682_;
goto v_resetjp_676_;
}
v_resetjp_676_:
{
lean_object* v___x_680_; 
if (v_isShared_678_ == 0)
{
v___x_680_ = v___x_677_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v_a_674_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v_a_675_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___boxed(lean_object* v___x_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_){
_start:
{
lean_object* v_res_691_; 
v_res_691_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0(v___x_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_, v___y_688_, v___y_689_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v___y_687_);
lean_dec(v___y_686_);
lean_dec(v___y_685_);
return v_res_691_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts(lean_object* v_self_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v_pkg_700_; lean_object* v_name_701_; lean_object* v_keyName_702_; lean_object* v___x_703_; lean_object* v___x_704_; lean_object* v___x_705_; lean_object* v___x_706_; lean_object* v___x_707_; lean_object* v___f_708_; lean_object* v___x_709_; 
v_pkg_700_ = lean_ctor_get(v_self_692_, 0);
v_name_701_ = lean_ctor_get(v_self_692_, 1);
v_keyName_702_ = lean_ctor_get(v_pkg_700_, 2);
v___x_703_ = l_Lake_instDataKindUnit;
v___x_704_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_name_701_);
lean_inc(v_keyName_702_);
v___x_705_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_705_, 0, v_keyName_702_);
lean_ctor_set(v___x_705_, 1, v_name_701_);
v___x_706_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_707_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_707_, 0, v___x_705_);
lean_ctor_set(v___x_707_, 1, v___x_706_);
lean_ctor_set(v___x_707_, 2, v_self_692_);
lean_ctor_set(v___x_707_, 3, v___x_704_);
v___f_708_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___boxed), 8, 1);
lean_closure_set(v___f_708_, 0, v___x_707_);
v___x_709_ = l_Lake_ensureJob___redArg(v___x_703_, v___f_708_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
return v___x_709_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___boxed(lean_object* v_self_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_){
_start:
{
lean_object* v_res_718_; 
v_res_718_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts(v_self_710_, v_a_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_);
lean_dec_ref(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_a_713_);
lean_dec(v_a_712_);
return v_res_718_;
}
}
static lean_object* _init_l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_719_; lean_object* v___x_720_; 
v___x_719_ = lean_box(0);
v___x_720_ = l_Lean_Json_compress(v___x_719_);
return v___x_720_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg(uint8_t v_fmt_721_){
_start:
{
if (v_fmt_721_ == 0)
{
lean_object* v___x_722_; 
v___x_722_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
return v___x_722_;
}
else
{
lean_object* v___x_723_; 
v___x_723_ = lean_obj_once(&l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___closed__0, &l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___closed__0_once, _init_l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___closed__0);
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg___boxed(lean_object* v_fmt_724_){
_start:
{
uint8_t v_fmt_boxed_725_; lean_object* v_res_726_; 
v_fmt_boxed_725_ = lean_unbox(v_fmt_724_);
v_res_726_ = l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg(v_fmt_boxed_725_);
return v_res_726_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0(uint8_t v_fmt_727_, lean_object* v_a_728_){
_start:
{
lean_object* v___x_729_; 
v___x_729_ = l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg(v_fmt_727_);
return v___x_729_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___boxed(lean_object* v_fmt_730_, lean_object* v_a_731_){
_start:
{
uint8_t v_fmt_boxed_732_; lean_object* v_res_733_; 
v_fmt_boxed_732_ = lean_unbox(v_fmt_730_);
v_res_733_ = l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0(v_fmt_boxed_732_, v_a_731_);
return v_res_733_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_elabArtsFacetConfig___lam__0(uint8_t v___y_734_, lean_object* v___y_735_){
_start:
{
lean_object* v___x_736_; 
v___x_736_ = l_Lake_formatQuery___at___00Lake_LeanLib_elabArtsFacetConfig_spec__0___redArg(v___y_734_);
return v___x_736_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_elabArtsFacetConfig___lam__0___boxed(lean_object* v___y_737_, lean_object* v___y_738_){
_start:
{
uint8_t v___y_68__boxed_739_; lean_object* v_res_740_; 
v___y_68__boxed_739_ = lean_unbox(v___y_737_);
v_res_740_ = l_Lake_LeanLib_elabArtsFacetConfig___lam__0(v___y_68__boxed_739_, v___y_738_);
return v_res_740_;
}
}
static lean_object* _init_l_Lake_LeanLib_elabArtsFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_743_; uint8_t v___x_744_; lean_object* v___x_745_; lean_object* v___x_746_; lean_object* v___x_747_; lean_object* v___x_748_; 
v___f_743_ = ((lean_object*)(l_Lake_LeanLib_elabArtsFacetConfig___closed__0));
v___x_744_ = 1;
v___x_745_ = l_Lake_instDataKindUnit;
v___x_746_ = ((lean_object*)(l_Lake_LeanLib_elabArtsFacetConfig___closed__1));
v___x_747_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_748_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_748_, 0, v___x_747_);
lean_ctor_set(v___x_748_, 1, v___x_746_);
lean_ctor_set(v___x_748_, 2, v___x_745_);
lean_ctor_set(v___x_748_, 3, v___f_743_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*4, v___x_744_);
lean_ctor_set_uint8(v___x_748_, sizeof(void*)*4 + 1, v___x_744_);
return v___x_748_;
}
}
static lean_object* _init_l_Lake_LeanLib_elabArtsFacetConfig(void){
_start:
{
lean_object* v___x_749_; 
v___x_749_ = lean_obj_once(&l_Lake_LeanLib_elabArtsFacetConfig___closed__2, &l_Lake_LeanLib_elabArtsFacetConfig___closed__2_once, _init_l_Lake_LeanLib_elabArtsFacetConfig___closed__2);
return v___x_749_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts_spec__0(lean_object* v_as_750_, size_t v_i_751_, size_t v_stop_752_, lean_object* v_b_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_){
_start:
{
uint8_t v___x_761_; 
v___x_761_ = lean_usize_dec_eq(v_i_751_, v_stop_752_);
if (v___x_761_ == 0)
{
lean_object* v___x_762_; lean_object* v_lib_763_; lean_object* v_pkg_764_; lean_object* v_name_765_; lean_object* v_keyName_766_; lean_object* v___x_767_; lean_object* v___x_768_; lean_object* v___x_769_; lean_object* v___x_770_; lean_object* v___x_771_; 
v___x_762_ = lean_array_uget_borrowed(v_as_750_, v_i_751_);
v_lib_763_ = lean_ctor_get(v___x_762_, 0);
v_pkg_764_ = lean_ctor_get(v_lib_763_, 0);
v_name_765_ = lean_ctor_get(v___x_762_, 1);
v_keyName_766_ = lean_ctor_get(v_pkg_764_, 2);
v___x_767_ = l_Lake_Module_irArtsFacet;
lean_inc(v_name_765_);
lean_inc(v_keyName_766_);
v___x_768_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_768_, 0, v_keyName_766_);
lean_ctor_set(v___x_768_, 1, v_name_765_);
v___x_769_ = l_Lake_Module_keyword;
lean_inc(v___x_762_);
v___x_770_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_770_, 0, v___x_768_);
lean_ctor_set(v___x_770_, 1, v___x_769_);
lean_ctor_set(v___x_770_, 2, v___x_762_);
lean_ctor_set(v___x_770_, 3, v___x_767_);
lean_inc_ref(v___y_754_);
lean_inc_ref(v___y_758_);
lean_inc_ref(v___y_757_);
lean_inc(v___y_756_);
lean_inc(v___y_755_);
v___x_771_ = lean_apply_7(v___y_754_, v___x_770_, v___y_755_, v___y_756_, v___y_757_, v___y_758_, v___y_759_, lean_box(0));
if (lean_ptr_tag(v___x_771_) == 0)
{
lean_object* v_a_772_; lean_object* v_a_773_; lean_object* v___x_774_; size_t v___x_775_; size_t v___x_776_; 
v_a_772_ = lean_ctor_get(v___x_771_, 0);
lean_inc(v_a_772_);
v_a_773_ = lean_ctor_get(v___x_771_, 1);
lean_inc(v_a_773_);
lean_dec_ref_known(v___x_771_, 2);
v___x_774_ = l_Lake_Job_mix___redArg(v_b_753_, v_a_772_);
v___x_775_ = ((size_t)1ULL);
v___x_776_ = lean_usize_add(v_i_751_, v___x_775_);
v_i_751_ = v___x_776_;
v_b_753_ = v___x_774_;
v___y_759_ = v_a_773_;
goto _start;
}
else
{
lean_object* v_a_778_; lean_object* v_a_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_786_; 
lean_dec_ref(v___y_754_);
lean_dec_ref(v_b_753_);
v_a_778_ = lean_ctor_get(v___x_771_, 0);
v_a_779_ = lean_ctor_get(v___x_771_, 1);
v_isSharedCheck_786_ = !lean_is_exclusive(v___x_771_);
if (v_isSharedCheck_786_ == 0)
{
v___x_781_ = v___x_771_;
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_a_779_);
lean_inc(v_a_778_);
lean_dec(v___x_771_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_786_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v___x_784_; 
if (v_isShared_782_ == 0)
{
v___x_784_ = v___x_781_;
goto v_reusejp_783_;
}
else
{
lean_object* v_reuseFailAlloc_785_; 
v_reuseFailAlloc_785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_785_, 0, v_a_778_);
lean_ctor_set(v_reuseFailAlloc_785_, 1, v_a_779_);
v___x_784_ = v_reuseFailAlloc_785_;
goto v_reusejp_783_;
}
v_reusejp_783_:
{
return v___x_784_;
}
}
}
}
else
{
lean_object* v___x_787_; 
lean_dec_ref(v___y_754_);
v___x_787_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_787_, 0, v_b_753_);
lean_ctor_set(v___x_787_, 1, v___y_759_);
return v___x_787_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts_spec__0___boxed(lean_object* v_as_788_, lean_object* v_i_789_, lean_object* v_stop_790_, lean_object* v_b_791_, lean_object* v___y_792_, lean_object* v___y_793_, lean_object* v___y_794_, lean_object* v___y_795_, lean_object* v___y_796_, lean_object* v___y_797_, lean_object* v___y_798_){
_start:
{
size_t v_i_boxed_799_; size_t v_stop_boxed_800_; lean_object* v_res_801_; 
v_i_boxed_799_ = lean_unbox_usize(v_i_789_);
lean_dec(v_i_789_);
v_stop_boxed_800_ = lean_unbox_usize(v_stop_790_);
lean_dec(v_stop_790_);
v_res_801_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts_spec__0(v_as_788_, v_i_boxed_799_, v_stop_boxed_800_, v_b_791_, v___y_792_, v___y_793_, v___y_794_, v___y_795_, v___y_796_, v___y_797_);
lean_dec_ref(v___y_796_);
lean_dec_ref(v___y_795_);
lean_dec(v___y_794_);
lean_dec(v___y_793_);
lean_dec_ref(v_as_788_);
return v_res_801_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___lam__0(lean_object* v___x_802_, lean_object* v___y_803_, lean_object* v___y_804_, lean_object* v___y_805_, lean_object* v___y_806_, lean_object* v___y_807_, lean_object* v___y_808_){
_start:
{
lean_object* v___x_810_; 
lean_inc_ref(v___y_803_);
lean_inc_ref(v___y_807_);
lean_inc_ref(v___y_806_);
lean_inc(v___y_805_);
lean_inc(v___y_804_);
v___x_810_ = lean_apply_7(v___y_803_, v___x_802_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v___y_808_, lean_box(0));
if (lean_ptr_tag(v___x_810_) == 0)
{
lean_object* v_a_811_; lean_object* v_a_812_; lean_object* v___x_813_; 
v_a_811_ = lean_ctor_get(v___x_810_, 0);
lean_inc(v_a_811_);
v_a_812_ = lean_ctor_get(v___x_810_, 1);
lean_inc(v_a_812_);
lean_dec_ref_known(v___x_810_, 2);
v___x_813_ = l_Lake_Job_await___redArg(v_a_811_, v_a_812_);
if (lean_ptr_tag(v___x_813_) == 0)
{
lean_object* v_a_814_; lean_object* v_a_815_; lean_object* v___x_817_; uint8_t v_isShared_818_; uint8_t v_isSharedCheck_829_; 
v_a_814_ = lean_ctor_get(v___x_813_, 0);
v_a_815_ = lean_ctor_get(v___x_813_, 1);
v_isSharedCheck_829_ = !lean_is_exclusive(v___x_813_);
if (v_isSharedCheck_829_ == 0)
{
v___x_817_ = v___x_813_;
v_isShared_818_ = v_isSharedCheck_829_;
goto v_resetjp_816_;
}
else
{
lean_inc(v_a_815_);
lean_inc(v_a_814_);
lean_dec(v___x_813_);
v___x_817_ = lean_box(0);
v_isShared_818_ = v_isSharedCheck_829_;
goto v_resetjp_816_;
}
v_resetjp_816_:
{
lean_object* v___x_819_; lean_object* v___x_820_; lean_object* v___x_821_; uint8_t v___x_822_; 
v___x_819_ = lean_unsigned_to_nat(0u);
v___x_820_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__4);
v___x_821_ = lean_array_get_size(v_a_814_);
v___x_822_ = lean_nat_dec_lt(v___x_819_, v___x_821_);
if (v___x_822_ == 0)
{
lean_object* v___x_824_; 
lean_dec(v_a_814_);
lean_dec_ref(v___y_803_);
if (v_isShared_818_ == 0)
{
lean_ctor_set(v___x_817_, 0, v___x_820_);
v___x_824_ = v___x_817_;
goto v_reusejp_823_;
}
else
{
lean_object* v_reuseFailAlloc_825_; 
v_reuseFailAlloc_825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_825_, 0, v___x_820_);
lean_ctor_set(v_reuseFailAlloc_825_, 1, v_a_815_);
v___x_824_ = v_reuseFailAlloc_825_;
goto v_reusejp_823_;
}
v_reusejp_823_:
{
return v___x_824_;
}
}
else
{
size_t v___x_826_; size_t v___x_827_; lean_object* v___x_828_; 
lean_del_object(v___x_817_);
v___x_826_ = ((size_t)0ULL);
v___x_827_ = lean_usize_of_nat(v___x_821_);
v___x_828_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts_spec__0(v_a_814_, v___x_826_, v___x_827_, v___x_820_, v___y_803_, v___y_804_, v___y_805_, v___y_806_, v___y_807_, v_a_815_);
lean_dec(v_a_814_);
return v___x_828_;
}
}
}
else
{
lean_object* v_a_830_; lean_object* v_a_831_; lean_object* v___x_833_; uint8_t v_isShared_834_; uint8_t v_isSharedCheck_838_; 
lean_dec_ref(v___y_803_);
v_a_830_ = lean_ctor_get(v___x_813_, 0);
v_a_831_ = lean_ctor_get(v___x_813_, 1);
v_isSharedCheck_838_ = !lean_is_exclusive(v___x_813_);
if (v_isSharedCheck_838_ == 0)
{
v___x_833_ = v___x_813_;
v_isShared_834_ = v_isSharedCheck_838_;
goto v_resetjp_832_;
}
else
{
lean_inc(v_a_831_);
lean_inc(v_a_830_);
lean_dec(v___x_813_);
v___x_833_ = lean_box(0);
v_isShared_834_ = v_isSharedCheck_838_;
goto v_resetjp_832_;
}
v_resetjp_832_:
{
lean_object* v___x_836_; 
if (v_isShared_834_ == 0)
{
v___x_836_ = v___x_833_;
goto v_reusejp_835_;
}
else
{
lean_object* v_reuseFailAlloc_837_; 
v_reuseFailAlloc_837_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_837_, 0, v_a_830_);
lean_ctor_set(v_reuseFailAlloc_837_, 1, v_a_831_);
v___x_836_ = v_reuseFailAlloc_837_;
goto v_reusejp_835_;
}
v_reusejp_835_:
{
return v___x_836_;
}
}
}
}
else
{
lean_object* v_a_839_; lean_object* v_a_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_847_; 
lean_dec_ref(v___y_803_);
v_a_839_ = lean_ctor_get(v___x_810_, 0);
v_a_840_ = lean_ctor_get(v___x_810_, 1);
v_isSharedCheck_847_ = !lean_is_exclusive(v___x_810_);
if (v_isSharedCheck_847_ == 0)
{
v___x_842_ = v___x_810_;
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_a_840_);
lean_inc(v_a_839_);
lean_dec(v___x_810_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_847_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_845_; 
if (v_isShared_843_ == 0)
{
v___x_845_ = v___x_842_;
goto v_reusejp_844_;
}
else
{
lean_object* v_reuseFailAlloc_846_; 
v_reuseFailAlloc_846_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_846_, 0, v_a_839_);
lean_ctor_set(v_reuseFailAlloc_846_, 1, v_a_840_);
v___x_845_ = v_reuseFailAlloc_846_;
goto v_reusejp_844_;
}
v_reusejp_844_:
{
return v___x_845_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___lam__0___boxed(lean_object* v___x_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___lam__0(v___x_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_);
lean_dec_ref(v___y_853_);
lean_dec_ref(v___y_852_);
lean_dec(v___y_851_);
lean_dec(v___y_850_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts(lean_object* v_self_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_, lean_object* v_a_861_, lean_object* v_a_862_, lean_object* v_a_863_){
_start:
{
lean_object* v_pkg_865_; lean_object* v_name_866_; lean_object* v_keyName_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; lean_object* v___f_873_; lean_object* v___x_874_; 
v_pkg_865_ = lean_ctor_get(v_self_857_, 0);
v_name_866_ = lean_ctor_get(v_self_857_, 1);
v_keyName_867_ = lean_ctor_get(v_pkg_865_, 2);
v___x_868_ = l_Lake_instDataKindUnit;
v___x_869_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_name_866_);
lean_inc(v_keyName_867_);
v___x_870_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_870_, 0, v_keyName_867_);
lean_ctor_set(v___x_870_, 1, v_name_866_);
v___x_871_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_872_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_872_, 0, v___x_870_);
lean_ctor_set(v___x_872_, 1, v___x_871_);
lean_ctor_set(v___x_872_, 2, v_self_857_);
lean_ctor_set(v___x_872_, 3, v___x_869_);
v___f_873_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___lam__0___boxed), 8, 1);
lean_closure_set(v___f_873_, 0, v___x_872_);
v___x_874_ = l_Lake_ensureJob___redArg(v___x_868_, v___f_873_, v_a_858_, v_a_859_, v_a_860_, v_a_861_, v_a_862_, v_a_863_);
return v___x_874_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts___boxed(lean_object* v_self_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_){
_start:
{
lean_object* v_res_883_; 
v_res_883_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildIRArts(v_self_875_, v_a_876_, v_a_877_, v_a_878_, v_a_879_, v_a_880_, v_a_881_);
lean_dec_ref(v_a_880_);
lean_dec_ref(v_a_879_);
lean_dec(v_a_878_);
lean_dec(v_a_877_);
return v_res_883_;
}
}
static lean_object* _init_l_Lake_LeanLib_irArtsFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_885_; uint8_t v___x_886_; lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v___x_890_; 
v___f_885_ = ((lean_object*)(l_Lake_LeanLib_elabArtsFacetConfig___closed__0));
v___x_886_ = 1;
v___x_887_ = l_Lake_instDataKindUnit;
v___x_888_ = ((lean_object*)(l_Lake_LeanLib_irArtsFacetConfig___closed__0));
v___x_889_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_890_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_890_, 0, v___x_889_);
lean_ctor_set(v___x_890_, 1, v___x_888_);
lean_ctor_set(v___x_890_, 2, v___x_887_);
lean_ctor_set(v___x_890_, 3, v___f_885_);
lean_ctor_set_uint8(v___x_890_, sizeof(void*)*4, v___x_886_);
lean_ctor_set_uint8(v___x_890_, sizeof(void*)*4 + 1, v___x_886_);
return v___x_890_;
}
}
static lean_object* _init_l_Lake_LeanLib_irArtsFacetConfig(void){
_start:
{
lean_object* v___x_891_; 
v___x_891_ = lean_obj_once(&l_Lake_LeanLib_irArtsFacetConfig___closed__1, &l_Lake_LeanLib_irArtsFacetConfig___closed__1_once, _init_l_Lake_LeanLib_irArtsFacetConfig___closed__1);
return v___x_891_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_leanArtsFacetConfig___lam__0(lean_object* v_x_892_, lean_object* v___y_893_, lean_object* v___y_894_, lean_object* v___y_895_, lean_object* v___y_896_, lean_object* v___y_897_, lean_object* v___y_898_){
_start:
{
lean_object* v_pkg_900_; lean_object* v_name_901_; lean_object* v_keyName_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; 
v_pkg_900_ = lean_ctor_get(v_x_892_, 0);
v_name_901_ = lean_ctor_get(v_x_892_, 1);
v_keyName_902_ = lean_ctor_get(v_pkg_900_, 2);
v___x_903_ = l_Lake_LeanLib_irArtsFacet;
lean_inc(v_name_901_);
lean_inc(v_keyName_902_);
v___x_904_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_904_, 0, v_keyName_902_);
lean_ctor_set(v___x_904_, 1, v_name_901_);
v___x_905_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_906_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_906_, 0, v___x_904_);
lean_ctor_set(v___x_906_, 1, v___x_905_);
lean_ctor_set(v___x_906_, 2, v_x_892_);
lean_ctor_set(v___x_906_, 3, v___x_903_);
lean_inc_ref(v___y_897_);
lean_inc_ref(v___y_896_);
lean_inc(v___y_895_);
lean_inc(v___y_894_);
v___x_907_ = lean_apply_7(v___y_893_, v___x_906_, v___y_894_, v___y_895_, v___y_896_, v___y_897_, v___y_898_, lean_box(0));
return v___x_907_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_leanArtsFacetConfig___lam__0___boxed(lean_object* v_x_908_, lean_object* v___y_909_, lean_object* v___y_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_){
_start:
{
lean_object* v_res_916_; 
v_res_916_ = l_Lake_LeanLib_leanArtsFacetConfig___lam__0(v_x_908_, v___y_909_, v___y_910_, v___y_911_, v___y_912_, v___y_913_, v___y_914_);
lean_dec_ref(v___y_913_);
lean_dec_ref(v___y_912_);
lean_dec(v___y_911_);
lean_dec(v___y_910_);
return v_res_916_;
}
}
static lean_object* _init_l_Lake_LeanLib_leanArtsFacetConfig___closed__1(void){
_start:
{
uint8_t v___x_918_; lean_object* v___f_919_; uint8_t v___x_920_; lean_object* v___x_921_; lean_object* v___f_922_; lean_object* v___x_923_; lean_object* v___x_924_; 
v___x_918_ = 0;
v___f_919_ = ((lean_object*)(l_Lake_LeanLib_elabArtsFacetConfig___closed__0));
v___x_920_ = 1;
v___x_921_ = l_Lake_instDataKindUnit;
v___f_922_ = ((lean_object*)(l_Lake_LeanLib_leanArtsFacetConfig___closed__0));
v___x_923_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_924_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_924_, 0, v___x_923_);
lean_ctor_set(v___x_924_, 1, v___f_922_);
lean_ctor_set(v___x_924_, 2, v___x_921_);
lean_ctor_set(v___x_924_, 3, v___f_919_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*4, v___x_920_);
lean_ctor_set_uint8(v___x_924_, sizeof(void*)*4 + 1, v___x_918_);
return v___x_924_;
}
}
static lean_object* _init_l_Lake_LeanLib_leanArtsFacetConfig(void){
_start:
{
lean_object* v___x_925_; 
v___x_925_ = lean_obj_once(&l_Lake_LeanLib_leanArtsFacetConfig___closed__1, &l_Lake_LeanLib_leanArtsFacetConfig___closed__1_once, _init_l_Lake_LeanLib_leanArtsFacetConfig___closed__1);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__0(lean_object* v_a_926_, lean_object* v_x_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_, lean_object* v___y_933_){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = l_Lake_ModuleFacet_fetch___redArg(v_x_927_, v_a_926_, v___y_928_, v___y_929_, v___y_930_, v___y_931_, v___y_932_, v___y_933_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__0___boxed(lean_object* v_a_936_, lean_object* v_x_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_){
_start:
{
lean_object* v_res_945_; 
v_res_945_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__0(v_a_936_, v_x_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_940_);
lean_dec(v___y_939_);
return v_res_945_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__1(uint8_t v_shouldExport_946_, lean_object* v___x_947_, lean_object* v_bs_948_, lean_object* v_a_949_, lean_object* v___y_950_, lean_object* v___y_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
lean_object* v_lib_957_; lean_object* v_config_958_; lean_object* v_nativeFacets_959_; lean_object* v___f_960_; lean_object* v___x_961_; lean_object* v___x_962_; size_t v_sz_963_; size_t v___x_964_; lean_object* v___x_169678__overap_965_; lean_object* v___x_966_; 
v_lib_957_ = lean_ctor_get(v_a_949_, 0);
v_config_958_ = lean_ctor_get(v_lib_957_, 2);
v_nativeFacets_959_ = lean_ctor_get(v_config_958_, 8);
lean_inc_ref(v_nativeFacets_959_);
v___f_960_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__0___boxed), 9, 1);
lean_closure_set(v___f_960_, 0, v_a_949_);
v___x_961_ = lean_box(v_shouldExport_946_);
v___x_962_ = lean_apply_1(v_nativeFacets_959_, v___x_961_);
v_sz_963_ = lean_array_size(v___x_962_);
v___x_964_ = ((size_t)0ULL);
v___x_169678__overap_965_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_947_, v___f_960_, v_sz_963_, v___x_964_, v___x_962_);
lean_inc_ref(v___y_954_);
lean_inc_ref(v___y_953_);
lean_inc(v___y_952_);
lean_inc(v___y_951_);
v___x_966_ = lean_apply_7(v___x_169678__overap_965_, v___y_950_, v___y_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, lean_box(0));
if (lean_ptr_tag(v___x_966_) == 0)
{
lean_object* v_a_967_; lean_object* v_a_968_; lean_object* v___x_970_; uint8_t v_isShared_971_; uint8_t v_isSharedCheck_976_; 
v_a_967_ = lean_ctor_get(v___x_966_, 0);
v_a_968_ = lean_ctor_get(v___x_966_, 1);
v_isSharedCheck_976_ = !lean_is_exclusive(v___x_966_);
if (v_isSharedCheck_976_ == 0)
{
v___x_970_ = v___x_966_;
v_isShared_971_ = v_isSharedCheck_976_;
goto v_resetjp_969_;
}
else
{
lean_inc(v_a_968_);
lean_inc(v_a_967_);
lean_dec(v___x_966_);
v___x_970_ = lean_box(0);
v_isShared_971_ = v_isSharedCheck_976_;
goto v_resetjp_969_;
}
v_resetjp_969_:
{
lean_object* v___x_972_; lean_object* v___x_974_; 
v___x_972_ = l_Array_append___redArg(v_bs_948_, v_a_967_);
lean_dec(v_a_967_);
if (v_isShared_971_ == 0)
{
lean_ctor_set(v___x_970_, 0, v___x_972_);
v___x_974_ = v___x_970_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v___x_972_);
lean_ctor_set(v_reuseFailAlloc_975_, 1, v_a_968_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
else
{
lean_dec_ref(v_bs_948_);
return v___x_966_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__1___boxed(lean_object* v_shouldExport_977_, lean_object* v___x_978_, lean_object* v_bs_979_, lean_object* v_a_980_, lean_object* v___y_981_, lean_object* v___y_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_){
_start:
{
uint8_t v_shouldExport_boxed_988_; lean_object* v_res_989_; 
v_shouldExport_boxed_988_ = lean_unbox(v_shouldExport_977_);
v_res_989_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__1(v_shouldExport_boxed_988_, v___x_978_, v_bs_979_, v_a_980_, v___y_981_, v___y_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
lean_dec_ref(v___y_985_);
lean_dec_ref(v___y_984_);
lean_dec(v___y_983_);
lean_dec(v___y_982_);
return v_res_989_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__2(lean_object* v___x_990_, lean_object* v_pkg_991_, lean_object* v_x_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v___x_1000_; 
v___x_1000_ = l_Lake_Target_fetchIn___redArg(v___x_990_, v_pkg_991_, v_x_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
return v___x_1000_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__2___boxed(lean_object* v___x_1001_, lean_object* v_pkg_1002_, lean_object* v_x_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_){
_start:
{
lean_object* v_res_1011_; 
v_res_1011_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__2(v___x_1001_, v_pkg_1002_, v_x_1003_, v___y_1004_, v___y_1005_, v___y_1006_, v___y_1007_, v___y_1008_, v___y_1009_);
lean_dec_ref(v___y_1008_);
lean_dec_ref(v___y_1007_);
lean_dec(v___y_1006_);
lean_dec(v___y_1005_);
return v_res_1011_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__3(lean_object* v_a_1012_, lean_object* v_x_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_){
_start:
{
lean_object* v_log_1022_; uint8_t v_action_1023_; uint8_t v_wantsRebuild_1024_; uint8_t v_canceled_1025_; lean_object* v_trace_1026_; lean_object* v_buildTime_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; 
v_log_1022_ = lean_ctor_get(v___y_1020_, 0);
v_action_1023_ = lean_ctor_get_uint8(v___y_1020_, sizeof(void*)*3);
v_wantsRebuild_1024_ = lean_ctor_get_uint8(v___y_1020_, sizeof(void*)*3 + 1);
v_canceled_1025_ = lean_ctor_get_uint8(v___y_1020_, sizeof(void*)*3 + 2);
v_trace_1026_ = lean_ctor_get(v___y_1020_, 1);
v_buildTime_1027_ = lean_ctor_get(v___y_1020_, 2);
v___x_1028_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___closed__0));
v___x_1029_ = lean_string_append(v___y_1014_, v___x_1028_);
v___x_1030_ = lean_io_prim_handle_put_str(v_a_1012_, v___x_1029_);
lean_dec_ref(v___x_1029_);
if (lean_ptr_tag(v___x_1030_) == 0)
{
lean_object* v_a_1031_; lean_object* v___x_1032_; 
v_a_1031_ = lean_ctor_get(v___x_1030_, 0);
lean_inc(v_a_1031_);
lean_dec_ref_known(v___x_1030_, 1);
v___x_1032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1032_, 0, v_a_1031_);
lean_ctor_set(v___x_1032_, 1, v___y_1020_);
return v___x_1032_;
}
else
{
lean_object* v___x_1034_; uint8_t v_isShared_1035_; uint8_t v_isSharedCheck_1046_; 
lean_inc(v_buildTime_1027_);
lean_inc_ref(v_trace_1026_);
lean_inc_ref(v_log_1022_);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___y_1020_);
if (v_isSharedCheck_1046_ == 0)
{
lean_object* v_unused_1047_; lean_object* v_unused_1048_; lean_object* v_unused_1049_; 
v_unused_1047_ = lean_ctor_get(v___y_1020_, 2);
lean_dec(v_unused_1047_);
v_unused_1048_ = lean_ctor_get(v___y_1020_, 1);
lean_dec(v_unused_1048_);
v_unused_1049_ = lean_ctor_get(v___y_1020_, 0);
lean_dec(v_unused_1049_);
v___x_1034_ = v___y_1020_;
v_isShared_1035_ = v_isSharedCheck_1046_;
goto v_resetjp_1033_;
}
else
{
lean_dec(v___y_1020_);
v___x_1034_ = lean_box(0);
v_isShared_1035_ = v_isSharedCheck_1046_;
goto v_resetjp_1033_;
}
v_resetjp_1033_:
{
lean_object* v_a_1036_; lean_object* v___x_1037_; uint8_t v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1043_; 
v_a_1036_ = lean_ctor_get(v___x_1030_, 0);
lean_inc(v_a_1036_);
lean_dec_ref_known(v___x_1030_, 1);
v___x_1037_ = lean_io_error_to_string(v_a_1036_);
v___x_1038_ = 3;
v___x_1039_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1039_, 0, v___x_1037_);
lean_ctor_set_uint8(v___x_1039_, sizeof(void*)*1, v___x_1038_);
v___x_1040_ = lean_array_get_size(v_log_1022_);
v___x_1041_ = lean_array_push(v_log_1022_, v___x_1039_);
if (v_isShared_1035_ == 0)
{
lean_ctor_set(v___x_1034_, 0, v___x_1041_);
v___x_1043_ = v___x_1034_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1045_; 
v_reuseFailAlloc_1045_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1045_, 0, v___x_1041_);
lean_ctor_set(v_reuseFailAlloc_1045_, 1, v_trace_1026_);
lean_ctor_set(v_reuseFailAlloc_1045_, 2, v_buildTime_1027_);
lean_ctor_set_uint8(v_reuseFailAlloc_1045_, sizeof(void*)*3, v_action_1023_);
lean_ctor_set_uint8(v_reuseFailAlloc_1045_, sizeof(void*)*3 + 1, v_wantsRebuild_1024_);
lean_ctor_set_uint8(v_reuseFailAlloc_1045_, sizeof(void*)*3 + 2, v_canceled_1025_);
v___x_1043_ = v_reuseFailAlloc_1045_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
lean_object* v___x_1044_; 
v___x_1044_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1044_, 0, v___x_1040_);
lean_ctor_set(v___x_1044_, 1, v___x_1043_);
return v___x_1044_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__3___boxed(lean_object* v_a_1050_, lean_object* v_x_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_, lean_object* v___y_1057_, lean_object* v___y_1058_, lean_object* v___y_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__3(v_a_1050_, v_x_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___y_1055_, v___y_1056_, v___y_1057_, v___y_1058_);
lean_dec_ref(v___y_1057_);
lean_dec_ref(v___y_1056_);
lean_dec(v___y_1055_);
lean_dec(v___y_1054_);
lean_dec_ref(v___y_1053_);
lean_dec(v_a_1050_);
return v_res_1060_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__6(void){
_start:
{
lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; 
v___x_1068_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__3));
v___x_1069_ = lean_unsigned_to_nat(5u);
v___x_1070_ = lean_mk_empty_array_with_capacity(v___x_1069_);
v___x_1071_ = lean_array_push(v___x_1070_, v___x_1068_);
return v___x_1071_;
}
}
static lean_object* _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7(void){
_start:
{
lean_object* v___x_1072_; lean_object* v___x_1073_; lean_object* v___x_1074_; 
v___x_1072_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__4));
v___x_1073_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__6, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__6_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__6);
v___x_1074_ = lean_array_push(v___x_1073_, v___x_1072_);
return v___x_1074_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4(uint8_t v_bootstrap_1077_, lean_object* v___y_1078_, lean_object* v_oFiles_1079_, uint8_t v_shouldExport_1080_, uint8_t v___x_1081_, lean_object* v___x_1082_, size_t v___x_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
if (v_bootstrap_1077_ == 0)
{
lean_object* v_toContext_1091_; lean_object* v_lakeEnv_1092_; lean_object* v_lean_1093_; lean_object* v_log_1094_; uint8_t v_action_1095_; uint8_t v_wantsRebuild_1096_; uint8_t v_canceled_1097_; lean_object* v_trace_1098_; lean_object* v_buildTime_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1129_; 
lean_dec_ref(v___y_1084_);
lean_dec_ref(v___x_1082_);
v_toContext_1091_ = lean_ctor_get(v___y_1088_, 1);
v_lakeEnv_1092_ = lean_ctor_get(v_toContext_1091_, 0);
v_lean_1093_ = lean_ctor_get(v_lakeEnv_1092_, 1);
v_log_1094_ = lean_ctor_get(v___y_1089_, 0);
v_action_1095_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3);
v_wantsRebuild_1096_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 1);
v_canceled_1097_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 2);
v_trace_1098_ = lean_ctor_get(v___y_1089_, 1);
v_buildTime_1099_ = lean_ctor_get(v___y_1089_, 2);
v_isSharedCheck_1129_ = !lean_is_exclusive(v___y_1089_);
if (v_isSharedCheck_1129_ == 0)
{
v___x_1101_ = v___y_1089_;
v_isShared_1102_ = v_isSharedCheck_1129_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_buildTime_1099_);
lean_inc(v_trace_1098_);
lean_inc(v_log_1094_);
lean_dec(v___y_1089_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1129_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v_ar_1103_; lean_object* v___x_1104_; 
v_ar_1103_ = lean_ctor_get(v_lean_1093_, 13);
lean_inc_ref(v_ar_1103_);
v___x_1104_ = l_Lake_compileStaticLib(v___y_1078_, v_oFiles_1079_, v_ar_1103_, v_bootstrap_1077_, v_log_1094_);
if (lean_ptr_tag(v___x_1104_) == 0)
{
lean_object* v_a_1105_; lean_object* v_a_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1116_; 
v_a_1105_ = lean_ctor_get(v___x_1104_, 0);
v_a_1106_ = lean_ctor_get(v___x_1104_, 1);
v_isSharedCheck_1116_ = !lean_is_exclusive(v___x_1104_);
if (v_isSharedCheck_1116_ == 0)
{
v___x_1108_ = v___x_1104_;
v_isShared_1109_ = v_isSharedCheck_1116_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_a_1106_);
lean_inc(v_a_1105_);
lean_dec(v___x_1104_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1116_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
lean_object* v___x_1111_; 
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 0, v_a_1106_);
v___x_1111_ = v___x_1101_;
goto v_reusejp_1110_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v_a_1106_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v_trace_1098_);
lean_ctor_set(v_reuseFailAlloc_1115_, 2, v_buildTime_1099_);
lean_ctor_set_uint8(v_reuseFailAlloc_1115_, sizeof(void*)*3, v_action_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1115_, sizeof(void*)*3 + 1, v_wantsRebuild_1096_);
lean_ctor_set_uint8(v_reuseFailAlloc_1115_, sizeof(void*)*3 + 2, v_canceled_1097_);
v___x_1111_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1110_;
}
v_reusejp_1110_:
{
lean_object* v___x_1113_; 
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 1, v___x_1111_);
v___x_1113_ = v___x_1108_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1114_; 
v_reuseFailAlloc_1114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1114_, 0, v_a_1105_);
lean_ctor_set(v_reuseFailAlloc_1114_, 1, v___x_1111_);
v___x_1113_ = v_reuseFailAlloc_1114_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
return v___x_1113_;
}
}
}
}
else
{
lean_object* v_a_1117_; lean_object* v_a_1118_; lean_object* v___x_1120_; uint8_t v_isShared_1121_; uint8_t v_isSharedCheck_1128_; 
v_a_1117_ = lean_ctor_get(v___x_1104_, 0);
v_a_1118_ = lean_ctor_get(v___x_1104_, 1);
v_isSharedCheck_1128_ = !lean_is_exclusive(v___x_1104_);
if (v_isSharedCheck_1128_ == 0)
{
v___x_1120_ = v___x_1104_;
v_isShared_1121_ = v_isSharedCheck_1128_;
goto v_resetjp_1119_;
}
else
{
lean_inc(v_a_1118_);
lean_inc(v_a_1117_);
lean_dec(v___x_1104_);
v___x_1120_ = lean_box(0);
v_isShared_1121_ = v_isSharedCheck_1128_;
goto v_resetjp_1119_;
}
v_resetjp_1119_:
{
lean_object* v___x_1123_; 
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 0, v_a_1118_);
v___x_1123_ = v___x_1101_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1127_; 
v_reuseFailAlloc_1127_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1127_, 0, v_a_1118_);
lean_ctor_set(v_reuseFailAlloc_1127_, 1, v_trace_1098_);
lean_ctor_set(v_reuseFailAlloc_1127_, 2, v_buildTime_1099_);
lean_ctor_set_uint8(v_reuseFailAlloc_1127_, sizeof(void*)*3, v_action_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1127_, sizeof(void*)*3 + 1, v_wantsRebuild_1096_);
lean_ctor_set_uint8(v_reuseFailAlloc_1127_, sizeof(void*)*3 + 2, v_canceled_1097_);
v___x_1123_ = v_reuseFailAlloc_1127_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
lean_object* v___x_1125_; 
if (v_isShared_1121_ == 0)
{
lean_ctor_set(v___x_1120_, 1, v___x_1123_);
v___x_1125_ = v___x_1120_;
goto v_reusejp_1124_;
}
else
{
lean_object* v_reuseFailAlloc_1126_; 
v_reuseFailAlloc_1126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1126_, 0, v_a_1117_);
lean_ctor_set(v_reuseFailAlloc_1126_, 1, v___x_1123_);
v___x_1125_ = v_reuseFailAlloc_1126_;
goto v_reusejp_1124_;
}
v_reusejp_1124_:
{
return v___x_1125_;
}
}
}
}
}
}
else
{
uint8_t v___x_1130_; 
v___x_1130_ = l_System_Platform_isOSX;
if (v___x_1130_ == 0)
{
uint8_t v___x_1131_; 
lean_dec_ref(v___y_1084_);
lean_dec_ref(v___x_1082_);
v___x_1131_ = l_System_Platform_isWindows;
if (v___x_1131_ == 0)
{
lean_object* v_toContext_1132_; lean_object* v_lakeEnv_1133_; lean_object* v_lean_1134_; lean_object* v_log_1135_; uint8_t v_action_1136_; uint8_t v_wantsRebuild_1137_; uint8_t v_canceled_1138_; lean_object* v_trace_1139_; lean_object* v_buildTime_1140_; lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1170_; 
v_toContext_1132_ = lean_ctor_get(v___y_1088_, 1);
v_lakeEnv_1133_ = lean_ctor_get(v_toContext_1132_, 0);
v_lean_1134_ = lean_ctor_get(v_lakeEnv_1133_, 1);
v_log_1135_ = lean_ctor_get(v___y_1089_, 0);
v_action_1136_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3);
v_wantsRebuild_1137_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 1);
v_canceled_1138_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 2);
v_trace_1139_ = lean_ctor_get(v___y_1089_, 1);
v_buildTime_1140_ = lean_ctor_get(v___y_1089_, 2);
v_isSharedCheck_1170_ = !lean_is_exclusive(v___y_1089_);
if (v_isSharedCheck_1170_ == 0)
{
v___x_1142_ = v___y_1089_;
v_isShared_1143_ = v_isSharedCheck_1170_;
goto v_resetjp_1141_;
}
else
{
lean_inc(v_buildTime_1140_);
lean_inc(v_trace_1139_);
lean_inc(v_log_1135_);
lean_dec(v___y_1089_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1170_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v_ar_1144_; lean_object* v___x_1145_; 
v_ar_1144_ = lean_ctor_get(v_lean_1134_, 13);
lean_inc_ref(v_ar_1144_);
v___x_1145_ = l_Lake_compileStaticLib(v___y_1078_, v_oFiles_1079_, v_ar_1144_, v___x_1131_, v_log_1135_);
if (lean_ptr_tag(v___x_1145_) == 0)
{
lean_object* v_a_1146_; lean_object* v_a_1147_; lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1157_; 
v_a_1146_ = lean_ctor_get(v___x_1145_, 0);
v_a_1147_ = lean_ctor_get(v___x_1145_, 1);
v_isSharedCheck_1157_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1157_ == 0)
{
v___x_1149_ = v___x_1145_;
v_isShared_1150_ = v_isSharedCheck_1157_;
goto v_resetjp_1148_;
}
else
{
lean_inc(v_a_1147_);
lean_inc(v_a_1146_);
lean_dec(v___x_1145_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1157_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 0, v_a_1147_);
v___x_1152_ = v___x_1142_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1156_; 
v_reuseFailAlloc_1156_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1156_, 0, v_a_1147_);
lean_ctor_set(v_reuseFailAlloc_1156_, 1, v_trace_1139_);
lean_ctor_set(v_reuseFailAlloc_1156_, 2, v_buildTime_1140_);
lean_ctor_set_uint8(v_reuseFailAlloc_1156_, sizeof(void*)*3, v_action_1136_);
lean_ctor_set_uint8(v_reuseFailAlloc_1156_, sizeof(void*)*3 + 1, v_wantsRebuild_1137_);
lean_ctor_set_uint8(v_reuseFailAlloc_1156_, sizeof(void*)*3 + 2, v_canceled_1138_);
v___x_1152_ = v_reuseFailAlloc_1156_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
lean_object* v___x_1154_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 1, v___x_1152_);
v___x_1154_ = v___x_1149_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_a_1146_);
lean_ctor_set(v_reuseFailAlloc_1155_, 1, v___x_1152_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
}
}
else
{
lean_object* v_a_1158_; lean_object* v_a_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1169_; 
v_a_1158_ = lean_ctor_get(v___x_1145_, 0);
v_a_1159_ = lean_ctor_get(v___x_1145_, 1);
v_isSharedCheck_1169_ = !lean_is_exclusive(v___x_1145_);
if (v_isSharedCheck_1169_ == 0)
{
v___x_1161_ = v___x_1145_;
v_isShared_1162_ = v_isSharedCheck_1169_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_a_1159_);
lean_inc(v_a_1158_);
lean_dec(v___x_1145_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1169_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 0, v_a_1159_);
v___x_1164_ = v___x_1142_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1168_; 
v_reuseFailAlloc_1168_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1168_, 0, v_a_1159_);
lean_ctor_set(v_reuseFailAlloc_1168_, 1, v_trace_1139_);
lean_ctor_set(v_reuseFailAlloc_1168_, 2, v_buildTime_1140_);
lean_ctor_set_uint8(v_reuseFailAlloc_1168_, sizeof(void*)*3, v_action_1136_);
lean_ctor_set_uint8(v_reuseFailAlloc_1168_, sizeof(void*)*3 + 1, v_wantsRebuild_1137_);
lean_ctor_set_uint8(v_reuseFailAlloc_1168_, sizeof(void*)*3 + 2, v_canceled_1138_);
v___x_1164_ = v_reuseFailAlloc_1168_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
lean_object* v___x_1166_; 
if (v_isShared_1162_ == 0)
{
lean_ctor_set(v___x_1161_, 1, v___x_1164_);
v___x_1166_ = v___x_1161_;
goto v_reusejp_1165_;
}
else
{
lean_object* v_reuseFailAlloc_1167_; 
v_reuseFailAlloc_1167_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1167_, 0, v_a_1158_);
lean_ctor_set(v_reuseFailAlloc_1167_, 1, v___x_1164_);
v___x_1166_ = v_reuseFailAlloc_1167_;
goto v_reusejp_1165_;
}
v_reusejp_1165_:
{
return v___x_1166_;
}
}
}
}
}
}
else
{
lean_object* v_toContext_1171_; lean_object* v_lakeEnv_1172_; lean_object* v_lean_1173_; lean_object* v_log_1174_; uint8_t v_action_1175_; uint8_t v_wantsRebuild_1176_; uint8_t v_canceled_1177_; lean_object* v_trace_1178_; lean_object* v_buildTime_1179_; lean_object* v___x_1181_; uint8_t v_isShared_1182_; uint8_t v_isSharedCheck_1209_; 
v_toContext_1171_ = lean_ctor_get(v___y_1088_, 1);
v_lakeEnv_1172_ = lean_ctor_get(v_toContext_1171_, 0);
v_lean_1173_ = lean_ctor_get(v_lakeEnv_1172_, 1);
v_log_1174_ = lean_ctor_get(v___y_1089_, 0);
v_action_1175_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3);
v_wantsRebuild_1176_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 1);
v_canceled_1177_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 2);
v_trace_1178_ = lean_ctor_get(v___y_1089_, 1);
v_buildTime_1179_ = lean_ctor_get(v___y_1089_, 2);
v_isSharedCheck_1209_ = !lean_is_exclusive(v___y_1089_);
if (v_isSharedCheck_1209_ == 0)
{
v___x_1181_ = v___y_1089_;
v_isShared_1182_ = v_isSharedCheck_1209_;
goto v_resetjp_1180_;
}
else
{
lean_inc(v_buildTime_1179_);
lean_inc(v_trace_1178_);
lean_inc(v_log_1174_);
lean_dec(v___y_1089_);
v___x_1181_ = lean_box(0);
v_isShared_1182_ = v_isSharedCheck_1209_;
goto v_resetjp_1180_;
}
v_resetjp_1180_:
{
lean_object* v_ar_1183_; lean_object* v___x_1184_; 
v_ar_1183_ = lean_ctor_get(v_lean_1173_, 13);
lean_inc_ref(v_ar_1183_);
v___x_1184_ = l_Lake_compileStaticLib(v___y_1078_, v_oFiles_1079_, v_ar_1183_, v_shouldExport_1080_, v_log_1174_);
if (lean_ptr_tag(v___x_1184_) == 0)
{
lean_object* v_a_1185_; lean_object* v_a_1186_; lean_object* v___x_1188_; uint8_t v_isShared_1189_; uint8_t v_isSharedCheck_1196_; 
v_a_1185_ = lean_ctor_get(v___x_1184_, 0);
v_a_1186_ = lean_ctor_get(v___x_1184_, 1);
v_isSharedCheck_1196_ = !lean_is_exclusive(v___x_1184_);
if (v_isSharedCheck_1196_ == 0)
{
v___x_1188_ = v___x_1184_;
v_isShared_1189_ = v_isSharedCheck_1196_;
goto v_resetjp_1187_;
}
else
{
lean_inc(v_a_1186_);
lean_inc(v_a_1185_);
lean_dec(v___x_1184_);
v___x_1188_ = lean_box(0);
v_isShared_1189_ = v_isSharedCheck_1196_;
goto v_resetjp_1187_;
}
v_resetjp_1187_:
{
lean_object* v___x_1191_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v_a_1186_);
v___x_1191_ = v___x_1181_;
goto v_reusejp_1190_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v_a_1186_);
lean_ctor_set(v_reuseFailAlloc_1195_, 1, v_trace_1178_);
lean_ctor_set(v_reuseFailAlloc_1195_, 2, v_buildTime_1179_);
lean_ctor_set_uint8(v_reuseFailAlloc_1195_, sizeof(void*)*3, v_action_1175_);
lean_ctor_set_uint8(v_reuseFailAlloc_1195_, sizeof(void*)*3 + 1, v_wantsRebuild_1176_);
lean_ctor_set_uint8(v_reuseFailAlloc_1195_, sizeof(void*)*3 + 2, v_canceled_1177_);
v___x_1191_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1190_;
}
v_reusejp_1190_:
{
lean_object* v___x_1193_; 
if (v_isShared_1189_ == 0)
{
lean_ctor_set(v___x_1188_, 1, v___x_1191_);
v___x_1193_ = v___x_1188_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1194_; 
v_reuseFailAlloc_1194_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1194_, 0, v_a_1185_);
lean_ctor_set(v_reuseFailAlloc_1194_, 1, v___x_1191_);
v___x_1193_ = v_reuseFailAlloc_1194_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
return v___x_1193_;
}
}
}
}
else
{
lean_object* v_a_1197_; lean_object* v_a_1198_; lean_object* v___x_1200_; uint8_t v_isShared_1201_; uint8_t v_isSharedCheck_1208_; 
v_a_1197_ = lean_ctor_get(v___x_1184_, 0);
v_a_1198_ = lean_ctor_get(v___x_1184_, 1);
v_isSharedCheck_1208_ = !lean_is_exclusive(v___x_1184_);
if (v_isSharedCheck_1208_ == 0)
{
v___x_1200_ = v___x_1184_;
v_isShared_1201_ = v_isSharedCheck_1208_;
goto v_resetjp_1199_;
}
else
{
lean_inc(v_a_1198_);
lean_inc(v_a_1197_);
lean_dec(v___x_1184_);
v___x_1200_ = lean_box(0);
v_isShared_1201_ = v_isSharedCheck_1208_;
goto v_resetjp_1199_;
}
v_resetjp_1199_:
{
lean_object* v___x_1203_; 
if (v_isShared_1182_ == 0)
{
lean_ctor_set(v___x_1181_, 0, v_a_1198_);
v___x_1203_ = v___x_1181_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v_a_1198_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v_trace_1178_);
lean_ctor_set(v_reuseFailAlloc_1207_, 2, v_buildTime_1179_);
lean_ctor_set_uint8(v_reuseFailAlloc_1207_, sizeof(void*)*3, v_action_1175_);
lean_ctor_set_uint8(v_reuseFailAlloc_1207_, sizeof(void*)*3 + 1, v_wantsRebuild_1176_);
lean_ctor_set_uint8(v_reuseFailAlloc_1207_, sizeof(void*)*3 + 2, v_canceled_1177_);
v___x_1203_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
lean_object* v___x_1205_; 
if (v_isShared_1201_ == 0)
{
lean_ctor_set(v___x_1200_, 1, v___x_1203_);
v___x_1205_ = v___x_1200_;
goto v_reusejp_1204_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_a_1197_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v___x_1203_);
v___x_1205_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1204_;
}
v_reusejp_1204_:
{
return v___x_1205_;
}
}
}
}
}
}
}
else
{
lean_object* v_log_1210_; uint8_t v_action_1211_; uint8_t v_wantsRebuild_1212_; uint8_t v_canceled_1213_; lean_object* v_trace_1214_; lean_object* v_buildTime_1215_; lean_object* v___x_1216_; 
v_log_1210_ = lean_ctor_get(v___y_1089_, 0);
v_action_1211_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3);
v_wantsRebuild_1212_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 1);
v_canceled_1213_ = lean_ctor_get_uint8(v___y_1089_, sizeof(void*)*3 + 2);
v_trace_1214_ = lean_ctor_get(v___y_1089_, 1);
v_buildTime_1215_ = lean_ctor_get(v___y_1089_, 2);
lean_inc_ref(v___y_1078_);
v___x_1216_ = l_Lake_createParentDirs(v___y_1078_);
if (lean_ptr_tag(v___x_1216_) == 0)
{
lean_object* v___x_1217_; lean_object* v___x_1218_; lean_object* v_a_1220_; uint8_t v___x_1267_; lean_object* v___x_1268_; 
lean_dec_ref_known(v___x_1216_, 1);
v___x_1217_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__0));
lean_inc_ref(v___y_1078_);
v___x_1218_ = l_System_FilePath_addExtension(v___y_1078_, v___x_1217_);
v___x_1267_ = 1;
v___x_1268_ = lean_io_prim_handle_mk(v___x_1218_, v___x_1267_);
if (lean_ptr_tag(v___x_1268_) == 0)
{
lean_object* v_a_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; uint8_t v___x_1272_; 
v_a_1269_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_a_1269_);
lean_dec_ref_known(v___x_1268_, 1);
v___x_1270_ = lean_unsigned_to_nat(0u);
v___x_1271_ = lean_array_get_size(v_oFiles_1079_);
v___x_1272_ = lean_nat_dec_lt(v___x_1270_, v___x_1271_);
if (v___x_1272_ == 0)
{
lean_dec(v_a_1269_);
lean_dec_ref(v___y_1084_);
lean_dec_ref(v___x_1082_);
lean_dec_ref(v_oFiles_1079_);
v_a_1220_ = v___y_1089_;
goto v___jp_1219_;
}
else
{
lean_object* v___f_1273_; lean_object* v___x_1274_; size_t v___x_1275_; lean_object* v___x_169827__overap_1276_; lean_object* v___x_1277_; 
v___f_1273_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__3___boxed), 10, 1);
lean_closure_set(v___f_1273_, 0, v_a_1269_);
v___x_1274_ = lean_box(0);
v___x_1275_ = lean_usize_of_nat(v___x_1271_);
v___x_169827__overap_1276_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1082_, v___f_1273_, v_oFiles_1079_, v___x_1083_, v___x_1275_, v___x_1274_);
lean_inc_ref(v___y_1088_);
lean_inc_ref(v___y_1087_);
lean_inc(v___y_1086_);
lean_inc(v___y_1085_);
v___x_1277_ = lean_apply_7(v___x_169827__overap_1276_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_, v___y_1089_, lean_box(0));
if (lean_ptr_tag(v___x_1277_) == 0)
{
lean_object* v_a_1278_; 
v_a_1278_ = lean_ctor_get(v___x_1277_, 1);
lean_inc(v_a_1278_);
lean_dec_ref_known(v___x_1277_, 2);
v_a_1220_ = v_a_1278_;
goto v___jp_1219_;
}
else
{
lean_dec_ref(v___x_1218_);
lean_dec_ref(v___y_1078_);
return v___x_1277_;
}
}
}
else
{
lean_object* v___x_1280_; uint8_t v_isShared_1281_; uint8_t v_isSharedCheck_1292_; 
lean_inc(v_buildTime_1215_);
lean_inc_ref(v_trace_1214_);
lean_inc_ref(v_log_1210_);
lean_dec_ref(v___x_1218_);
lean_dec_ref(v___y_1084_);
lean_dec_ref(v___x_1082_);
lean_dec_ref(v_oFiles_1079_);
lean_dec_ref(v___y_1078_);
v_isSharedCheck_1292_ = !lean_is_exclusive(v___y_1089_);
if (v_isSharedCheck_1292_ == 0)
{
lean_object* v_unused_1293_; lean_object* v_unused_1294_; lean_object* v_unused_1295_; 
v_unused_1293_ = lean_ctor_get(v___y_1089_, 2);
lean_dec(v_unused_1293_);
v_unused_1294_ = lean_ctor_get(v___y_1089_, 1);
lean_dec(v_unused_1294_);
v_unused_1295_ = lean_ctor_get(v___y_1089_, 0);
lean_dec(v_unused_1295_);
v___x_1280_ = v___y_1089_;
v_isShared_1281_ = v_isSharedCheck_1292_;
goto v_resetjp_1279_;
}
else
{
lean_dec(v___y_1089_);
v___x_1280_ = lean_box(0);
v_isShared_1281_ = v_isSharedCheck_1292_;
goto v_resetjp_1279_;
}
v_resetjp_1279_:
{
lean_object* v_a_1282_; lean_object* v___x_1283_; uint8_t v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1289_; 
v_a_1282_ = lean_ctor_get(v___x_1268_, 0);
lean_inc(v_a_1282_);
lean_dec_ref_known(v___x_1268_, 1);
v___x_1283_ = lean_io_error_to_string(v_a_1282_);
v___x_1284_ = 3;
v___x_1285_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1285_, 0, v___x_1283_);
lean_ctor_set_uint8(v___x_1285_, sizeof(void*)*1, v___x_1284_);
v___x_1286_ = lean_array_get_size(v_log_1210_);
v___x_1287_ = lean_array_push(v_log_1210_, v___x_1285_);
if (v_isShared_1281_ == 0)
{
lean_ctor_set(v___x_1280_, 0, v___x_1287_);
v___x_1289_ = v___x_1280_;
goto v_reusejp_1288_;
}
else
{
lean_object* v_reuseFailAlloc_1291_; 
v_reuseFailAlloc_1291_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1291_, 0, v___x_1287_);
lean_ctor_set(v_reuseFailAlloc_1291_, 1, v_trace_1214_);
lean_ctor_set(v_reuseFailAlloc_1291_, 2, v_buildTime_1215_);
lean_ctor_set_uint8(v_reuseFailAlloc_1291_, sizeof(void*)*3, v_action_1211_);
lean_ctor_set_uint8(v_reuseFailAlloc_1291_, sizeof(void*)*3 + 1, v_wantsRebuild_1212_);
lean_ctor_set_uint8(v_reuseFailAlloc_1291_, sizeof(void*)*3 + 2, v_canceled_1213_);
v___x_1289_ = v_reuseFailAlloc_1291_;
goto v_reusejp_1288_;
}
v_reusejp_1288_:
{
lean_object* v___x_1290_; 
v___x_1290_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1290_, 0, v___x_1286_);
lean_ctor_set(v___x_1290_, 1, v___x_1289_);
return v___x_1290_;
}
}
}
v___jp_1219_:
{
lean_object* v___x_1221_; lean_object* v_log_1222_; uint8_t v_action_1223_; uint8_t v_wantsRebuild_1224_; uint8_t v_canceled_1225_; lean_object* v_trace_1226_; lean_object* v_buildTime_1227_; lean_object* v___x_1229_; uint8_t v_isShared_1230_; uint8_t v_isSharedCheck_1266_; 
v___x_1221_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__1));
v_log_1222_ = lean_ctor_get(v_a_1220_, 0);
v_action_1223_ = lean_ctor_get_uint8(v_a_1220_, sizeof(void*)*3);
v_wantsRebuild_1224_ = lean_ctor_get_uint8(v_a_1220_, sizeof(void*)*3 + 1);
v_canceled_1225_ = lean_ctor_get_uint8(v_a_1220_, sizeof(void*)*3 + 2);
v_trace_1226_ = lean_ctor_get(v_a_1220_, 1);
v_buildTime_1227_ = lean_ctor_get(v_a_1220_, 2);
v_isSharedCheck_1266_ = !lean_is_exclusive(v_a_1220_);
if (v_isSharedCheck_1266_ == 0)
{
v___x_1229_ = v_a_1220_;
v_isShared_1230_ = v_isSharedCheck_1266_;
goto v_resetjp_1228_;
}
else
{
lean_inc(v_buildTime_1227_);
lean_inc(v_trace_1226_);
lean_inc(v_log_1222_);
lean_dec(v_a_1220_);
v___x_1229_ = lean_box(0);
v_isShared_1230_ = v_isSharedCheck_1266_;
goto v_resetjp_1228_;
}
v_resetjp_1228_:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; lean_object* v___x_1233_; lean_object* v___x_1234_; lean_object* v___x_1235_; lean_object* v___x_1236_; lean_object* v___x_1237_; lean_object* v___x_1238_; uint8_t v___x_1239_; lean_object* v___x_1240_; lean_object* v___x_1241_; 
v___x_1231_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__2));
v___x_1232_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__5));
v___x_1233_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7);
v___x_1234_ = lean_array_push(v___x_1233_, v___y_1078_);
v___x_1235_ = lean_array_push(v___x_1234_, v___x_1232_);
v___x_1236_ = lean_array_push(v___x_1235_, v___x_1218_);
v___x_1237_ = lean_box(0);
v___x_1238_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__8));
v___x_1239_ = 0;
v___x_1240_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_1240_, 0, v___x_1221_);
lean_ctor_set(v___x_1240_, 1, v___x_1231_);
lean_ctor_set(v___x_1240_, 2, v___x_1236_);
lean_ctor_set(v___x_1240_, 3, v___x_1237_);
lean_ctor_set(v___x_1240_, 4, v___x_1238_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5, v___x_1081_);
lean_ctor_set_uint8(v___x_1240_, sizeof(void*)*5 + 1, v___x_1239_);
v___x_1241_ = l_Lake_proc(v___x_1240_, v___x_1239_, v___x_1237_, v_log_1222_);
if (lean_ptr_tag(v___x_1241_) == 0)
{
lean_object* v_a_1242_; lean_object* v_a_1243_; lean_object* v___x_1245_; uint8_t v_isShared_1246_; uint8_t v_isSharedCheck_1253_; 
v_a_1242_ = lean_ctor_get(v___x_1241_, 0);
v_a_1243_ = lean_ctor_get(v___x_1241_, 1);
v_isSharedCheck_1253_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1253_ == 0)
{
v___x_1245_ = v___x_1241_;
v_isShared_1246_ = v_isSharedCheck_1253_;
goto v_resetjp_1244_;
}
else
{
lean_inc(v_a_1243_);
lean_inc(v_a_1242_);
lean_dec(v___x_1241_);
v___x_1245_ = lean_box(0);
v_isShared_1246_ = v_isSharedCheck_1253_;
goto v_resetjp_1244_;
}
v_resetjp_1244_:
{
lean_object* v___x_1248_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v_a_1243_);
v___x_1248_ = v___x_1229_;
goto v_reusejp_1247_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v_a_1243_);
lean_ctor_set(v_reuseFailAlloc_1252_, 1, v_trace_1226_);
lean_ctor_set(v_reuseFailAlloc_1252_, 2, v_buildTime_1227_);
lean_ctor_set_uint8(v_reuseFailAlloc_1252_, sizeof(void*)*3, v_action_1223_);
lean_ctor_set_uint8(v_reuseFailAlloc_1252_, sizeof(void*)*3 + 1, v_wantsRebuild_1224_);
lean_ctor_set_uint8(v_reuseFailAlloc_1252_, sizeof(void*)*3 + 2, v_canceled_1225_);
v___x_1248_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1247_;
}
v_reusejp_1247_:
{
lean_object* v___x_1250_; 
if (v_isShared_1246_ == 0)
{
lean_ctor_set(v___x_1245_, 1, v___x_1248_);
v___x_1250_ = v___x_1245_;
goto v_reusejp_1249_;
}
else
{
lean_object* v_reuseFailAlloc_1251_; 
v_reuseFailAlloc_1251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1251_, 0, v_a_1242_);
lean_ctor_set(v_reuseFailAlloc_1251_, 1, v___x_1248_);
v___x_1250_ = v_reuseFailAlloc_1251_;
goto v_reusejp_1249_;
}
v_reusejp_1249_:
{
return v___x_1250_;
}
}
}
}
else
{
lean_object* v_a_1254_; lean_object* v_a_1255_; lean_object* v___x_1257_; uint8_t v_isShared_1258_; uint8_t v_isSharedCheck_1265_; 
v_a_1254_ = lean_ctor_get(v___x_1241_, 0);
v_a_1255_ = lean_ctor_get(v___x_1241_, 1);
v_isSharedCheck_1265_ = !lean_is_exclusive(v___x_1241_);
if (v_isSharedCheck_1265_ == 0)
{
v___x_1257_ = v___x_1241_;
v_isShared_1258_ = v_isSharedCheck_1265_;
goto v_resetjp_1256_;
}
else
{
lean_inc(v_a_1255_);
lean_inc(v_a_1254_);
lean_dec(v___x_1241_);
v___x_1257_ = lean_box(0);
v_isShared_1258_ = v_isSharedCheck_1265_;
goto v_resetjp_1256_;
}
v_resetjp_1256_:
{
lean_object* v___x_1260_; 
if (v_isShared_1230_ == 0)
{
lean_ctor_set(v___x_1229_, 0, v_a_1255_);
v___x_1260_ = v___x_1229_;
goto v_reusejp_1259_;
}
else
{
lean_object* v_reuseFailAlloc_1264_; 
v_reuseFailAlloc_1264_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1264_, 0, v_a_1255_);
lean_ctor_set(v_reuseFailAlloc_1264_, 1, v_trace_1226_);
lean_ctor_set(v_reuseFailAlloc_1264_, 2, v_buildTime_1227_);
lean_ctor_set_uint8(v_reuseFailAlloc_1264_, sizeof(void*)*3, v_action_1223_);
lean_ctor_set_uint8(v_reuseFailAlloc_1264_, sizeof(void*)*3 + 1, v_wantsRebuild_1224_);
lean_ctor_set_uint8(v_reuseFailAlloc_1264_, sizeof(void*)*3 + 2, v_canceled_1225_);
v___x_1260_ = v_reuseFailAlloc_1264_;
goto v_reusejp_1259_;
}
v_reusejp_1259_:
{
lean_object* v___x_1262_; 
if (v_isShared_1258_ == 0)
{
lean_ctor_set(v___x_1257_, 1, v___x_1260_);
v___x_1262_ = v___x_1257_;
goto v_reusejp_1261_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v_a_1254_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v___x_1260_);
v___x_1262_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1261_;
}
v_reusejp_1261_:
{
return v___x_1262_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1297_; uint8_t v_isShared_1298_; uint8_t v_isSharedCheck_1309_; 
lean_inc(v_buildTime_1215_);
lean_inc_ref(v_trace_1214_);
lean_inc_ref(v_log_1210_);
lean_dec_ref(v___y_1084_);
lean_dec_ref(v___x_1082_);
lean_dec_ref(v_oFiles_1079_);
lean_dec_ref(v___y_1078_);
v_isSharedCheck_1309_ = !lean_is_exclusive(v___y_1089_);
if (v_isSharedCheck_1309_ == 0)
{
lean_object* v_unused_1310_; lean_object* v_unused_1311_; lean_object* v_unused_1312_; 
v_unused_1310_ = lean_ctor_get(v___y_1089_, 2);
lean_dec(v_unused_1310_);
v_unused_1311_ = lean_ctor_get(v___y_1089_, 1);
lean_dec(v_unused_1311_);
v_unused_1312_ = lean_ctor_get(v___y_1089_, 0);
lean_dec(v_unused_1312_);
v___x_1297_ = v___y_1089_;
v_isShared_1298_ = v_isSharedCheck_1309_;
goto v_resetjp_1296_;
}
else
{
lean_dec(v___y_1089_);
v___x_1297_ = lean_box(0);
v_isShared_1298_ = v_isSharedCheck_1309_;
goto v_resetjp_1296_;
}
v_resetjp_1296_:
{
lean_object* v_a_1299_; lean_object* v___x_1300_; uint8_t v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1306_; 
v_a_1299_ = lean_ctor_get(v___x_1216_, 0);
lean_inc(v_a_1299_);
lean_dec_ref_known(v___x_1216_, 1);
v___x_1300_ = lean_io_error_to_string(v_a_1299_);
v___x_1301_ = 3;
v___x_1302_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1302_, 0, v___x_1300_);
lean_ctor_set_uint8(v___x_1302_, sizeof(void*)*1, v___x_1301_);
v___x_1303_ = lean_array_get_size(v_log_1210_);
v___x_1304_ = lean_array_push(v_log_1210_, v___x_1302_);
if (v_isShared_1298_ == 0)
{
lean_ctor_set(v___x_1297_, 0, v___x_1304_);
v___x_1306_ = v___x_1297_;
goto v_reusejp_1305_;
}
else
{
lean_object* v_reuseFailAlloc_1308_; 
v_reuseFailAlloc_1308_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1308_, 0, v___x_1304_);
lean_ctor_set(v_reuseFailAlloc_1308_, 1, v_trace_1214_);
lean_ctor_set(v_reuseFailAlloc_1308_, 2, v_buildTime_1215_);
lean_ctor_set_uint8(v_reuseFailAlloc_1308_, sizeof(void*)*3, v_action_1211_);
lean_ctor_set_uint8(v_reuseFailAlloc_1308_, sizeof(void*)*3 + 1, v_wantsRebuild_1212_);
lean_ctor_set_uint8(v_reuseFailAlloc_1308_, sizeof(void*)*3 + 2, v_canceled_1213_);
v___x_1306_ = v_reuseFailAlloc_1308_;
goto v_reusejp_1305_;
}
v_reusejp_1305_:
{
lean_object* v___x_1307_; 
v___x_1307_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1307_, 0, v___x_1303_);
lean_ctor_set(v___x_1307_, 1, v___x_1306_);
return v___x_1307_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___boxed(lean_object* v_bootstrap_1313_, lean_object* v___y_1314_, lean_object* v_oFiles_1315_, lean_object* v_shouldExport_1316_, lean_object* v___x_1317_, lean_object* v___x_1318_, lean_object* v___x_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_, lean_object* v___y_1325_, lean_object* v___y_1326_){
_start:
{
uint8_t v_bootstrap_boxed_1327_; uint8_t v_shouldExport_boxed_1328_; uint8_t v___x_170201__boxed_1329_; size_t v___x_170203__boxed_1330_; lean_object* v_res_1331_; 
v_bootstrap_boxed_1327_ = lean_unbox(v_bootstrap_1313_);
v_shouldExport_boxed_1328_ = lean_unbox(v_shouldExport_1316_);
v___x_170201__boxed_1329_ = lean_unbox(v___x_1317_);
v___x_170203__boxed_1330_ = lean_unbox_usize(v___x_1319_);
lean_dec(v___x_1319_);
v_res_1331_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4(v_bootstrap_boxed_1327_, v___y_1314_, v_oFiles_1315_, v_shouldExport_boxed_1328_, v___x_170201__boxed_1329_, v___x_1318_, v___x_170203__boxed_1330_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_);
lean_dec_ref(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec(v___y_1321_);
return v_res_1331_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5(uint8_t v_bootstrap_1333_, lean_object* v___y_1334_, uint8_t v_shouldExport_1335_, uint8_t v___x_1336_, lean_object* v___x_1337_, size_t v___x_1338_, lean_object* v_oFiles_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___y_1351_; uint8_t v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1347_ = lean_box(v_bootstrap_1333_);
v___x_1348_ = lean_box(v_shouldExport_1335_);
v___x_1349_ = lean_box(v___x_1336_);
v___x_1350_ = lean_box_usize(v___x_1338_);
lean_inc_ref(v___y_1334_);
v___y_1351_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___boxed), 14, 7);
lean_closure_set(v___y_1351_, 0, v___x_1347_);
lean_closure_set(v___y_1351_, 1, v___y_1334_);
lean_closure_set(v___y_1351_, 2, v_oFiles_1339_);
lean_closure_set(v___y_1351_, 3, v___x_1348_);
lean_closure_set(v___y_1351_, 4, v___x_1349_);
lean_closure_set(v___y_1351_, 5, v___x_1337_);
lean_closure_set(v___y_1351_, 6, v___x_1350_);
v___x_1352_ = 0;
v___x_1353_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___closed__0));
v___x_1354_ = l_Lake_buildArtifactUnlessUpToDate(v___y_1334_, v___y_1351_, v___x_1352_, v___x_1353_, v___x_1336_, v___x_1352_, v___x_1352_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
if (lean_ptr_tag(v___x_1354_) == 0)
{
lean_object* v_a_1355_; lean_object* v_a_1356_; lean_object* v___x_1358_; uint8_t v_isShared_1359_; uint8_t v_isSharedCheck_1364_; 
v_a_1355_ = lean_ctor_get(v___x_1354_, 0);
v_a_1356_ = lean_ctor_get(v___x_1354_, 1);
v_isSharedCheck_1364_ = !lean_is_exclusive(v___x_1354_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1358_ = v___x_1354_;
v_isShared_1359_ = v_isSharedCheck_1364_;
goto v_resetjp_1357_;
}
else
{
lean_inc(v_a_1356_);
lean_inc(v_a_1355_);
lean_dec(v___x_1354_);
v___x_1358_ = lean_box(0);
v_isShared_1359_ = v_isSharedCheck_1364_;
goto v_resetjp_1357_;
}
v_resetjp_1357_:
{
lean_object* v_path_1360_; lean_object* v___x_1362_; 
v_path_1360_ = lean_ctor_get(v_a_1355_, 1);
lean_inc_ref(v_path_1360_);
lean_dec(v_a_1355_);
if (v_isShared_1359_ == 0)
{
lean_ctor_set(v___x_1358_, 0, v_path_1360_);
v___x_1362_ = v___x_1358_;
goto v_reusejp_1361_;
}
else
{
lean_object* v_reuseFailAlloc_1363_; 
v_reuseFailAlloc_1363_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1363_, 0, v_path_1360_);
lean_ctor_set(v_reuseFailAlloc_1363_, 1, v_a_1356_);
v___x_1362_ = v_reuseFailAlloc_1363_;
goto v_reusejp_1361_;
}
v_reusejp_1361_:
{
return v___x_1362_;
}
}
}
else
{
lean_object* v_a_1365_; lean_object* v_a_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1373_; 
v_a_1365_ = lean_ctor_get(v___x_1354_, 0);
v_a_1366_ = lean_ctor_get(v___x_1354_, 1);
v_isSharedCheck_1373_ = !lean_is_exclusive(v___x_1354_);
if (v_isSharedCheck_1373_ == 0)
{
v___x_1368_ = v___x_1354_;
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_a_1366_);
lean_inc(v_a_1365_);
lean_dec(v___x_1354_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1373_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1371_; 
if (v_isShared_1369_ == 0)
{
v___x_1371_ = v___x_1368_;
goto v_reusejp_1370_;
}
else
{
lean_object* v_reuseFailAlloc_1372_; 
v_reuseFailAlloc_1372_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1372_, 0, v_a_1365_);
lean_ctor_set(v_reuseFailAlloc_1372_, 1, v_a_1366_);
v___x_1371_ = v_reuseFailAlloc_1372_;
goto v_reusejp_1370_;
}
v_reusejp_1370_:
{
return v___x_1371_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___boxed(lean_object* v_bootstrap_1374_, lean_object* v___y_1375_, lean_object* v_shouldExport_1376_, lean_object* v___x_1377_, lean_object* v___x_1378_, lean_object* v___x_1379_, lean_object* v_oFiles_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_){
_start:
{
uint8_t v_bootstrap_boxed_1388_; uint8_t v_shouldExport_boxed_1389_; uint8_t v___x_170614__boxed_1390_; size_t v___x_170616__boxed_1391_; lean_object* v_res_1392_; 
v_bootstrap_boxed_1388_ = lean_unbox(v_bootstrap_1374_);
v_shouldExport_boxed_1389_ = lean_unbox(v_shouldExport_1376_);
v___x_170614__boxed_1390_ = lean_unbox(v___x_1377_);
v___x_170616__boxed_1391_ = lean_unbox_usize(v___x_1379_);
lean_dec(v___x_1379_);
v_res_1392_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5(v_bootstrap_boxed_1388_, v___y_1375_, v_shouldExport_boxed_1389_, v___x_170614__boxed_1390_, v___x_1378_, v___x_170616__boxed_1391_, v_oFiles_1380_, v___y_1381_, v___y_1382_, v___y_1383_, v___y_1384_, v___y_1385_, v___y_1386_);
lean_dec_ref(v___y_1385_);
lean_dec_ref(v___y_1384_);
lean_dec(v___y_1383_);
lean_dec(v___y_1382_);
return v_res_1392_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6(lean_object* v_config_1397_, lean_object* v_config_1398_, uint8_t v_shouldExport_1399_, uint8_t v___x_1400_, lean_object* v___x_1401_, lean_object* v___x_1402_, lean_object* v___x_1403_, lean_object* v___x_1404_, lean_object* v___f_1405_, lean_object* v_dir_1406_, lean_object* v_self_1407_, lean_object* v___x_1408_, lean_object* v___f_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_, lean_object* v___y_1415_){
_start:
{
size_t v___y_1418_; uint8_t v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v_a_1438_; lean_object* v_a_1439_; lean_object* v___x_1482_; 
lean_inc_ref(v___y_1410_);
lean_inc_ref(v___y_1414_);
lean_inc_ref(v___y_1413_);
lean_inc(v___y_1412_);
lean_inc(v___x_1403_);
v___x_1482_ = lean_apply_7(v___y_1410_, v___x_1408_, v___x_1403_, v___y_1412_, v___y_1413_, v___y_1414_, v___y_1415_, lean_box(0));
if (lean_ptr_tag(v___x_1482_) == 0)
{
lean_object* v_a_1483_; lean_object* v_a_1484_; lean_object* v___x_1485_; 
v_a_1483_ = lean_ctor_get(v___x_1482_, 0);
lean_inc(v_a_1483_);
v_a_1484_ = lean_ctor_get(v___x_1482_, 1);
lean_inc(v_a_1484_);
lean_dec_ref_known(v___x_1482_, 2);
v___x_1485_ = l_Lake_Job_await___redArg(v_a_1483_, v_a_1484_);
if (lean_ptr_tag(v___x_1485_) == 0)
{
lean_object* v_a_1486_; lean_object* v_a_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; uint8_t v___x_1491_; 
v_a_1486_ = lean_ctor_get(v___x_1485_, 0);
lean_inc(v_a_1486_);
v_a_1487_ = lean_ctor_get(v___x_1485_, 1);
lean_inc(v_a_1487_);
lean_dec_ref_known(v___x_1485_, 2);
v___x_1488_ = lean_unsigned_to_nat(0u);
v___x_1489_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__2));
v___x_1490_ = lean_array_get_size(v_a_1486_);
v___x_1491_ = lean_nat_dec_lt(v___x_1488_, v___x_1490_);
if (v___x_1491_ == 0)
{
lean_dec(v_a_1486_);
lean_dec_ref(v___f_1409_);
v_a_1438_ = v___x_1489_;
v_a_1439_ = v_a_1487_;
goto v___jp_1437_;
}
else
{
size_t v___x_1492_; size_t v___x_1493_; lean_object* v___x_169961__overap_1494_; lean_object* v___x_1495_; 
v___x_1492_ = ((size_t)0ULL);
v___x_1493_ = lean_usize_of_nat(v___x_1490_);
lean_inc_ref(v___x_1404_);
v___x_169961__overap_1494_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold(lean_box(0), lean_box(0), lean_box(0), v___x_1404_, v___f_1409_, v_a_1486_, v___x_1492_, v___x_1493_, v___x_1489_);
lean_inc_ref(v___y_1414_);
lean_inc_ref(v___y_1413_);
lean_inc(v___y_1412_);
lean_inc(v___x_1403_);
lean_inc_ref(v___y_1410_);
v___x_1495_ = lean_apply_7(v___x_169961__overap_1494_, v___y_1410_, v___x_1403_, v___y_1412_, v___y_1413_, v___y_1414_, v_a_1487_, lean_box(0));
if (lean_ptr_tag(v___x_1495_) == 0)
{
lean_object* v_a_1496_; lean_object* v_a_1497_; 
v_a_1496_ = lean_ctor_get(v___x_1495_, 0);
lean_inc(v_a_1496_);
v_a_1497_ = lean_ctor_get(v___x_1495_, 1);
lean_inc(v_a_1497_);
lean_dec_ref_known(v___x_1495_, 2);
v_a_1438_ = v_a_1496_;
v_a_1439_ = v_a_1497_;
goto v___jp_1437_;
}
else
{
lean_object* v_a_1498_; lean_object* v_a_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1506_; 
lean_dec_ref(v___y_1410_);
lean_dec_ref(v_self_1407_);
lean_dec_ref(v_dir_1406_);
lean_dec_ref(v___f_1405_);
lean_dec_ref(v___x_1404_);
lean_dec(v___x_1403_);
lean_dec(v___x_1402_);
lean_dec_ref(v___x_1401_);
lean_dec_ref(v_config_1397_);
v_a_1498_ = lean_ctor_get(v___x_1495_, 0);
v_a_1499_ = lean_ctor_get(v___x_1495_, 1);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1495_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1501_ = v___x_1495_;
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_a_1499_);
lean_inc(v_a_1498_);
lean_dec(v___x_1495_);
v___x_1501_ = lean_box(0);
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
v_resetjp_1500_:
{
lean_object* v___x_1504_; 
if (v_isShared_1502_ == 0)
{
v___x_1504_ = v___x_1501_;
goto v_reusejp_1503_;
}
else
{
lean_object* v_reuseFailAlloc_1505_; 
v_reuseFailAlloc_1505_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1505_, 0, v_a_1498_);
lean_ctor_set(v_reuseFailAlloc_1505_, 1, v_a_1499_);
v___x_1504_ = v_reuseFailAlloc_1505_;
goto v_reusejp_1503_;
}
v_reusejp_1503_:
{
return v___x_1504_;
}
}
}
}
}
else
{
lean_object* v_a_1507_; lean_object* v_a_1508_; lean_object* v___x_1510_; uint8_t v_isShared_1511_; uint8_t v_isSharedCheck_1515_; 
lean_dec_ref(v___y_1410_);
lean_dec_ref(v___f_1409_);
lean_dec_ref(v_self_1407_);
lean_dec_ref(v_dir_1406_);
lean_dec_ref(v___f_1405_);
lean_dec_ref(v___x_1404_);
lean_dec(v___x_1403_);
lean_dec(v___x_1402_);
lean_dec_ref(v___x_1401_);
lean_dec_ref(v_config_1397_);
v_a_1507_ = lean_ctor_get(v___x_1485_, 0);
v_a_1508_ = lean_ctor_get(v___x_1485_, 1);
v_isSharedCheck_1515_ = !lean_is_exclusive(v___x_1485_);
if (v_isSharedCheck_1515_ == 0)
{
v___x_1510_ = v___x_1485_;
v_isShared_1511_ = v_isSharedCheck_1515_;
goto v_resetjp_1509_;
}
else
{
lean_inc(v_a_1508_);
lean_inc(v_a_1507_);
lean_dec(v___x_1485_);
v___x_1510_ = lean_box(0);
v_isShared_1511_ = v_isSharedCheck_1515_;
goto v_resetjp_1509_;
}
v_resetjp_1509_:
{
lean_object* v___x_1513_; 
if (v_isShared_1511_ == 0)
{
v___x_1513_ = v___x_1510_;
goto v_reusejp_1512_;
}
else
{
lean_object* v_reuseFailAlloc_1514_; 
v_reuseFailAlloc_1514_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1514_, 0, v_a_1507_);
lean_ctor_set(v_reuseFailAlloc_1514_, 1, v_a_1508_);
v___x_1513_ = v_reuseFailAlloc_1514_;
goto v_reusejp_1512_;
}
v_reusejp_1512_:
{
return v___x_1513_;
}
}
}
}
else
{
lean_object* v_a_1516_; lean_object* v_a_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1524_; 
lean_dec_ref(v___y_1410_);
lean_dec_ref(v___f_1409_);
lean_dec_ref(v_self_1407_);
lean_dec_ref(v_dir_1406_);
lean_dec_ref(v___f_1405_);
lean_dec_ref(v___x_1404_);
lean_dec(v___x_1403_);
lean_dec(v___x_1402_);
lean_dec_ref(v___x_1401_);
lean_dec_ref(v_config_1397_);
v_a_1516_ = lean_ctor_get(v___x_1482_, 0);
v_a_1517_ = lean_ctor_get(v___x_1482_, 1);
v_isSharedCheck_1524_ = !lean_is_exclusive(v___x_1482_);
if (v_isSharedCheck_1524_ == 0)
{
v___x_1519_ = v___x_1482_;
v_isShared_1520_ = v_isSharedCheck_1524_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_a_1517_);
lean_inc(v_a_1516_);
lean_dec(v___x_1482_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1524_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
lean_object* v___x_1522_; 
if (v_isShared_1520_ == 0)
{
v___x_1522_ = v___x_1519_;
goto v_reusejp_1521_;
}
else
{
lean_object* v_reuseFailAlloc_1523_; 
v_reuseFailAlloc_1523_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1523_, 0, v_a_1516_);
lean_ctor_set(v_reuseFailAlloc_1523_, 1, v_a_1517_);
v___x_1522_ = v_reuseFailAlloc_1523_;
goto v_reusejp_1521_;
}
v_reusejp_1521_:
{
return v___x_1522_;
}
}
}
v___jp_1417_:
{
lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___f_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; 
v___x_1424_ = lean_box(v___y_1419_);
v___x_1425_ = lean_box(v_shouldExport_1399_);
v___x_1426_ = lean_box(v___x_1400_);
v___x_1427_ = lean_box_usize(v___y_1418_);
v___f_1428_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___boxed), 14, 6);
lean_closure_set(v___f_1428_, 0, v___x_1424_);
lean_closure_set(v___f_1428_, 1, v___y_1423_);
lean_closure_set(v___f_1428_, 2, v___x_1425_);
lean_closure_set(v___f_1428_, 3, v___x_1426_);
lean_closure_set(v___f_1428_, 4, v___x_1401_);
lean_closure_set(v___f_1428_, 5, v___x_1427_);
v___x_1429_ = l_Array_append___redArg(v___y_1422_, v___y_1421_);
lean_dec_ref(v___y_1421_);
v___x_1430_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__0));
v___x_1431_ = l_Lake_Job_collectArray___redArg(v___x_1429_, v___x_1430_);
lean_dec_ref(v___x_1429_);
v___x_1432_ = lean_unsigned_to_nat(0u);
v___x_1433_ = 0;
v___x_1434_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1);
v___x_1435_ = l_Lake_Job_mapM___redArg(v___x_1402_, v___x_1431_, v___f_1428_, v___x_1432_, v___x_1433_, v___y_1410_, v___x_1403_, v___y_1412_, v___y_1413_, v___y_1414_, v___x_1434_);
lean_dec(v___x_1403_);
v___x_1436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1436_, 0, v___x_1435_);
lean_ctor_set(v___x_1436_, 1, v___y_1420_);
return v___x_1436_;
}
v___jp_1437_:
{
lean_object* v_toLeanConfig_1440_; lean_object* v_toLeanConfig_1441_; uint8_t v_bootstrap_1442_; lean_object* v_buildDir_1443_; lean_object* v_nativeLibDir_1444_; lean_object* v_moreLinkObjs_1445_; lean_object* v_moreLinkObjs_1446_; lean_object* v___x_1447_; size_t v_sz_1448_; size_t v___x_1449_; lean_object* v___x_169919__overap_1450_; lean_object* v___x_1451_; 
v_toLeanConfig_1440_ = lean_ctor_get(v_config_1397_, 1);
lean_inc_ref(v_toLeanConfig_1440_);
v_toLeanConfig_1441_ = lean_ctor_get(v_config_1398_, 0);
v_bootstrap_1442_ = lean_ctor_get_uint8(v_config_1397_, sizeof(void*)*29);
v_buildDir_1443_ = lean_ctor_get(v_config_1397_, 5);
lean_inc_ref(v_buildDir_1443_);
v_nativeLibDir_1444_ = lean_ctor_get(v_config_1397_, 7);
lean_inc_ref(v_nativeLibDir_1444_);
lean_dec_ref(v_config_1397_);
v_moreLinkObjs_1445_ = lean_ctor_get(v_toLeanConfig_1440_, 6);
lean_inc_ref(v_moreLinkObjs_1445_);
lean_dec_ref(v_toLeanConfig_1440_);
v_moreLinkObjs_1446_ = lean_ctor_get(v_toLeanConfig_1441_, 6);
v___x_1447_ = l_Array_append___redArg(v_moreLinkObjs_1445_, v_moreLinkObjs_1446_);
v_sz_1448_ = lean_array_size(v___x_1447_);
v___x_1449_ = ((size_t)0ULL);
v___x_169919__overap_1450_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map(lean_box(0), lean_box(0), lean_box(0), v___x_1404_, v___f_1405_, v_sz_1448_, v___x_1449_, v___x_1447_);
lean_inc_ref(v___y_1414_);
lean_inc_ref(v___y_1413_);
lean_inc(v___y_1412_);
lean_inc(v___x_1403_);
lean_inc_ref(v___y_1410_);
v___x_1451_ = lean_apply_7(v___x_169919__overap_1450_, v___y_1410_, v___x_1403_, v___y_1412_, v___y_1413_, v___y_1414_, v_a_1439_, lean_box(0));
if (lean_ptr_tag(v___x_1451_) == 0)
{
if (v_shouldExport_1399_ == 0)
{
lean_object* v_a_1452_; lean_object* v_a_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v_a_1452_ = lean_ctor_get(v___x_1451_, 0);
lean_inc(v_a_1452_);
v_a_1453_ = lean_ctor_get(v___x_1451_, 1);
lean_inc(v_a_1453_);
lean_dec_ref_known(v___x_1451_, 2);
v___x_1454_ = l_System_FilePath_normalize(v_buildDir_1443_);
v___x_1455_ = l_Lake_joinRelative(v_dir_1406_, v___x_1454_);
v___x_1456_ = l_System_FilePath_normalize(v_nativeLibDir_1444_);
v___x_1457_ = l_Lake_joinRelative(v___x_1455_, v___x_1456_);
v___x_1458_ = l_Lake_LeanLib_libName(v_self_1407_);
v___x_1459_ = l_Lake_nameToStaticLib(v___x_1458_, v_shouldExport_1399_);
v___x_1460_ = l_Lake_joinRelative(v___x_1457_, v___x_1459_);
v___y_1418_ = v___x_1449_;
v___y_1419_ = v_bootstrap_1442_;
v___y_1420_ = v_a_1453_;
v___y_1421_ = v_a_1452_;
v___y_1422_ = v_a_1438_;
v___y_1423_ = v___x_1460_;
goto v___jp_1417_;
}
else
{
lean_object* v_a_1461_; lean_object* v_a_1462_; lean_object* v___x_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___x_1466_; lean_object* v___x_1467_; uint8_t v___x_1468_; lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1472_; 
v_a_1461_ = lean_ctor_get(v___x_1451_, 0);
lean_inc(v_a_1461_);
v_a_1462_ = lean_ctor_get(v___x_1451_, 1);
lean_inc(v_a_1462_);
lean_dec_ref_known(v___x_1451_, 2);
v___x_1463_ = l_System_FilePath_normalize(v_buildDir_1443_);
v___x_1464_ = l_Lake_joinRelative(v_dir_1406_, v___x_1463_);
v___x_1465_ = l_System_FilePath_normalize(v_nativeLibDir_1444_);
v___x_1466_ = l_Lake_joinRelative(v___x_1464_, v___x_1465_);
v___x_1467_ = l_Lake_LeanLib_libName(v_self_1407_);
v___x_1468_ = 0;
v___x_1469_ = l_Lake_nameToStaticLib(v___x_1467_, v___x_1468_);
v___x_1470_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__1));
v___x_1471_ = l_System_FilePath_addExtension(v___x_1469_, v___x_1470_);
v___x_1472_ = l_Lake_joinRelative(v___x_1466_, v___x_1471_);
v___y_1418_ = v___x_1449_;
v___y_1419_ = v_bootstrap_1442_;
v___y_1420_ = v_a_1462_;
v___y_1421_ = v_a_1461_;
v___y_1422_ = v_a_1438_;
v___y_1423_ = v___x_1472_;
goto v___jp_1417_;
}
}
else
{
lean_object* v_a_1473_; lean_object* v_a_1474_; lean_object* v___x_1476_; uint8_t v_isShared_1477_; uint8_t v_isSharedCheck_1481_; 
lean_dec_ref(v_nativeLibDir_1444_);
lean_dec_ref(v_buildDir_1443_);
lean_dec_ref(v_a_1438_);
lean_dec_ref(v___y_1410_);
lean_dec_ref(v_self_1407_);
lean_dec_ref(v_dir_1406_);
lean_dec(v___x_1403_);
lean_dec(v___x_1402_);
lean_dec_ref(v___x_1401_);
v_a_1473_ = lean_ctor_get(v___x_1451_, 0);
v_a_1474_ = lean_ctor_get(v___x_1451_, 1);
v_isSharedCheck_1481_ = !lean_is_exclusive(v___x_1451_);
if (v_isSharedCheck_1481_ == 0)
{
v___x_1476_ = v___x_1451_;
v_isShared_1477_ = v_isSharedCheck_1481_;
goto v_resetjp_1475_;
}
else
{
lean_inc(v_a_1474_);
lean_inc(v_a_1473_);
lean_dec(v___x_1451_);
v___x_1476_ = lean_box(0);
v_isShared_1477_ = v_isSharedCheck_1481_;
goto v_resetjp_1475_;
}
v_resetjp_1475_:
{
lean_object* v___x_1479_; 
if (v_isShared_1477_ == 0)
{
v___x_1479_ = v___x_1476_;
goto v_reusejp_1478_;
}
else
{
lean_object* v_reuseFailAlloc_1480_; 
v_reuseFailAlloc_1480_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1480_, 0, v_a_1473_);
lean_ctor_set(v_reuseFailAlloc_1480_, 1, v_a_1474_);
v___x_1479_ = v_reuseFailAlloc_1480_;
goto v_reusejp_1478_;
}
v_reusejp_1478_:
{
return v___x_1479_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___boxed(lean_object** _args){
lean_object* v_config_1525_ = _args[0];
lean_object* v_config_1526_ = _args[1];
lean_object* v_shouldExport_1527_ = _args[2];
lean_object* v___x_1528_ = _args[3];
lean_object* v___x_1529_ = _args[4];
lean_object* v___x_1530_ = _args[5];
lean_object* v___x_1531_ = _args[6];
lean_object* v___x_1532_ = _args[7];
lean_object* v___f_1533_ = _args[8];
lean_object* v_dir_1534_ = _args[9];
lean_object* v_self_1535_ = _args[10];
lean_object* v___x_1536_ = _args[11];
lean_object* v___f_1537_ = _args[12];
lean_object* v___y_1538_ = _args[13];
lean_object* v___y_1539_ = _args[14];
lean_object* v___y_1540_ = _args[15];
lean_object* v___y_1541_ = _args[16];
lean_object* v___y_1542_ = _args[17];
lean_object* v___y_1543_ = _args[18];
lean_object* v___y_1544_ = _args[19];
_start:
{
uint8_t v_shouldExport_boxed_1545_; uint8_t v___x_170712__boxed_1546_; lean_object* v_res_1547_; 
v_shouldExport_boxed_1545_ = lean_unbox(v_shouldExport_1527_);
v___x_170712__boxed_1546_ = lean_unbox(v___x_1528_);
v_res_1547_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6(v_config_1525_, v_config_1526_, v_shouldExport_boxed_1545_, v___x_170712__boxed_1546_, v___x_1529_, v___x_1530_, v___x_1531_, v___x_1532_, v___f_1533_, v_dir_1534_, v_self_1535_, v___x_1536_, v___f_1537_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_);
lean_dec_ref(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec(v___y_1539_);
lean_dec(v_config_1526_);
return v_res_1547_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic(lean_object* v_self_1551_, uint8_t v_shouldExport_1552_, lean_object* v_a_1553_, lean_object* v_a_1554_, lean_object* v_a_1555_, lean_object* v_a_1556_, lean_object* v_a_1557_, lean_object* v_a_1558_){
_start:
{
lean_object* v___x_1560_; lean_object* v_toApplicative_1561_; lean_object* v_toBind_1562_; lean_object* v_toFunctor_1563_; lean_object* v_toPure_1564_; lean_object* v___f_1565_; lean_object* v___f_1566_; lean_object* v___f_1567_; lean_object* v___f_1568_; lean_object* v___x_1569_; lean_object* v___f_1570_; lean_object* v___x_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v_toBuildConfig_1578_; lean_object* v_registeredJobs_1579_; uint8_t v_verbosity_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___f_1583_; lean_object* v___x_1584_; lean_object* v___x_1585_; lean_object* v___x_1586_; uint8_t v___x_1587_; uint8_t v___x_1588_; lean_object* v___y_1590_; 
v___x_1560_ = l_instMonadBaseIO;
v_toApplicative_1561_ = lean_ctor_get(v___x_1560_, 0);
v_toBind_1562_ = lean_ctor_get(v___x_1560_, 1);
v_toFunctor_1563_ = lean_ctor_get(v_toApplicative_1561_, 0);
v_toPure_1564_ = lean_ctor_get(v_toApplicative_1561_, 1);
lean_inc_n(v_toBind_1562_, 3);
lean_inc_n(v_toPure_1564_, 5);
v___f_1565_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__1), 7, 2);
lean_closure_set(v___f_1565_, 0, v_toPure_1564_);
lean_closure_set(v___f_1565_, 1, v_toBind_1562_);
v___f_1566_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__3), 7, 2);
lean_closure_set(v___f_1566_, 0, v_toPure_1564_);
lean_closure_set(v___f_1566_, 1, v_toBind_1562_);
lean_inc_ref(v___f_1565_);
v___f_1567_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__5), 7, 2);
lean_closure_set(v___f_1567_, 0, v_toPure_1564_);
lean_closure_set(v___f_1567_, 1, v___f_1565_);
lean_inc_ref_n(v_toFunctor_1563_, 2);
v___f_1568_ = lean_alloc_closure((void*)(l_Lake_EStateT_instMonad___redArg___lam__9), 8, 3);
lean_closure_set(v___f_1568_, 0, v_toFunctor_1563_);
lean_closure_set(v___f_1568_, 1, v_toPure_1564_);
lean_closure_set(v___f_1568_, 2, v_toBind_1562_);
v___x_1569_ = l_Lake_EStateT_instFunctor___redArg(v_toFunctor_1563_);
v___f_1570_ = lean_alloc_closure((void*)(l_Lake_EStateT_instPure___redArg___lam__0), 4, 1);
lean_closure_set(v___f_1570_, 0, v_toPure_1564_);
v___x_1571_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_1571_, 0, v___x_1569_);
lean_ctor_set(v___x_1571_, 1, v___f_1570_);
lean_ctor_set(v___x_1571_, 2, v___f_1568_);
lean_ctor_set(v___x_1571_, 3, v___f_1567_);
lean_ctor_set(v___x_1571_, 4, v___f_1566_);
v___x_1572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1572_, 0, v___x_1571_);
lean_ctor_set(v___x_1572_, 1, v___f_1565_);
v___x_1573_ = l_ReaderT_instMonad___redArg(v___x_1572_);
v___x_1574_ = l_ReaderT_instMonad___redArg(v___x_1573_);
v___x_1575_ = l_ReaderT_instMonad___redArg(v___x_1574_);
v___x_1576_ = l_ReaderT_instMonad___redArg(v___x_1575_);
v___x_1577_ = l_Lake_EquipT_instMonad___redArg(v___x_1576_);
v_toBuildConfig_1578_ = lean_ctor_get(v_a_1557_, 0);
v_registeredJobs_1579_ = lean_ctor_get(v_a_1557_, 4);
v_verbosity_1580_ = lean_ctor_get_uint8(v_toBuildConfig_1578_, sizeof(void*)*6 + 4);
v___x_1581_ = l_Lake_instDataKindFilePath;
v___x_1582_ = lean_box(v_shouldExport_1552_);
lean_inc_ref(v___x_1577_);
v___f_1583_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__1___boxed), 11, 2);
lean_closure_set(v___f_1583_, 0, v___x_1582_);
lean_closure_set(v___f_1583_, 1, v___x_1577_);
v___x_1584_ = lean_box(v_verbosity_1580_);
v___x_1585_ = lean_obj_tag_nat(v___x_1584_);
lean_dec(v___x_1584_);
v___x_1586_ = lean_unsigned_to_nat(2u);
v___x_1587_ = lean_nat_dec_eq(v___x_1585_, v___x_1586_);
v___x_1588_ = 1;
if (v___x_1587_ == 0)
{
lean_object* v___x_1636_; 
v___x_1636_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
v___y_1590_ = v___x_1636_;
goto v___jp_1589_;
}
else
{
if (v_shouldExport_1552_ == 0)
{
lean_object* v___x_1637_; 
v___x_1637_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__1));
v___y_1590_ = v___x_1637_;
goto v___jp_1589_;
}
else
{
lean_object* v___x_1638_; 
v___x_1638_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__2));
v___y_1590_ = v___x_1638_;
goto v___jp_1589_;
}
}
v___jp_1589_:
{
lean_object* v_pkg_1591_; lean_object* v_name_1592_; lean_object* v_config_1593_; lean_object* v_keyName_1594_; lean_object* v_dir_1595_; lean_object* v_config_1596_; lean_object* v___f_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v___x_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___f_1609_; uint8_t v___x_1610_; lean_object* v___x_1611_; 
v_pkg_1591_ = lean_ctor_get(v_self_1551_, 0);
v_name_1592_ = lean_ctor_get(v_self_1551_, 1);
v_config_1593_ = lean_ctor_get(v_self_1551_, 2);
lean_inc(v_config_1593_);
v_keyName_1594_ = lean_ctor_get(v_pkg_1591_, 2);
v_dir_1595_ = lean_ctor_get(v_pkg_1591_, 4);
lean_inc_ref(v_dir_1595_);
v_config_1596_ = lean_ctor_get(v_pkg_1591_, 6);
lean_inc_ref(v_config_1596_);
lean_inc_ref_n(v_pkg_1591_, 2);
v___f_1597_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__2___boxed), 10, 2);
lean_closure_set(v___f_1597_, 0, v___x_1581_);
lean_closure_set(v___f_1597_, 1, v_pkg_1591_);
lean_inc_n(v_name_1592_, 2);
v___x_1598_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1592_, v___x_1588_);
v___x_1599_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__0));
v___x_1600_ = lean_string_append(v___x_1598_, v___x_1599_);
v___x_1601_ = lean_string_append(v___x_1600_, v___y_1590_);
v___x_1602_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_keyName_1594_);
v___x_1603_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1603_, 0, v_keyName_1594_);
lean_ctor_set(v___x_1603_, 1, v_name_1592_);
v___x_1604_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
lean_inc_ref(v_self_1551_);
v___x_1605_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1605_, 0, v___x_1603_);
lean_ctor_set(v___x_1605_, 1, v___x_1604_);
lean_ctor_set(v___x_1605_, 2, v_self_1551_);
lean_ctor_set(v___x_1605_, 3, v___x_1602_);
v___x_1606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1606_, 0, v_pkg_1591_);
v___x_1607_ = lean_box(v_shouldExport_1552_);
v___x_1608_ = lean_box(v___x_1588_);
lean_inc_ref(v___x_1577_);
v___f_1609_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___boxed), 20, 13);
lean_closure_set(v___f_1609_, 0, v_config_1596_);
lean_closure_set(v___f_1609_, 1, v_config_1593_);
lean_closure_set(v___f_1609_, 2, v___x_1607_);
lean_closure_set(v___f_1609_, 3, v___x_1608_);
lean_closure_set(v___f_1609_, 4, v___x_1577_);
lean_closure_set(v___f_1609_, 5, v___x_1581_);
lean_closure_set(v___f_1609_, 6, v___x_1606_);
lean_closure_set(v___f_1609_, 7, v___x_1577_);
lean_closure_set(v___f_1609_, 8, v___f_1597_);
lean_closure_set(v___f_1609_, 9, v_dir_1595_);
lean_closure_set(v___f_1609_, 10, v_self_1551_);
lean_closure_set(v___f_1609_, 11, v___x_1605_);
lean_closure_set(v___f_1609_, 12, v___f_1583_);
v___x_1610_ = 0;
v___x_1611_ = l_Lake_ensureJob___redArg(v___x_1581_, v___f_1609_, v_a_1553_, v_a_1554_, v_a_1555_, v_a_1556_, v_a_1557_, v_a_1558_);
if (lean_ptr_tag(v___x_1611_) == 0)
{
lean_object* v_a_1612_; lean_object* v_a_1613_; lean_object* v___x_1615_; uint8_t v_isShared_1616_; uint8_t v_isSharedCheck_1635_; 
v_a_1612_ = lean_ctor_get(v___x_1611_, 0);
v_a_1613_ = lean_ctor_get(v___x_1611_, 1);
v_isSharedCheck_1635_ = !lean_is_exclusive(v___x_1611_);
if (v_isSharedCheck_1635_ == 0)
{
v___x_1615_ = v___x_1611_;
v_isShared_1616_ = v_isSharedCheck_1635_;
goto v_resetjp_1614_;
}
else
{
lean_inc(v_a_1613_);
lean_inc(v_a_1612_);
lean_dec(v___x_1611_);
v___x_1615_ = lean_box(0);
v_isShared_1616_ = v_isSharedCheck_1635_;
goto v_resetjp_1614_;
}
v_resetjp_1614_:
{
lean_object* v_task_1617_; lean_object* v_kind_1618_; lean_object* v___x_1620_; uint8_t v_isShared_1621_; uint8_t v_isSharedCheck_1633_; 
v_task_1617_ = lean_ctor_get(v_a_1612_, 0);
v_kind_1618_ = lean_ctor_get(v_a_1612_, 1);
v_isSharedCheck_1633_ = !lean_is_exclusive(v_a_1612_);
if (v_isSharedCheck_1633_ == 0)
{
lean_object* v_unused_1634_; 
v_unused_1634_ = lean_ctor_get(v_a_1612_, 2);
lean_dec(v_unused_1634_);
v___x_1620_ = v_a_1612_;
v_isShared_1621_ = v_isSharedCheck_1633_;
goto v_resetjp_1619_;
}
else
{
lean_inc(v_kind_1618_);
lean_inc(v_task_1617_);
lean_dec(v_a_1612_);
v___x_1620_ = lean_box(0);
v_isShared_1621_ = v_isSharedCheck_1633_;
goto v_resetjp_1619_;
}
v_resetjp_1619_:
{
lean_object* v_job_1623_; 
if (v_isShared_1621_ == 0)
{
lean_ctor_set(v___x_1620_, 2, v___x_1601_);
v_job_1623_ = v___x_1620_;
goto v_reusejp_1622_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_task_1617_);
lean_ctor_set(v_reuseFailAlloc_1632_, 1, v_kind_1618_);
lean_ctor_set(v_reuseFailAlloc_1632_, 2, v___x_1601_);
v_job_1623_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1622_;
}
v_reusejp_1622_:
{
lean_object* v___x_1624_; lean_object* v___x_1625_; lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1628_; lean_object* v___x_1630_; 
lean_ctor_set_uint8(v_job_1623_, sizeof(void*)*3, v___x_1610_);
v___x_1624_ = lean_st_ref_take(v_registeredJobs_1579_);
lean_inc_ref(v_job_1623_);
v___x_1625_ = l_Lake_Job_toOpaque___redArg(v_job_1623_);
v___x_1626_ = lean_array_push(v___x_1624_, v___x_1625_);
v___x_1627_ = lean_st_ref_put(v_registeredJobs_1579_, v___x_1626_);
v___x_1628_ = l_Lake_Job_renew___redArg(v_job_1623_);
if (v_isShared_1616_ == 0)
{
lean_ctor_set(v___x_1615_, 0, v___x_1628_);
v___x_1630_ = v___x_1615_;
goto v_reusejp_1629_;
}
else
{
lean_object* v_reuseFailAlloc_1631_; 
v_reuseFailAlloc_1631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1631_, 0, v___x_1628_);
lean_ctor_set(v_reuseFailAlloc_1631_, 1, v_a_1613_);
v___x_1630_ = v_reuseFailAlloc_1631_;
goto v_reusejp_1629_;
}
v_reusejp_1629_:
{
return v___x_1630_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1601_);
return v___x_1611_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___boxed(lean_object* v_self_1639_, lean_object* v_shouldExport_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_){
_start:
{
uint8_t v_shouldExport_boxed_1648_; lean_object* v_res_1649_; 
v_shouldExport_boxed_1648_ = lean_unbox(v_shouldExport_1640_);
v_res_1649_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic(v_self_1639_, v_shouldExport_boxed_1648_, v_a_1641_, v_a_1642_, v_a_1643_, v_a_1644_, v_a_1645_, v_a_1646_);
lean_dec_ref(v_a_1645_);
lean_dec_ref(v_a_1644_);
lean_dec(v_a_1643_);
lean_dec(v_a_1642_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_staticFacetConfig_spec__1(uint8_t v_fmt_1650_, lean_object* v_a_1651_){
_start:
{
if (v_fmt_1650_ == 0)
{
return v_a_1651_;
}
else
{
lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; 
v___x_1652_ = l_Lake_mkRelPathString(v_a_1651_);
v___x_1653_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1652_);
v___x_1654_ = l_Lean_Json_compress(v___x_1653_);
return v___x_1654_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_staticFacetConfig_spec__1___boxed(lean_object* v_fmt_1655_, lean_object* v_a_1656_){
_start:
{
uint8_t v_fmt_boxed_1657_; lean_object* v_res_1658_; 
v_fmt_boxed_1657_ = lean_unbox(v_fmt_1655_);
v_res_1658_ = l_Lake_formatQuery___at___00Lake_LeanLib_staticFacetConfig_spec__1(v_fmt_boxed_1657_, v_a_1656_);
return v_res_1658_;
}
}
static lean_object* _init_l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__2(void){
_start:
{
uint8_t v___x_1661_; lean_object* v_name_1662_; lean_object* v___x_1663_; 
v___x_1661_ = 1;
v_name_1662_ = l_Lake_instDataKindFilePath;
v___x_1663_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1662_, v___x_1661_);
return v___x_1663_;
}
}
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1(lean_object* v_defaultPkg_1667_, lean_object* v_self_1668_, lean_object* v_a_1669_, lean_object* v_a_1670_, lean_object* v_a_1671_, lean_object* v_a_1672_, lean_object* v_a_1673_, lean_object* v_a_1674_){
_start:
{
lean_object* v_name_1676_; uint8_t v___x_1677_; lean_object* v___x_1678_; 
v_name_1676_ = l_Lake_instDataKindFilePath;
v___x_1677_ = 1;
lean_inc_ref_n(v_self_1668_, 2);
v___x_1678_ = l___private_Lake_Build_Target_Fetch_0__Lake_PartialBuildKey_fetchInCoreAux(v_defaultPkg_1667_, v_self_1668_, v_self_1668_, v___x_1677_, v_a_1669_, v_a_1670_, v_a_1671_, v_a_1672_, v_a_1673_, v_a_1674_);
if (lean_ptr_tag(v___x_1678_) == 0)
{
lean_object* v_a_1679_; lean_object* v_a_1680_; lean_object* v___x_1682_; uint8_t v_isShared_1683_; uint8_t v_isSharedCheck_1720_; 
v_a_1679_ = lean_ctor_get(v___x_1678_, 0);
v_a_1680_ = lean_ctor_get(v___x_1678_, 1);
v_isSharedCheck_1720_ = !lean_is_exclusive(v___x_1678_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1682_ = v___x_1678_;
v_isShared_1683_ = v_isSharedCheck_1720_;
goto v_resetjp_1681_;
}
else
{
lean_inc(v_a_1680_);
lean_inc(v_a_1679_);
lean_dec(v___x_1678_);
v___x_1682_ = lean_box(0);
v_isShared_1683_ = v_isSharedCheck_1720_;
goto v_resetjp_1681_;
}
v_resetjp_1681_:
{
lean_object* v___y_1685_; lean_object* v_snd_1703_; lean_object* v___x_1705_; uint8_t v_isShared_1706_; uint8_t v_isSharedCheck_1718_; 
v_snd_1703_ = lean_ctor_get(v_a_1679_, 1);
v_isSharedCheck_1718_ = !lean_is_exclusive(v_a_1679_);
if (v_isSharedCheck_1718_ == 0)
{
lean_object* v_unused_1719_; 
v_unused_1719_ = lean_ctor_get(v_a_1679_, 0);
lean_dec(v_unused_1719_);
v___x_1705_ = v_a_1679_;
v_isShared_1706_ = v_isSharedCheck_1718_;
goto v_resetjp_1704_;
}
else
{
lean_inc(v_snd_1703_);
lean_dec(v_a_1679_);
v___x_1705_ = lean_box(0);
v_isShared_1706_ = v_isSharedCheck_1718_;
goto v_resetjp_1704_;
}
v___jp_1684_:
{
lean_object* v___x_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; lean_object* v___x_1689_; lean_object* v___x_1690_; lean_object* v___x_1691_; lean_object* v___x_1692_; lean_object* v___x_1693_; lean_object* v___x_1694_; lean_object* v___x_1695_; uint8_t v___x_1696_; lean_object* v___x_1697_; lean_object* v___x_1698_; lean_object* v___x_1699_; lean_object* v___x_1701_; 
v___x_1686_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__0));
v___x_1687_ = l_Lake_PartialBuildKey_toString(v_self_1668_);
v___x_1688_ = lean_string_append(v___x_1686_, v___x_1687_);
lean_dec_ref(v___x_1687_);
v___x_1689_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__1));
v___x_1690_ = lean_string_append(v___x_1688_, v___x_1689_);
v___x_1691_ = lean_obj_once(&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__2, &l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__2_once, _init_l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__2);
v___x_1692_ = lean_string_append(v___x_1690_, v___x_1691_);
v___x_1693_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__3));
v___x_1694_ = lean_string_append(v___x_1692_, v___x_1693_);
v___x_1695_ = lean_string_append(v___x_1694_, v___y_1685_);
lean_dec_ref(v___y_1685_);
v___x_1696_ = 3;
v___x_1697_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1697_, 0, v___x_1695_);
lean_ctor_set_uint8(v___x_1697_, sizeof(void*)*1, v___x_1696_);
v___x_1698_ = lean_array_get_size(v_a_1680_);
v___x_1699_ = lean_array_push(v_a_1680_, v___x_1697_);
if (v_isShared_1683_ == 0)
{
lean_ctor_set_tag(v___x_1682_, 1);
lean_ctor_set(v___x_1682_, 1, v___x_1699_);
lean_ctor_set(v___x_1682_, 0, v___x_1698_);
v___x_1701_ = v___x_1682_;
goto v_reusejp_1700_;
}
else
{
lean_object* v_reuseFailAlloc_1702_; 
v_reuseFailAlloc_1702_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1702_, 0, v___x_1698_);
lean_ctor_set(v_reuseFailAlloc_1702_, 1, v___x_1699_);
v___x_1701_ = v_reuseFailAlloc_1702_;
goto v_reusejp_1700_;
}
v_reusejp_1700_:
{
return v___x_1701_;
}
}
v_resetjp_1704_:
{
lean_object* v_kind_1707_; uint8_t v___x_1708_; 
v_kind_1707_ = lean_ctor_get(v_snd_1703_, 1);
v___x_1708_ = lean_name_eq(v_kind_1707_, v_name_1676_);
if (v___x_1708_ == 0)
{
uint8_t v___x_1709_; 
lean_inc(v_kind_1707_);
lean_del_object(v___x_1705_);
lean_dec(v_snd_1703_);
v___x_1709_ = l_Lean_Name_isAnonymous(v_kind_1707_);
if (v___x_1709_ == 0)
{
lean_object* v___x_1710_; lean_object* v___x_1711_; lean_object* v___x_1712_; lean_object* v___x_1713_; 
v___x_1710_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__4));
v___x_1711_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_1707_, v___x_1677_);
v___x_1712_ = lean_string_append(v___x_1710_, v___x_1711_);
lean_dec_ref(v___x_1711_);
v___x_1713_ = lean_string_append(v___x_1712_, v___x_1710_);
v___y_1685_ = v___x_1713_;
goto v___jp_1684_;
}
else
{
lean_object* v___x_1714_; 
lean_dec(v_kind_1707_);
v___x_1714_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__5));
v___y_1685_ = v___x_1714_;
goto v___jp_1684_;
}
}
else
{
lean_object* v___x_1716_; 
lean_del_object(v___x_1682_);
lean_dec_ref(v_self_1668_);
if (v_isShared_1706_ == 0)
{
lean_ctor_set(v___x_1705_, 1, v_a_1680_);
lean_ctor_set(v___x_1705_, 0, v_snd_1703_);
v___x_1716_ = v___x_1705_;
goto v_reusejp_1715_;
}
else
{
lean_object* v_reuseFailAlloc_1717_; 
v_reuseFailAlloc_1717_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1717_, 0, v_snd_1703_);
lean_ctor_set(v_reuseFailAlloc_1717_, 1, v_a_1680_);
v___x_1716_ = v_reuseFailAlloc_1717_;
goto v_reusejp_1715_;
}
v_reusejp_1715_:
{
return v___x_1716_;
}
}
}
}
}
else
{
lean_object* v_a_1721_; lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1729_; 
lean_dec_ref(v_self_1668_);
v_a_1721_ = lean_ctor_get(v___x_1678_, 0);
v_a_1722_ = lean_ctor_get(v___x_1678_, 1);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1678_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1724_ = v___x_1678_;
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_inc(v_a_1721_);
lean_dec(v___x_1678_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_a_1721_);
lean_ctor_set(v_reuseFailAlloc_1728_, 1, v_a_1722_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___boxed(lean_object* v_defaultPkg_1730_, lean_object* v_self_1731_, lean_object* v_a_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_, lean_object* v_a_1737_, lean_object* v_a_1738_){
_start:
{
lean_object* v_res_1739_; 
v_res_1739_ = l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1(v_defaultPkg_1730_, v_self_1731_, v_a_1732_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_, v_a_1737_);
lean_dec_ref(v_a_1736_);
lean_dec_ref(v_a_1735_);
lean_dec(v_a_1734_);
lean_dec(v_a_1733_);
return v_res_1739_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__2(lean_object* v___x_1740_, size_t v_sz_1741_, size_t v_i_1742_, lean_object* v_bs_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
uint8_t v___x_1751_; 
v___x_1751_ = lean_usize_dec_lt(v_i_1742_, v_sz_1741_);
if (v___x_1751_ == 0)
{
lean_object* v___x_1752_; 
lean_dec_ref(v___y_1744_);
lean_dec_ref(v___x_1740_);
v___x_1752_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1752_, 0, v_bs_1743_);
lean_ctor_set(v___x_1752_, 1, v___y_1749_);
return v___x_1752_;
}
else
{
lean_object* v_v_1753_; lean_object* v___x_1754_; lean_object* v_bs_x27_1755_; lean_object* v___x_1756_; 
v_v_1753_ = lean_array_uget(v_bs_1743_, v_i_1742_);
v___x_1754_ = lean_unsigned_to_nat(0u);
v_bs_x27_1755_ = lean_array_uset(v_bs_1743_, v_i_1742_, v___x_1754_);
lean_inc_ref(v___y_1744_);
lean_inc_ref(v___x_1740_);
v___x_1756_ = l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1(v___x_1740_, v_v_1753_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_, v___y_1749_);
if (lean_ptr_tag(v___x_1756_) == 0)
{
lean_object* v_a_1757_; lean_object* v_a_1758_; size_t v___x_1759_; size_t v___x_1760_; lean_object* v___x_1761_; 
v_a_1757_ = lean_ctor_get(v___x_1756_, 0);
lean_inc(v_a_1757_);
v_a_1758_ = lean_ctor_get(v___x_1756_, 1);
lean_inc(v_a_1758_);
lean_dec_ref_known(v___x_1756_, 2);
v___x_1759_ = ((size_t)1ULL);
v___x_1760_ = lean_usize_add(v_i_1742_, v___x_1759_);
v___x_1761_ = lean_array_uset(v_bs_x27_1755_, v_i_1742_, v_a_1757_);
v_i_1742_ = v___x_1760_;
v_bs_1743_ = v___x_1761_;
v___y_1749_ = v_a_1758_;
goto _start;
}
else
{
lean_object* v_a_1763_; lean_object* v_a_1764_; lean_object* v___x_1766_; uint8_t v_isShared_1767_; uint8_t v_isSharedCheck_1771_; 
lean_dec_ref(v_bs_x27_1755_);
lean_dec_ref(v___y_1744_);
lean_dec_ref(v___x_1740_);
v_a_1763_ = lean_ctor_get(v___x_1756_, 0);
v_a_1764_ = lean_ctor_get(v___x_1756_, 1);
v_isSharedCheck_1771_ = !lean_is_exclusive(v___x_1756_);
if (v_isSharedCheck_1771_ == 0)
{
v___x_1766_ = v___x_1756_;
v_isShared_1767_ = v_isSharedCheck_1771_;
goto v_resetjp_1765_;
}
else
{
lean_inc(v_a_1764_);
lean_inc(v_a_1763_);
lean_dec(v___x_1756_);
v___x_1766_ = lean_box(0);
v_isShared_1767_ = v_isSharedCheck_1771_;
goto v_resetjp_1765_;
}
v_resetjp_1765_:
{
lean_object* v___x_1769_; 
if (v_isShared_1767_ == 0)
{
v___x_1769_ = v___x_1766_;
goto v_reusejp_1768_;
}
else
{
lean_object* v_reuseFailAlloc_1770_; 
v_reuseFailAlloc_1770_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1770_, 0, v_a_1763_);
lean_ctor_set(v_reuseFailAlloc_1770_, 1, v_a_1764_);
v___x_1769_ = v_reuseFailAlloc_1770_;
goto v_reusejp_1768_;
}
v_reusejp_1768_:
{
return v___x_1769_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__2___boxed(lean_object* v___x_1772_, lean_object* v_sz_1773_, lean_object* v_i_1774_, lean_object* v_bs_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_){
_start:
{
size_t v_sz_boxed_1783_; size_t v_i_boxed_1784_; lean_object* v_res_1785_; 
v_sz_boxed_1783_ = lean_unbox_usize(v_sz_1773_);
lean_dec(v_sz_1773_);
v_i_boxed_1784_ = lean_unbox_usize(v_i_1774_);
lean_dec(v_i_1774_);
v_res_1785_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__2(v___x_1772_, v_sz_boxed_1783_, v_i_boxed_1784_, v_bs_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_, v___y_1780_, v___y_1781_);
lean_dec_ref(v___y_1780_);
lean_dec_ref(v___y_1779_);
lean_dec(v___y_1778_);
lean_dec(v___y_1777_);
return v_res_1785_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg(lean_object* v_a_1786_, lean_object* v_as_1787_, size_t v_i_1788_, size_t v_stop_1789_, lean_object* v_b_1790_, lean_object* v___y_1791_){
_start:
{
uint8_t v___x_1793_; 
v___x_1793_ = lean_usize_dec_eq(v_i_1788_, v_stop_1789_);
if (v___x_1793_ == 0)
{
lean_object* v_log_1794_; uint8_t v_action_1795_; uint8_t v_wantsRebuild_1796_; uint8_t v_canceled_1797_; lean_object* v_trace_1798_; lean_object* v_buildTime_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v_log_1794_ = lean_ctor_get(v___y_1791_, 0);
v_action_1795_ = lean_ctor_get_uint8(v___y_1791_, sizeof(void*)*3);
v_wantsRebuild_1796_ = lean_ctor_get_uint8(v___y_1791_, sizeof(void*)*3 + 1);
v_canceled_1797_ = lean_ctor_get_uint8(v___y_1791_, sizeof(void*)*3 + 2);
v_trace_1798_ = lean_ctor_get(v___y_1791_, 1);
v_buildTime_1799_ = lean_ctor_get(v___y_1791_, 2);
v___x_1800_ = lean_array_uget_borrowed(v_as_1787_, v_i_1788_);
v___x_1801_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00__private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig_spec__0_spec__0___closed__0));
lean_inc(v___x_1800_);
v___x_1802_ = lean_string_append(v___x_1800_, v___x_1801_);
v___x_1803_ = lean_io_prim_handle_put_str(v_a_1786_, v___x_1802_);
lean_dec_ref(v___x_1802_);
if (lean_ptr_tag(v___x_1803_) == 0)
{
lean_object* v_a_1804_; size_t v___x_1805_; size_t v___x_1806_; 
v_a_1804_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_a_1804_);
lean_dec_ref_known(v___x_1803_, 1);
v___x_1805_ = ((size_t)1ULL);
v___x_1806_ = lean_usize_add(v_i_1788_, v___x_1805_);
v_i_1788_ = v___x_1806_;
v_b_1790_ = v_a_1804_;
goto _start;
}
else
{
lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1821_; 
lean_inc(v_buildTime_1799_);
lean_inc_ref(v_trace_1798_);
lean_inc_ref(v_log_1794_);
v_isSharedCheck_1821_ = !lean_is_exclusive(v___y_1791_);
if (v_isSharedCheck_1821_ == 0)
{
lean_object* v_unused_1822_; lean_object* v_unused_1823_; lean_object* v_unused_1824_; 
v_unused_1822_ = lean_ctor_get(v___y_1791_, 2);
lean_dec(v_unused_1822_);
v_unused_1823_ = lean_ctor_get(v___y_1791_, 1);
lean_dec(v_unused_1823_);
v_unused_1824_ = lean_ctor_get(v___y_1791_, 0);
lean_dec(v_unused_1824_);
v___x_1809_ = v___y_1791_;
v_isShared_1810_ = v_isSharedCheck_1821_;
goto v_resetjp_1808_;
}
else
{
lean_dec(v___y_1791_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1821_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v_a_1811_; lean_object* v___x_1812_; uint8_t v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v___x_1818_; 
v_a_1811_ = lean_ctor_get(v___x_1803_, 0);
lean_inc(v_a_1811_);
lean_dec_ref_known(v___x_1803_, 1);
v___x_1812_ = lean_io_error_to_string(v_a_1811_);
v___x_1813_ = 3;
v___x_1814_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1814_, 0, v___x_1812_);
lean_ctor_set_uint8(v___x_1814_, sizeof(void*)*1, v___x_1813_);
v___x_1815_ = lean_array_get_size(v_log_1794_);
v___x_1816_ = lean_array_push(v_log_1794_, v___x_1814_);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 0, v___x_1816_);
v___x_1818_ = v___x_1809_;
goto v_reusejp_1817_;
}
else
{
lean_object* v_reuseFailAlloc_1820_; 
v_reuseFailAlloc_1820_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1820_, 0, v___x_1816_);
lean_ctor_set(v_reuseFailAlloc_1820_, 1, v_trace_1798_);
lean_ctor_set(v_reuseFailAlloc_1820_, 2, v_buildTime_1799_);
lean_ctor_set_uint8(v_reuseFailAlloc_1820_, sizeof(void*)*3, v_action_1795_);
lean_ctor_set_uint8(v_reuseFailAlloc_1820_, sizeof(void*)*3 + 1, v_wantsRebuild_1796_);
lean_ctor_set_uint8(v_reuseFailAlloc_1820_, sizeof(void*)*3 + 2, v_canceled_1797_);
v___x_1818_ = v_reuseFailAlloc_1820_;
goto v_reusejp_1817_;
}
v_reusejp_1817_:
{
lean_object* v___x_1819_; 
v___x_1819_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1819_, 0, v___x_1815_);
lean_ctor_set(v___x_1819_, 1, v___x_1818_);
return v___x_1819_;
}
}
}
}
else
{
lean_object* v___x_1825_; 
v___x_1825_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1825_, 0, v_b_1790_);
lean_ctor_set(v___x_1825_, 1, v___y_1791_);
return v___x_1825_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg___boxed(lean_object* v_a_1826_, lean_object* v_as_1827_, lean_object* v_i_1828_, lean_object* v_stop_1829_, lean_object* v_b_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_){
_start:
{
size_t v_i_boxed_1833_; size_t v_stop_boxed_1834_; lean_object* v_res_1835_; 
v_i_boxed_1833_ = lean_unbox_usize(v_i_1828_);
lean_dec(v_i_1828_);
v_stop_boxed_1834_ = lean_unbox_usize(v_stop_1829_);
lean_dec(v_stop_1829_);
v_res_1835_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg(v_a_1826_, v_as_1827_, v_i_boxed_1833_, v_stop_boxed_1834_, v_b_1830_, v___y_1831_);
lean_dec_ref(v_as_1827_);
lean_dec(v_a_1826_);
return v_res_1835_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__0(uint8_t v_bootstrap_1836_, lean_object* v___y_1837_, lean_object* v_oFiles_1838_, uint8_t v_shouldExport_1839_, uint8_t v___x_1840_, size_t v___x_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_){
_start:
{
if (v_bootstrap_1836_ == 0)
{
lean_object* v_toContext_1849_; lean_object* v_lakeEnv_1850_; lean_object* v_lean_1851_; lean_object* v_log_1852_; uint8_t v_action_1853_; uint8_t v_wantsRebuild_1854_; uint8_t v_canceled_1855_; lean_object* v_trace_1856_; lean_object* v_buildTime_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_1887_; 
v_toContext_1849_ = lean_ctor_get(v___y_1846_, 1);
v_lakeEnv_1850_ = lean_ctor_get(v_toContext_1849_, 0);
v_lean_1851_ = lean_ctor_get(v_lakeEnv_1850_, 1);
v_log_1852_ = lean_ctor_get(v___y_1847_, 0);
v_action_1853_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3);
v_wantsRebuild_1854_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 1);
v_canceled_1855_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 2);
v_trace_1856_ = lean_ctor_get(v___y_1847_, 1);
v_buildTime_1857_ = lean_ctor_get(v___y_1847_, 2);
v_isSharedCheck_1887_ = !lean_is_exclusive(v___y_1847_);
if (v_isSharedCheck_1887_ == 0)
{
v___x_1859_ = v___y_1847_;
v_isShared_1860_ = v_isSharedCheck_1887_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_buildTime_1857_);
lean_inc(v_trace_1856_);
lean_inc(v_log_1852_);
lean_dec(v___y_1847_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_1887_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v_ar_1861_; lean_object* v___x_1862_; 
v_ar_1861_ = lean_ctor_get(v_lean_1851_, 13);
lean_inc_ref(v_ar_1861_);
v___x_1862_ = l_Lake_compileStaticLib(v___y_1837_, v_oFiles_1838_, v_ar_1861_, v_bootstrap_1836_, v_log_1852_);
if (lean_ptr_tag(v___x_1862_) == 0)
{
lean_object* v_a_1863_; lean_object* v_a_1864_; lean_object* v___x_1866_; uint8_t v_isShared_1867_; uint8_t v_isSharedCheck_1874_; 
v_a_1863_ = lean_ctor_get(v___x_1862_, 0);
v_a_1864_ = lean_ctor_get(v___x_1862_, 1);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1866_ = v___x_1862_;
v_isShared_1867_ = v_isSharedCheck_1874_;
goto v_resetjp_1865_;
}
else
{
lean_inc(v_a_1864_);
lean_inc(v_a_1863_);
lean_dec(v___x_1862_);
v___x_1866_ = lean_box(0);
v_isShared_1867_ = v_isSharedCheck_1874_;
goto v_resetjp_1865_;
}
v_resetjp_1865_:
{
lean_object* v___x_1869_; 
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 0, v_a_1864_);
v___x_1869_ = v___x_1859_;
goto v_reusejp_1868_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_a_1864_);
lean_ctor_set(v_reuseFailAlloc_1873_, 1, v_trace_1856_);
lean_ctor_set(v_reuseFailAlloc_1873_, 2, v_buildTime_1857_);
lean_ctor_set_uint8(v_reuseFailAlloc_1873_, sizeof(void*)*3, v_action_1853_);
lean_ctor_set_uint8(v_reuseFailAlloc_1873_, sizeof(void*)*3 + 1, v_wantsRebuild_1854_);
lean_ctor_set_uint8(v_reuseFailAlloc_1873_, sizeof(void*)*3 + 2, v_canceled_1855_);
v___x_1869_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1868_;
}
v_reusejp_1868_:
{
lean_object* v___x_1871_; 
if (v_isShared_1867_ == 0)
{
lean_ctor_set(v___x_1866_, 1, v___x_1869_);
v___x_1871_ = v___x_1866_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1872_; 
v_reuseFailAlloc_1872_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1872_, 0, v_a_1863_);
lean_ctor_set(v_reuseFailAlloc_1872_, 1, v___x_1869_);
v___x_1871_ = v_reuseFailAlloc_1872_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
return v___x_1871_;
}
}
}
}
else
{
lean_object* v_a_1875_; lean_object* v_a_1876_; lean_object* v___x_1878_; uint8_t v_isShared_1879_; uint8_t v_isSharedCheck_1886_; 
v_a_1875_ = lean_ctor_get(v___x_1862_, 0);
v_a_1876_ = lean_ctor_get(v___x_1862_, 1);
v_isSharedCheck_1886_ = !lean_is_exclusive(v___x_1862_);
if (v_isSharedCheck_1886_ == 0)
{
v___x_1878_ = v___x_1862_;
v_isShared_1879_ = v_isSharedCheck_1886_;
goto v_resetjp_1877_;
}
else
{
lean_inc(v_a_1876_);
lean_inc(v_a_1875_);
lean_dec(v___x_1862_);
v___x_1878_ = lean_box(0);
v_isShared_1879_ = v_isSharedCheck_1886_;
goto v_resetjp_1877_;
}
v_resetjp_1877_:
{
lean_object* v___x_1881_; 
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 0, v_a_1876_);
v___x_1881_ = v___x_1859_;
goto v_reusejp_1880_;
}
else
{
lean_object* v_reuseFailAlloc_1885_; 
v_reuseFailAlloc_1885_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1885_, 0, v_a_1876_);
lean_ctor_set(v_reuseFailAlloc_1885_, 1, v_trace_1856_);
lean_ctor_set(v_reuseFailAlloc_1885_, 2, v_buildTime_1857_);
lean_ctor_set_uint8(v_reuseFailAlloc_1885_, sizeof(void*)*3, v_action_1853_);
lean_ctor_set_uint8(v_reuseFailAlloc_1885_, sizeof(void*)*3 + 1, v_wantsRebuild_1854_);
lean_ctor_set_uint8(v_reuseFailAlloc_1885_, sizeof(void*)*3 + 2, v_canceled_1855_);
v___x_1881_ = v_reuseFailAlloc_1885_;
goto v_reusejp_1880_;
}
v_reusejp_1880_:
{
lean_object* v___x_1883_; 
if (v_isShared_1879_ == 0)
{
lean_ctor_set(v___x_1878_, 1, v___x_1881_);
v___x_1883_ = v___x_1878_;
goto v_reusejp_1882_;
}
else
{
lean_object* v_reuseFailAlloc_1884_; 
v_reuseFailAlloc_1884_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1884_, 0, v_a_1875_);
lean_ctor_set(v_reuseFailAlloc_1884_, 1, v___x_1881_);
v___x_1883_ = v_reuseFailAlloc_1884_;
goto v_reusejp_1882_;
}
v_reusejp_1882_:
{
return v___x_1883_;
}
}
}
}
}
}
else
{
uint8_t v___x_1888_; 
v___x_1888_ = l_System_Platform_isOSX;
if (v___x_1888_ == 0)
{
uint8_t v___x_1889_; 
v___x_1889_ = l_System_Platform_isWindows;
if (v___x_1889_ == 0)
{
lean_object* v_toContext_1890_; lean_object* v_lakeEnv_1891_; lean_object* v_lean_1892_; lean_object* v_log_1893_; uint8_t v_action_1894_; uint8_t v_wantsRebuild_1895_; uint8_t v_canceled_1896_; lean_object* v_trace_1897_; lean_object* v_buildTime_1898_; lean_object* v___x_1900_; uint8_t v_isShared_1901_; uint8_t v_isSharedCheck_1928_; 
v_toContext_1890_ = lean_ctor_get(v___y_1846_, 1);
v_lakeEnv_1891_ = lean_ctor_get(v_toContext_1890_, 0);
v_lean_1892_ = lean_ctor_get(v_lakeEnv_1891_, 1);
v_log_1893_ = lean_ctor_get(v___y_1847_, 0);
v_action_1894_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3);
v_wantsRebuild_1895_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 1);
v_canceled_1896_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 2);
v_trace_1897_ = lean_ctor_get(v___y_1847_, 1);
v_buildTime_1898_ = lean_ctor_get(v___y_1847_, 2);
v_isSharedCheck_1928_ = !lean_is_exclusive(v___y_1847_);
if (v_isSharedCheck_1928_ == 0)
{
v___x_1900_ = v___y_1847_;
v_isShared_1901_ = v_isSharedCheck_1928_;
goto v_resetjp_1899_;
}
else
{
lean_inc(v_buildTime_1898_);
lean_inc(v_trace_1897_);
lean_inc(v_log_1893_);
lean_dec(v___y_1847_);
v___x_1900_ = lean_box(0);
v_isShared_1901_ = v_isSharedCheck_1928_;
goto v_resetjp_1899_;
}
v_resetjp_1899_:
{
lean_object* v_ar_1902_; lean_object* v___x_1903_; 
v_ar_1902_ = lean_ctor_get(v_lean_1892_, 13);
lean_inc_ref(v_ar_1902_);
v___x_1903_ = l_Lake_compileStaticLib(v___y_1837_, v_oFiles_1838_, v_ar_1902_, v___x_1889_, v_log_1893_);
if (lean_ptr_tag(v___x_1903_) == 0)
{
lean_object* v_a_1904_; lean_object* v_a_1905_; lean_object* v___x_1907_; uint8_t v_isShared_1908_; uint8_t v_isSharedCheck_1915_; 
v_a_1904_ = lean_ctor_get(v___x_1903_, 0);
v_a_1905_ = lean_ctor_get(v___x_1903_, 1);
v_isSharedCheck_1915_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1915_ == 0)
{
v___x_1907_ = v___x_1903_;
v_isShared_1908_ = v_isSharedCheck_1915_;
goto v_resetjp_1906_;
}
else
{
lean_inc(v_a_1905_);
lean_inc(v_a_1904_);
lean_dec(v___x_1903_);
v___x_1907_ = lean_box(0);
v_isShared_1908_ = v_isSharedCheck_1915_;
goto v_resetjp_1906_;
}
v_resetjp_1906_:
{
lean_object* v___x_1910_; 
if (v_isShared_1901_ == 0)
{
lean_ctor_set(v___x_1900_, 0, v_a_1905_);
v___x_1910_ = v___x_1900_;
goto v_reusejp_1909_;
}
else
{
lean_object* v_reuseFailAlloc_1914_; 
v_reuseFailAlloc_1914_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1914_, 0, v_a_1905_);
lean_ctor_set(v_reuseFailAlloc_1914_, 1, v_trace_1897_);
lean_ctor_set(v_reuseFailAlloc_1914_, 2, v_buildTime_1898_);
lean_ctor_set_uint8(v_reuseFailAlloc_1914_, sizeof(void*)*3, v_action_1894_);
lean_ctor_set_uint8(v_reuseFailAlloc_1914_, sizeof(void*)*3 + 1, v_wantsRebuild_1895_);
lean_ctor_set_uint8(v_reuseFailAlloc_1914_, sizeof(void*)*3 + 2, v_canceled_1896_);
v___x_1910_ = v_reuseFailAlloc_1914_;
goto v_reusejp_1909_;
}
v_reusejp_1909_:
{
lean_object* v___x_1912_; 
if (v_isShared_1908_ == 0)
{
lean_ctor_set(v___x_1907_, 1, v___x_1910_);
v___x_1912_ = v___x_1907_;
goto v_reusejp_1911_;
}
else
{
lean_object* v_reuseFailAlloc_1913_; 
v_reuseFailAlloc_1913_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1913_, 0, v_a_1904_);
lean_ctor_set(v_reuseFailAlloc_1913_, 1, v___x_1910_);
v___x_1912_ = v_reuseFailAlloc_1913_;
goto v_reusejp_1911_;
}
v_reusejp_1911_:
{
return v___x_1912_;
}
}
}
}
else
{
lean_object* v_a_1916_; lean_object* v_a_1917_; lean_object* v___x_1919_; uint8_t v_isShared_1920_; uint8_t v_isSharedCheck_1927_; 
v_a_1916_ = lean_ctor_get(v___x_1903_, 0);
v_a_1917_ = lean_ctor_get(v___x_1903_, 1);
v_isSharedCheck_1927_ = !lean_is_exclusive(v___x_1903_);
if (v_isSharedCheck_1927_ == 0)
{
v___x_1919_ = v___x_1903_;
v_isShared_1920_ = v_isSharedCheck_1927_;
goto v_resetjp_1918_;
}
else
{
lean_inc(v_a_1917_);
lean_inc(v_a_1916_);
lean_dec(v___x_1903_);
v___x_1919_ = lean_box(0);
v_isShared_1920_ = v_isSharedCheck_1927_;
goto v_resetjp_1918_;
}
v_resetjp_1918_:
{
lean_object* v___x_1922_; 
if (v_isShared_1901_ == 0)
{
lean_ctor_set(v___x_1900_, 0, v_a_1917_);
v___x_1922_ = v___x_1900_;
goto v_reusejp_1921_;
}
else
{
lean_object* v_reuseFailAlloc_1926_; 
v_reuseFailAlloc_1926_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1926_, 0, v_a_1917_);
lean_ctor_set(v_reuseFailAlloc_1926_, 1, v_trace_1897_);
lean_ctor_set(v_reuseFailAlloc_1926_, 2, v_buildTime_1898_);
lean_ctor_set_uint8(v_reuseFailAlloc_1926_, sizeof(void*)*3, v_action_1894_);
lean_ctor_set_uint8(v_reuseFailAlloc_1926_, sizeof(void*)*3 + 1, v_wantsRebuild_1895_);
lean_ctor_set_uint8(v_reuseFailAlloc_1926_, sizeof(void*)*3 + 2, v_canceled_1896_);
v___x_1922_ = v_reuseFailAlloc_1926_;
goto v_reusejp_1921_;
}
v_reusejp_1921_:
{
lean_object* v___x_1924_; 
if (v_isShared_1920_ == 0)
{
lean_ctor_set(v___x_1919_, 1, v___x_1922_);
v___x_1924_ = v___x_1919_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1925_; 
v_reuseFailAlloc_1925_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1925_, 0, v_a_1916_);
lean_ctor_set(v_reuseFailAlloc_1925_, 1, v___x_1922_);
v___x_1924_ = v_reuseFailAlloc_1925_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
return v___x_1924_;
}
}
}
}
}
}
else
{
lean_object* v_toContext_1929_; lean_object* v_lakeEnv_1930_; lean_object* v_lean_1931_; lean_object* v_log_1932_; uint8_t v_action_1933_; uint8_t v_wantsRebuild_1934_; uint8_t v_canceled_1935_; lean_object* v_trace_1936_; lean_object* v_buildTime_1937_; lean_object* v___x_1939_; uint8_t v_isShared_1940_; uint8_t v_isSharedCheck_1967_; 
v_toContext_1929_ = lean_ctor_get(v___y_1846_, 1);
v_lakeEnv_1930_ = lean_ctor_get(v_toContext_1929_, 0);
v_lean_1931_ = lean_ctor_get(v_lakeEnv_1930_, 1);
v_log_1932_ = lean_ctor_get(v___y_1847_, 0);
v_action_1933_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3);
v_wantsRebuild_1934_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 1);
v_canceled_1935_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 2);
v_trace_1936_ = lean_ctor_get(v___y_1847_, 1);
v_buildTime_1937_ = lean_ctor_get(v___y_1847_, 2);
v_isSharedCheck_1967_ = !lean_is_exclusive(v___y_1847_);
if (v_isSharedCheck_1967_ == 0)
{
v___x_1939_ = v___y_1847_;
v_isShared_1940_ = v_isSharedCheck_1967_;
goto v_resetjp_1938_;
}
else
{
lean_inc(v_buildTime_1937_);
lean_inc(v_trace_1936_);
lean_inc(v_log_1932_);
lean_dec(v___y_1847_);
v___x_1939_ = lean_box(0);
v_isShared_1940_ = v_isSharedCheck_1967_;
goto v_resetjp_1938_;
}
v_resetjp_1938_:
{
lean_object* v_ar_1941_; lean_object* v___x_1942_; 
v_ar_1941_ = lean_ctor_get(v_lean_1931_, 13);
lean_inc_ref(v_ar_1941_);
v___x_1942_ = l_Lake_compileStaticLib(v___y_1837_, v_oFiles_1838_, v_ar_1941_, v_shouldExport_1839_, v_log_1932_);
if (lean_ptr_tag(v___x_1942_) == 0)
{
lean_object* v_a_1943_; lean_object* v_a_1944_; lean_object* v___x_1946_; uint8_t v_isShared_1947_; uint8_t v_isSharedCheck_1954_; 
v_a_1943_ = lean_ctor_get(v___x_1942_, 0);
v_a_1944_ = lean_ctor_get(v___x_1942_, 1);
v_isSharedCheck_1954_ = !lean_is_exclusive(v___x_1942_);
if (v_isSharedCheck_1954_ == 0)
{
v___x_1946_ = v___x_1942_;
v_isShared_1947_ = v_isSharedCheck_1954_;
goto v_resetjp_1945_;
}
else
{
lean_inc(v_a_1944_);
lean_inc(v_a_1943_);
lean_dec(v___x_1942_);
v___x_1946_ = lean_box(0);
v_isShared_1947_ = v_isSharedCheck_1954_;
goto v_resetjp_1945_;
}
v_resetjp_1945_:
{
lean_object* v___x_1949_; 
if (v_isShared_1940_ == 0)
{
lean_ctor_set(v___x_1939_, 0, v_a_1944_);
v___x_1949_ = v___x_1939_;
goto v_reusejp_1948_;
}
else
{
lean_object* v_reuseFailAlloc_1953_; 
v_reuseFailAlloc_1953_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1953_, 0, v_a_1944_);
lean_ctor_set(v_reuseFailAlloc_1953_, 1, v_trace_1936_);
lean_ctor_set(v_reuseFailAlloc_1953_, 2, v_buildTime_1937_);
lean_ctor_set_uint8(v_reuseFailAlloc_1953_, sizeof(void*)*3, v_action_1933_);
lean_ctor_set_uint8(v_reuseFailAlloc_1953_, sizeof(void*)*3 + 1, v_wantsRebuild_1934_);
lean_ctor_set_uint8(v_reuseFailAlloc_1953_, sizeof(void*)*3 + 2, v_canceled_1935_);
v___x_1949_ = v_reuseFailAlloc_1953_;
goto v_reusejp_1948_;
}
v_reusejp_1948_:
{
lean_object* v___x_1951_; 
if (v_isShared_1947_ == 0)
{
lean_ctor_set(v___x_1946_, 1, v___x_1949_);
v___x_1951_ = v___x_1946_;
goto v_reusejp_1950_;
}
else
{
lean_object* v_reuseFailAlloc_1952_; 
v_reuseFailAlloc_1952_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1952_, 0, v_a_1943_);
lean_ctor_set(v_reuseFailAlloc_1952_, 1, v___x_1949_);
v___x_1951_ = v_reuseFailAlloc_1952_;
goto v_reusejp_1950_;
}
v_reusejp_1950_:
{
return v___x_1951_;
}
}
}
}
else
{
lean_object* v_a_1955_; lean_object* v_a_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1966_; 
v_a_1955_ = lean_ctor_get(v___x_1942_, 0);
v_a_1956_ = lean_ctor_get(v___x_1942_, 1);
v_isSharedCheck_1966_ = !lean_is_exclusive(v___x_1942_);
if (v_isSharedCheck_1966_ == 0)
{
v___x_1958_ = v___x_1942_;
v_isShared_1959_ = v_isSharedCheck_1966_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_a_1956_);
lean_inc(v_a_1955_);
lean_dec(v___x_1942_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1966_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v___x_1961_; 
if (v_isShared_1940_ == 0)
{
lean_ctor_set(v___x_1939_, 0, v_a_1956_);
v___x_1961_ = v___x_1939_;
goto v_reusejp_1960_;
}
else
{
lean_object* v_reuseFailAlloc_1965_; 
v_reuseFailAlloc_1965_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1965_, 0, v_a_1956_);
lean_ctor_set(v_reuseFailAlloc_1965_, 1, v_trace_1936_);
lean_ctor_set(v_reuseFailAlloc_1965_, 2, v_buildTime_1937_);
lean_ctor_set_uint8(v_reuseFailAlloc_1965_, sizeof(void*)*3, v_action_1933_);
lean_ctor_set_uint8(v_reuseFailAlloc_1965_, sizeof(void*)*3 + 1, v_wantsRebuild_1934_);
lean_ctor_set_uint8(v_reuseFailAlloc_1965_, sizeof(void*)*3 + 2, v_canceled_1935_);
v___x_1961_ = v_reuseFailAlloc_1965_;
goto v_reusejp_1960_;
}
v_reusejp_1960_:
{
lean_object* v___x_1963_; 
if (v_isShared_1959_ == 0)
{
lean_ctor_set(v___x_1958_, 1, v___x_1961_);
v___x_1963_ = v___x_1958_;
goto v_reusejp_1962_;
}
else
{
lean_object* v_reuseFailAlloc_1964_; 
v_reuseFailAlloc_1964_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1964_, 0, v_a_1955_);
lean_ctor_set(v_reuseFailAlloc_1964_, 1, v___x_1961_);
v___x_1963_ = v_reuseFailAlloc_1964_;
goto v_reusejp_1962_;
}
v_reusejp_1962_:
{
return v___x_1963_;
}
}
}
}
}
}
}
else
{
lean_object* v_log_1968_; uint8_t v_action_1969_; uint8_t v_wantsRebuild_1970_; uint8_t v_canceled_1971_; lean_object* v_trace_1972_; lean_object* v_buildTime_1973_; lean_object* v___x_1974_; 
v_log_1968_ = lean_ctor_get(v___y_1847_, 0);
v_action_1969_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3);
v_wantsRebuild_1970_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 1);
v_canceled_1971_ = lean_ctor_get_uint8(v___y_1847_, sizeof(void*)*3 + 2);
v_trace_1972_ = lean_ctor_get(v___y_1847_, 1);
v_buildTime_1973_ = lean_ctor_get(v___y_1847_, 2);
lean_inc_ref(v___y_1837_);
v___x_1974_ = l_Lake_createParentDirs(v___y_1837_);
if (lean_ptr_tag(v___x_1974_) == 0)
{
lean_object* v___x_1975_; lean_object* v___x_1976_; lean_object* v_a_1978_; uint8_t v___x_2027_; lean_object* v___x_2028_; 
lean_dec_ref_known(v___x_1974_, 1);
v___x_1975_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__0));
lean_inc_ref(v___y_1837_);
v___x_1976_ = l_System_FilePath_addExtension(v___y_1837_, v___x_1975_);
v___x_2027_ = 1;
v___x_2028_ = lean_io_prim_handle_mk(v___x_1976_, v___x_2027_);
if (lean_ptr_tag(v___x_2028_) == 0)
{
lean_object* v_a_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; uint8_t v___x_2032_; 
v_a_2029_ = lean_ctor_get(v___x_2028_, 0);
lean_inc(v_a_2029_);
lean_dec_ref_known(v___x_2028_, 1);
v___x_2030_ = lean_unsigned_to_nat(0u);
v___x_2031_ = lean_array_get_size(v_oFiles_1838_);
v___x_2032_ = lean_nat_dec_lt(v___x_2030_, v___x_2031_);
if (v___x_2032_ == 0)
{
lean_dec(v_a_2029_);
lean_dec_ref(v_oFiles_1838_);
v_a_1978_ = v___y_1847_;
goto v___jp_1977_;
}
else
{
lean_object* v___x_2033_; size_t v___x_2034_; lean_object* v___x_2035_; 
v___x_2033_ = lean_box(0);
v___x_2034_ = lean_usize_of_nat(v___x_2031_);
v___x_2035_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg(v_a_2029_, v_oFiles_1838_, v___x_1841_, v___x_2034_, v___x_2033_, v___y_1847_);
lean_dec_ref(v_oFiles_1838_);
lean_dec(v_a_2029_);
if (lean_ptr_tag(v___x_2035_) == 0)
{
lean_object* v_a_2036_; 
v_a_2036_ = lean_ctor_get(v___x_2035_, 1);
lean_inc(v_a_2036_);
lean_dec_ref_known(v___x_2035_, 2);
v_a_1978_ = v_a_2036_;
goto v___jp_1977_;
}
else
{
lean_dec_ref(v___x_1976_);
lean_dec_ref(v___y_1837_);
return v___x_2035_;
}
}
}
else
{
lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2050_; 
lean_inc(v_buildTime_1973_);
lean_inc_ref(v_trace_1972_);
lean_inc_ref(v_log_1968_);
lean_dec_ref(v___x_1976_);
lean_dec_ref(v_oFiles_1838_);
lean_dec_ref(v___y_1837_);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___y_1847_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; lean_object* v_unused_2052_; lean_object* v_unused_2053_; 
v_unused_2051_ = lean_ctor_get(v___y_1847_, 2);
lean_dec(v_unused_2051_);
v_unused_2052_ = lean_ctor_get(v___y_1847_, 1);
lean_dec(v_unused_2052_);
v_unused_2053_ = lean_ctor_get(v___y_1847_, 0);
lean_dec(v_unused_2053_);
v___x_2038_ = v___y_1847_;
v_isShared_2039_ = v_isSharedCheck_2050_;
goto v_resetjp_2037_;
}
else
{
lean_dec(v___y_1847_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2050_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v_a_2040_; lean_object* v___x_2041_; uint8_t v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2047_; 
v_a_2040_ = lean_ctor_get(v___x_2028_, 0);
lean_inc(v_a_2040_);
lean_dec_ref_known(v___x_2028_, 1);
v___x_2041_ = lean_io_error_to_string(v_a_2040_);
v___x_2042_ = 3;
v___x_2043_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2043_, 0, v___x_2041_);
lean_ctor_set_uint8(v___x_2043_, sizeof(void*)*1, v___x_2042_);
v___x_2044_ = lean_array_get_size(v_log_1968_);
v___x_2045_ = lean_array_push(v_log_1968_, v___x_2043_);
if (v_isShared_2039_ == 0)
{
lean_ctor_set(v___x_2038_, 0, v___x_2045_);
v___x_2047_ = v___x_2038_;
goto v_reusejp_2046_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v___x_2045_);
lean_ctor_set(v_reuseFailAlloc_2049_, 1, v_trace_1972_);
lean_ctor_set(v_reuseFailAlloc_2049_, 2, v_buildTime_1973_);
lean_ctor_set_uint8(v_reuseFailAlloc_2049_, sizeof(void*)*3, v_action_1969_);
lean_ctor_set_uint8(v_reuseFailAlloc_2049_, sizeof(void*)*3 + 1, v_wantsRebuild_1970_);
lean_ctor_set_uint8(v_reuseFailAlloc_2049_, sizeof(void*)*3 + 2, v_canceled_1971_);
v___x_2047_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2046_;
}
v_reusejp_2046_:
{
lean_object* v___x_2048_; 
v___x_2048_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2044_);
lean_ctor_set(v___x_2048_, 1, v___x_2047_);
return v___x_2048_;
}
}
}
v___jp_1977_:
{
lean_object* v___x_1979_; lean_object* v_log_1980_; uint8_t v_action_1981_; uint8_t v_wantsRebuild_1982_; uint8_t v_canceled_1983_; lean_object* v_trace_1984_; lean_object* v_buildTime_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_2026_; 
v___x_1979_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__1));
v_log_1980_ = lean_ctor_get(v_a_1978_, 0);
v_action_1981_ = lean_ctor_get_uint8(v_a_1978_, sizeof(void*)*3);
v_wantsRebuild_1982_ = lean_ctor_get_uint8(v_a_1978_, sizeof(void*)*3 + 1);
v_canceled_1983_ = lean_ctor_get_uint8(v_a_1978_, sizeof(void*)*3 + 2);
v_trace_1984_ = lean_ctor_get(v_a_1978_, 1);
v_buildTime_1985_ = lean_ctor_get(v_a_1978_, 2);
v_isSharedCheck_2026_ = !lean_is_exclusive(v_a_1978_);
if (v_isSharedCheck_2026_ == 0)
{
v___x_1987_ = v_a_1978_;
v_isShared_1988_ = v_isSharedCheck_2026_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_buildTime_1985_);
lean_inc(v_trace_1984_);
lean_inc(v_log_1980_);
lean_dec(v_a_1978_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_2026_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
lean_object* v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; uint8_t v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_1989_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__2));
v___x_1990_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__5));
v___x_1991_ = lean_unsigned_to_nat(5u);
v___x_1992_ = lean_mk_empty_array_with_capacity(v___x_1991_);
lean_dec_ref(v___x_1992_);
v___x_1993_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7, &l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__7);
v___x_1994_ = lean_array_push(v___x_1993_, v___y_1837_);
v___x_1995_ = lean_array_push(v___x_1994_, v___x_1990_);
v___x_1996_ = lean_array_push(v___x_1995_, v___x_1976_);
v___x_1997_ = lean_box(0);
v___x_1998_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__4___closed__8));
v___x_1999_ = 0;
v___x_2000_ = lean_alloc_ctor(0, 5, 2);
lean_ctor_set(v___x_2000_, 0, v___x_1979_);
lean_ctor_set(v___x_2000_, 1, v___x_1989_);
lean_ctor_set(v___x_2000_, 2, v___x_1996_);
lean_ctor_set(v___x_2000_, 3, v___x_1997_);
lean_ctor_set(v___x_2000_, 4, v___x_1998_);
lean_ctor_set_uint8(v___x_2000_, sizeof(void*)*5, v___x_1840_);
lean_ctor_set_uint8(v___x_2000_, sizeof(void*)*5 + 1, v___x_1999_);
v___x_2001_ = l_Lake_proc(v___x_2000_, v___x_1999_, v___x_1997_, v_log_1980_);
if (lean_ptr_tag(v___x_2001_) == 0)
{
lean_object* v_a_2002_; lean_object* v_a_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2013_; 
v_a_2002_ = lean_ctor_get(v___x_2001_, 0);
v_a_2003_ = lean_ctor_get(v___x_2001_, 1);
v_isSharedCheck_2013_ = !lean_is_exclusive(v___x_2001_);
if (v_isSharedCheck_2013_ == 0)
{
v___x_2005_ = v___x_2001_;
v_isShared_2006_ = v_isSharedCheck_2013_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_a_2003_);
lean_inc(v_a_2002_);
lean_dec(v___x_2001_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2013_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___x_2008_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 0, v_a_2003_);
v___x_2008_ = v___x_1987_;
goto v_reusejp_2007_;
}
else
{
lean_object* v_reuseFailAlloc_2012_; 
v_reuseFailAlloc_2012_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2012_, 0, v_a_2003_);
lean_ctor_set(v_reuseFailAlloc_2012_, 1, v_trace_1984_);
lean_ctor_set(v_reuseFailAlloc_2012_, 2, v_buildTime_1985_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*3, v_action_1981_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*3 + 1, v_wantsRebuild_1982_);
lean_ctor_set_uint8(v_reuseFailAlloc_2012_, sizeof(void*)*3 + 2, v_canceled_1983_);
v___x_2008_ = v_reuseFailAlloc_2012_;
goto v_reusejp_2007_;
}
v_reusejp_2007_:
{
lean_object* v___x_2010_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 1, v___x_2008_);
v___x_2010_ = v___x_2005_;
goto v_reusejp_2009_;
}
else
{
lean_object* v_reuseFailAlloc_2011_; 
v_reuseFailAlloc_2011_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2011_, 0, v_a_2002_);
lean_ctor_set(v_reuseFailAlloc_2011_, 1, v___x_2008_);
v___x_2010_ = v_reuseFailAlloc_2011_;
goto v_reusejp_2009_;
}
v_reusejp_2009_:
{
return v___x_2010_;
}
}
}
}
else
{
lean_object* v_a_2014_; lean_object* v_a_2015_; lean_object* v___x_2017_; uint8_t v_isShared_2018_; uint8_t v_isSharedCheck_2025_; 
v_a_2014_ = lean_ctor_get(v___x_2001_, 0);
v_a_2015_ = lean_ctor_get(v___x_2001_, 1);
v_isSharedCheck_2025_ = !lean_is_exclusive(v___x_2001_);
if (v_isSharedCheck_2025_ == 0)
{
v___x_2017_ = v___x_2001_;
v_isShared_2018_ = v_isSharedCheck_2025_;
goto v_resetjp_2016_;
}
else
{
lean_inc(v_a_2015_);
lean_inc(v_a_2014_);
lean_dec(v___x_2001_);
v___x_2017_ = lean_box(0);
v_isShared_2018_ = v_isSharedCheck_2025_;
goto v_resetjp_2016_;
}
v_resetjp_2016_:
{
lean_object* v___x_2020_; 
if (v_isShared_1988_ == 0)
{
lean_ctor_set(v___x_1987_, 0, v_a_2015_);
v___x_2020_ = v___x_1987_;
goto v_reusejp_2019_;
}
else
{
lean_object* v_reuseFailAlloc_2024_; 
v_reuseFailAlloc_2024_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2024_, 0, v_a_2015_);
lean_ctor_set(v_reuseFailAlloc_2024_, 1, v_trace_1984_);
lean_ctor_set(v_reuseFailAlloc_2024_, 2, v_buildTime_1985_);
lean_ctor_set_uint8(v_reuseFailAlloc_2024_, sizeof(void*)*3, v_action_1981_);
lean_ctor_set_uint8(v_reuseFailAlloc_2024_, sizeof(void*)*3 + 1, v_wantsRebuild_1982_);
lean_ctor_set_uint8(v_reuseFailAlloc_2024_, sizeof(void*)*3 + 2, v_canceled_1983_);
v___x_2020_ = v_reuseFailAlloc_2024_;
goto v_reusejp_2019_;
}
v_reusejp_2019_:
{
lean_object* v___x_2022_; 
if (v_isShared_2018_ == 0)
{
lean_ctor_set(v___x_2017_, 1, v___x_2020_);
v___x_2022_ = v___x_2017_;
goto v_reusejp_2021_;
}
else
{
lean_object* v_reuseFailAlloc_2023_; 
v_reuseFailAlloc_2023_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2023_, 0, v_a_2014_);
lean_ctor_set(v_reuseFailAlloc_2023_, 1, v___x_2020_);
v___x_2022_ = v_reuseFailAlloc_2023_;
goto v_reusejp_2021_;
}
v_reusejp_2021_:
{
return v___x_2022_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_2055_; uint8_t v_isShared_2056_; uint8_t v_isSharedCheck_2067_; 
lean_inc(v_buildTime_1973_);
lean_inc_ref(v_trace_1972_);
lean_inc_ref(v_log_1968_);
lean_dec_ref(v_oFiles_1838_);
lean_dec_ref(v___y_1837_);
v_isSharedCheck_2067_ = !lean_is_exclusive(v___y_1847_);
if (v_isSharedCheck_2067_ == 0)
{
lean_object* v_unused_2068_; lean_object* v_unused_2069_; lean_object* v_unused_2070_; 
v_unused_2068_ = lean_ctor_get(v___y_1847_, 2);
lean_dec(v_unused_2068_);
v_unused_2069_ = lean_ctor_get(v___y_1847_, 1);
lean_dec(v_unused_2069_);
v_unused_2070_ = lean_ctor_get(v___y_1847_, 0);
lean_dec(v_unused_2070_);
v___x_2055_ = v___y_1847_;
v_isShared_2056_ = v_isSharedCheck_2067_;
goto v_resetjp_2054_;
}
else
{
lean_dec(v___y_1847_);
v___x_2055_ = lean_box(0);
v_isShared_2056_ = v_isSharedCheck_2067_;
goto v_resetjp_2054_;
}
v_resetjp_2054_:
{
lean_object* v_a_2057_; lean_object* v___x_2058_; uint8_t v___x_2059_; lean_object* v___x_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2064_; 
v_a_2057_ = lean_ctor_get(v___x_1974_, 0);
lean_inc(v_a_2057_);
lean_dec_ref_known(v___x_1974_, 1);
v___x_2058_ = lean_io_error_to_string(v_a_2057_);
v___x_2059_ = 3;
v___x_2060_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2060_, 0, v___x_2058_);
lean_ctor_set_uint8(v___x_2060_, sizeof(void*)*1, v___x_2059_);
v___x_2061_ = lean_array_get_size(v_log_1968_);
v___x_2062_ = lean_array_push(v_log_1968_, v___x_2060_);
if (v_isShared_2056_ == 0)
{
lean_ctor_set(v___x_2055_, 0, v___x_2062_);
v___x_2064_ = v___x_2055_;
goto v_reusejp_2063_;
}
else
{
lean_object* v_reuseFailAlloc_2066_; 
v_reuseFailAlloc_2066_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2066_, 0, v___x_2062_);
lean_ctor_set(v_reuseFailAlloc_2066_, 1, v_trace_1972_);
lean_ctor_set(v_reuseFailAlloc_2066_, 2, v_buildTime_1973_);
lean_ctor_set_uint8(v_reuseFailAlloc_2066_, sizeof(void*)*3, v_action_1969_);
lean_ctor_set_uint8(v_reuseFailAlloc_2066_, sizeof(void*)*3 + 1, v_wantsRebuild_1970_);
lean_ctor_set_uint8(v_reuseFailAlloc_2066_, sizeof(void*)*3 + 2, v_canceled_1971_);
v___x_2064_ = v_reuseFailAlloc_2066_;
goto v_reusejp_2063_;
}
v_reusejp_2063_:
{
lean_object* v___x_2065_; 
v___x_2065_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2065_, 0, v___x_2061_);
lean_ctor_set(v___x_2065_, 1, v___x_2064_);
return v___x_2065_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__0___boxed(lean_object* v_bootstrap_2071_, lean_object* v___y_2072_, lean_object* v_oFiles_2073_, lean_object* v_shouldExport_2074_, lean_object* v___x_2075_, lean_object* v___x_2076_, lean_object* v___y_2077_, lean_object* v___y_2078_, lean_object* v___y_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_){
_start:
{
uint8_t v_bootstrap_boxed_2084_; uint8_t v_shouldExport_boxed_2085_; uint8_t v___x_4075__boxed_2086_; size_t v___x_4076__boxed_2087_; lean_object* v_res_2088_; 
v_bootstrap_boxed_2084_ = lean_unbox(v_bootstrap_2071_);
v_shouldExport_boxed_2085_ = lean_unbox(v_shouldExport_2074_);
v___x_4075__boxed_2086_ = lean_unbox(v___x_2075_);
v___x_4076__boxed_2087_ = lean_unbox_usize(v___x_2076_);
lean_dec(v___x_2076_);
v_res_2088_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__0(v_bootstrap_boxed_2084_, v___y_2072_, v_oFiles_2073_, v_shouldExport_boxed_2085_, v___x_4075__boxed_2086_, v___x_4076__boxed_2087_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_);
lean_dec_ref(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec(v___y_2078_);
lean_dec_ref(v___y_2077_);
return v_res_2088_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__1(uint8_t v_bootstrap_2089_, lean_object* v___y_2090_, uint8_t v_shouldExport_2091_, uint8_t v___x_2092_, size_t v___x_2093_, lean_object* v_oFiles_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___y_2106_; uint8_t v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; 
v___x_2102_ = lean_box(v_bootstrap_2089_);
v___x_2103_ = lean_box(v_shouldExport_2091_);
v___x_2104_ = lean_box(v___x_2092_);
v___x_2105_ = lean_box_usize(v___x_2093_);
lean_inc_ref(v___y_2090_);
v___y_2106_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__0___boxed), 13, 6);
lean_closure_set(v___y_2106_, 0, v___x_2102_);
lean_closure_set(v___y_2106_, 1, v___y_2090_);
lean_closure_set(v___y_2106_, 2, v_oFiles_2094_);
lean_closure_set(v___y_2106_, 3, v___x_2103_);
lean_closure_set(v___y_2106_, 4, v___x_2104_);
lean_closure_set(v___y_2106_, 5, v___x_2105_);
v___x_2107_ = 0;
v___x_2108_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__5___closed__0));
v___x_2109_ = l_Lake_buildArtifactUnlessUpToDate(v___y_2090_, v___y_2106_, v___x_2107_, v___x_2108_, v___x_2092_, v___x_2107_, v___x_2107_, v___y_2095_, v___y_2096_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_);
if (lean_ptr_tag(v___x_2109_) == 0)
{
lean_object* v_a_2110_; lean_object* v_a_2111_; lean_object* v___x_2113_; uint8_t v_isShared_2114_; uint8_t v_isSharedCheck_2119_; 
v_a_2110_ = lean_ctor_get(v___x_2109_, 0);
v_a_2111_ = lean_ctor_get(v___x_2109_, 1);
v_isSharedCheck_2119_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2119_ == 0)
{
v___x_2113_ = v___x_2109_;
v_isShared_2114_ = v_isSharedCheck_2119_;
goto v_resetjp_2112_;
}
else
{
lean_inc(v_a_2111_);
lean_inc(v_a_2110_);
lean_dec(v___x_2109_);
v___x_2113_ = lean_box(0);
v_isShared_2114_ = v_isSharedCheck_2119_;
goto v_resetjp_2112_;
}
v_resetjp_2112_:
{
lean_object* v_path_2115_; lean_object* v___x_2117_; 
v_path_2115_ = lean_ctor_get(v_a_2110_, 1);
lean_inc_ref(v_path_2115_);
lean_dec(v_a_2110_);
if (v_isShared_2114_ == 0)
{
lean_ctor_set(v___x_2113_, 0, v_path_2115_);
v___x_2117_ = v___x_2113_;
goto v_reusejp_2116_;
}
else
{
lean_object* v_reuseFailAlloc_2118_; 
v_reuseFailAlloc_2118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2118_, 0, v_path_2115_);
lean_ctor_set(v_reuseFailAlloc_2118_, 1, v_a_2111_);
v___x_2117_ = v_reuseFailAlloc_2118_;
goto v_reusejp_2116_;
}
v_reusejp_2116_:
{
return v___x_2117_;
}
}
}
else
{
lean_object* v_a_2120_; lean_object* v_a_2121_; lean_object* v___x_2123_; uint8_t v_isShared_2124_; uint8_t v_isSharedCheck_2128_; 
v_a_2120_ = lean_ctor_get(v___x_2109_, 0);
v_a_2121_ = lean_ctor_get(v___x_2109_, 1);
v_isSharedCheck_2128_ = !lean_is_exclusive(v___x_2109_);
if (v_isSharedCheck_2128_ == 0)
{
v___x_2123_ = v___x_2109_;
v_isShared_2124_ = v_isSharedCheck_2128_;
goto v_resetjp_2122_;
}
else
{
lean_inc(v_a_2121_);
lean_inc(v_a_2120_);
lean_dec(v___x_2109_);
v___x_2123_ = lean_box(0);
v_isShared_2124_ = v_isSharedCheck_2128_;
goto v_resetjp_2122_;
}
v_resetjp_2122_:
{
lean_object* v___x_2126_; 
if (v_isShared_2124_ == 0)
{
v___x_2126_ = v___x_2123_;
goto v_reusejp_2125_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v_a_2120_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_a_2121_);
v___x_2126_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2125_;
}
v_reusejp_2125_:
{
return v___x_2126_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__1___boxed(lean_object* v_bootstrap_2129_, lean_object* v___y_2130_, lean_object* v_shouldExport_2131_, lean_object* v___x_2132_, lean_object* v___x_2133_, lean_object* v_oFiles_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_, lean_object* v___y_2137_, lean_object* v___y_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_){
_start:
{
uint8_t v_bootstrap_boxed_2142_; uint8_t v_shouldExport_boxed_2143_; uint8_t v___x_4475__boxed_2144_; size_t v___x_4476__boxed_2145_; lean_object* v_res_2146_; 
v_bootstrap_boxed_2142_ = lean_unbox(v_bootstrap_2129_);
v_shouldExport_boxed_2143_ = lean_unbox(v_shouldExport_2131_);
v___x_4475__boxed_2144_ = lean_unbox(v___x_2132_);
v___x_4476__boxed_2145_ = lean_unbox_usize(v___x_2133_);
lean_dec(v___x_2133_);
v_res_2146_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__1(v_bootstrap_boxed_2142_, v___y_2130_, v_shouldExport_boxed_2143_, v___x_4475__boxed_2144_, v___x_4476__boxed_2145_, v_oFiles_2134_, v___y_2135_, v___y_2136_, v___y_2137_, v___y_2138_, v___y_2139_, v___y_2140_);
lean_dec_ref(v___y_2139_);
lean_dec_ref(v___y_2138_);
lean_dec(v___y_2137_);
lean_dec(v___y_2136_);
return v_res_2146_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0(lean_object* v_a_2147_, size_t v_sz_2148_, size_t v_i_2149_, lean_object* v_bs_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
uint8_t v___x_2158_; 
v___x_2158_ = lean_usize_dec_lt(v_i_2149_, v_sz_2148_);
if (v___x_2158_ == 0)
{
lean_object* v___x_2159_; 
lean_dec_ref(v___y_2151_);
lean_dec_ref(v_a_2147_);
v___x_2159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2159_, 0, v_bs_2150_);
lean_ctor_set(v___x_2159_, 1, v___y_2156_);
return v___x_2159_;
}
else
{
lean_object* v_v_2160_; lean_object* v___x_2161_; lean_object* v_bs_x27_2162_; lean_object* v___x_2163_; 
v_v_2160_ = lean_array_uget(v_bs_2150_, v_i_2149_);
v___x_2161_ = lean_unsigned_to_nat(0u);
v_bs_x27_2162_ = lean_array_uset(v_bs_2150_, v_i_2149_, v___x_2161_);
lean_inc_ref(v___y_2151_);
lean_inc_ref(v_a_2147_);
v___x_2163_ = l_Lake_ModuleFacet_fetch___redArg(v_v_2160_, v_a_2147_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
if (lean_ptr_tag(v___x_2163_) == 0)
{
lean_object* v_a_2164_; lean_object* v_a_2165_; size_t v___x_2166_; size_t v___x_2167_; lean_object* v___x_2168_; 
v_a_2164_ = lean_ctor_get(v___x_2163_, 0);
lean_inc(v_a_2164_);
v_a_2165_ = lean_ctor_get(v___x_2163_, 1);
lean_inc(v_a_2165_);
lean_dec_ref_known(v___x_2163_, 2);
v___x_2166_ = ((size_t)1ULL);
v___x_2167_ = lean_usize_add(v_i_2149_, v___x_2166_);
v___x_2168_ = lean_array_uset(v_bs_x27_2162_, v_i_2149_, v_a_2164_);
v_i_2149_ = v___x_2167_;
v_bs_2150_ = v___x_2168_;
v___y_2156_ = v_a_2165_;
goto _start;
}
else
{
lean_object* v_a_2170_; lean_object* v_a_2171_; lean_object* v___x_2173_; uint8_t v_isShared_2174_; uint8_t v_isSharedCheck_2178_; 
lean_dec_ref(v_bs_x27_2162_);
lean_dec_ref(v___y_2151_);
lean_dec_ref(v_a_2147_);
v_a_2170_ = lean_ctor_get(v___x_2163_, 0);
v_a_2171_ = lean_ctor_get(v___x_2163_, 1);
v_isSharedCheck_2178_ = !lean_is_exclusive(v___x_2163_);
if (v_isSharedCheck_2178_ == 0)
{
v___x_2173_ = v___x_2163_;
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
else
{
lean_inc(v_a_2171_);
lean_inc(v_a_2170_);
lean_dec(v___x_2163_);
v___x_2173_ = lean_box(0);
v_isShared_2174_ = v_isSharedCheck_2178_;
goto v_resetjp_2172_;
}
v_resetjp_2172_:
{
lean_object* v___x_2176_; 
if (v_isShared_2174_ == 0)
{
v___x_2176_ = v___x_2173_;
goto v_reusejp_2175_;
}
else
{
lean_object* v_reuseFailAlloc_2177_; 
v_reuseFailAlloc_2177_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2177_, 0, v_a_2170_);
lean_ctor_set(v_reuseFailAlloc_2177_, 1, v_a_2171_);
v___x_2176_ = v_reuseFailAlloc_2177_;
goto v_reusejp_2175_;
}
v_reusejp_2175_:
{
return v___x_2176_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0___boxed(lean_object* v_a_2179_, lean_object* v_sz_2180_, lean_object* v_i_2181_, lean_object* v_bs_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_){
_start:
{
size_t v_sz_boxed_2190_; size_t v_i_boxed_2191_; lean_object* v_res_2192_; 
v_sz_boxed_2190_ = lean_unbox_usize(v_sz_2180_);
lean_dec(v_sz_2180_);
v_i_boxed_2191_ = lean_unbox_usize(v_i_2181_);
lean_dec(v_i_2181_);
v_res_2192_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0(v_a_2179_, v_sz_boxed_2190_, v_i_boxed_2191_, v_bs_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_);
lean_dec_ref(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec(v___y_2184_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__4(uint8_t v_shouldExport_2193_, lean_object* v_as_2194_, size_t v_i_2195_, size_t v_stop_2196_, lean_object* v_b_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_, lean_object* v___y_2200_, lean_object* v___y_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_){
_start:
{
uint8_t v___x_2205_; 
v___x_2205_ = lean_usize_dec_eq(v_i_2195_, v_stop_2196_);
if (v___x_2205_ == 0)
{
lean_object* v___x_2206_; lean_object* v_lib_2207_; lean_object* v_config_2208_; lean_object* v_nativeFacets_2209_; lean_object* v___x_2210_; lean_object* v___x_2211_; size_t v_sz_2212_; size_t v___x_2213_; lean_object* v___x_2214_; 
v___x_2206_ = lean_array_uget_borrowed(v_as_2194_, v_i_2195_);
v_lib_2207_ = lean_ctor_get(v___x_2206_, 0);
v_config_2208_ = lean_ctor_get(v_lib_2207_, 2);
v_nativeFacets_2209_ = lean_ctor_get(v_config_2208_, 8);
v___x_2210_ = lean_box(v_shouldExport_2193_);
lean_inc_ref(v_nativeFacets_2209_);
v___x_2211_ = lean_apply_1(v_nativeFacets_2209_, v___x_2210_);
v_sz_2212_ = lean_array_size(v___x_2211_);
v___x_2213_ = ((size_t)0ULL);
lean_inc_ref(v___y_2198_);
lean_inc(v___x_2206_);
v___x_2214_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0(v___x_2206_, v_sz_2212_, v___x_2213_, v___x_2211_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_, v___y_2202_, v___y_2203_);
if (lean_ptr_tag(v___x_2214_) == 0)
{
lean_object* v_a_2215_; lean_object* v_a_2216_; lean_object* v___x_2217_; size_t v___x_2218_; size_t v___x_2219_; 
v_a_2215_ = lean_ctor_get(v___x_2214_, 0);
lean_inc(v_a_2215_);
v_a_2216_ = lean_ctor_get(v___x_2214_, 1);
lean_inc(v_a_2216_);
lean_dec_ref_known(v___x_2214_, 2);
v___x_2217_ = l_Array_append___redArg(v_b_2197_, v_a_2215_);
lean_dec(v_a_2215_);
v___x_2218_ = ((size_t)1ULL);
v___x_2219_ = lean_usize_add(v_i_2195_, v___x_2218_);
v_i_2195_ = v___x_2219_;
v_b_2197_ = v___x_2217_;
v___y_2203_ = v_a_2216_;
goto _start;
}
else
{
lean_dec_ref(v___y_2198_);
lean_dec_ref(v_b_2197_);
return v___x_2214_;
}
}
else
{
lean_object* v___x_2221_; 
lean_dec_ref(v___y_2198_);
v___x_2221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2221_, 0, v_b_2197_);
lean_ctor_set(v___x_2221_, 1, v___y_2203_);
return v___x_2221_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__4___boxed(lean_object* v_shouldExport_2222_, lean_object* v_as_2223_, lean_object* v_i_2224_, lean_object* v_stop_2225_, lean_object* v_b_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_){
_start:
{
uint8_t v_shouldExport_boxed_2234_; size_t v_i_boxed_2235_; size_t v_stop_boxed_2236_; lean_object* v_res_2237_; 
v_shouldExport_boxed_2234_ = lean_unbox(v_shouldExport_2222_);
v_i_boxed_2235_ = lean_unbox_usize(v_i_2224_);
lean_dec(v_i_2224_);
v_stop_boxed_2236_ = lean_unbox_usize(v_stop_2225_);
lean_dec(v_stop_2225_);
v_res_2237_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__4(v_shouldExport_boxed_2234_, v_as_2223_, v_i_boxed_2235_, v_stop_boxed_2236_, v_b_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
lean_dec_ref(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec(v___y_2228_);
lean_dec_ref(v_as_2223_);
return v_res_2237_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__2(lean_object* v_config_2238_, lean_object* v_config_2239_, uint8_t v_shouldExport_2240_, uint8_t v___x_2241_, lean_object* v___x_2242_, lean_object* v___x_2243_, lean_object* v_pkg_2244_, lean_object* v_dir_2245_, lean_object* v_self_2246_, lean_object* v___x_2247_, lean_object* v___y_2248_, lean_object* v___y_2249_, lean_object* v___y_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_){
_start:
{
uint8_t v___y_2256_; size_t v___y_2257_; lean_object* v___y_2258_; lean_object* v___y_2259_; lean_object* v___y_2260_; lean_object* v___y_2261_; lean_object* v_a_2276_; lean_object* v_a_2277_; lean_object* v___x_2319_; 
lean_inc_ref(v___y_2248_);
lean_inc_ref(v___y_2252_);
lean_inc_ref(v___y_2251_);
lean_inc(v___y_2250_);
lean_inc(v___x_2243_);
v___x_2319_ = lean_apply_7(v___y_2248_, v___x_2247_, v___x_2243_, v___y_2250_, v___y_2251_, v___y_2252_, v___y_2253_, lean_box(0));
if (lean_ptr_tag(v___x_2319_) == 0)
{
lean_object* v_a_2320_; lean_object* v_a_2321_; lean_object* v___x_2322_; 
v_a_2320_ = lean_ctor_get(v___x_2319_, 0);
lean_inc(v_a_2320_);
v_a_2321_ = lean_ctor_get(v___x_2319_, 1);
lean_inc(v_a_2321_);
lean_dec_ref_known(v___x_2319_, 2);
v___x_2322_ = l_Lake_Job_await___redArg(v_a_2320_, v_a_2321_);
if (lean_ptr_tag(v___x_2322_) == 0)
{
lean_object* v_a_2323_; lean_object* v_a_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; 
v_a_2323_ = lean_ctor_get(v___x_2322_, 0);
lean_inc(v_a_2323_);
v_a_2324_ = lean_ctor_get(v___x_2322_, 1);
lean_inc(v_a_2324_);
lean_dec_ref_known(v___x_2322_, 2);
v___x_2325_ = lean_unsigned_to_nat(0u);
v___x_2326_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__2));
v___x_2327_ = lean_array_get_size(v_a_2323_);
v___x_2328_ = lean_nat_dec_lt(v___x_2325_, v___x_2327_);
if (v___x_2328_ == 0)
{
lean_dec(v_a_2323_);
v_a_2276_ = v___x_2326_;
v_a_2277_ = v_a_2324_;
goto v___jp_2275_;
}
else
{
size_t v___x_2329_; size_t v___x_2330_; lean_object* v___x_2331_; 
v___x_2329_ = ((size_t)0ULL);
v___x_2330_ = lean_usize_of_nat(v___x_2327_);
lean_inc_ref(v___y_2248_);
v___x_2331_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__4(v_shouldExport_2240_, v_a_2323_, v___x_2329_, v___x_2330_, v___x_2326_, v___y_2248_, v___x_2243_, v___y_2250_, v___y_2251_, v___y_2252_, v_a_2324_);
lean_dec(v_a_2323_);
if (lean_ptr_tag(v___x_2331_) == 0)
{
lean_object* v_a_2332_; lean_object* v_a_2333_; 
v_a_2332_ = lean_ctor_get(v___x_2331_, 0);
lean_inc(v_a_2332_);
v_a_2333_ = lean_ctor_get(v___x_2331_, 1);
lean_inc(v_a_2333_);
lean_dec_ref_known(v___x_2331_, 2);
v_a_2276_ = v_a_2332_;
v_a_2277_ = v_a_2333_;
goto v___jp_2275_;
}
else
{
lean_object* v_a_2334_; lean_object* v_a_2335_; lean_object* v___x_2337_; uint8_t v_isShared_2338_; uint8_t v_isSharedCheck_2342_; 
lean_dec_ref(v___y_2248_);
lean_dec_ref(v_self_2246_);
lean_dec_ref(v_dir_2245_);
lean_dec_ref(v_pkg_2244_);
lean_dec(v___x_2243_);
lean_dec(v___x_2242_);
lean_dec_ref(v_config_2238_);
v_a_2334_ = lean_ctor_get(v___x_2331_, 0);
v_a_2335_ = lean_ctor_get(v___x_2331_, 1);
v_isSharedCheck_2342_ = !lean_is_exclusive(v___x_2331_);
if (v_isSharedCheck_2342_ == 0)
{
v___x_2337_ = v___x_2331_;
v_isShared_2338_ = v_isSharedCheck_2342_;
goto v_resetjp_2336_;
}
else
{
lean_inc(v_a_2335_);
lean_inc(v_a_2334_);
lean_dec(v___x_2331_);
v___x_2337_ = lean_box(0);
v_isShared_2338_ = v_isSharedCheck_2342_;
goto v_resetjp_2336_;
}
v_resetjp_2336_:
{
lean_object* v___x_2340_; 
if (v_isShared_2338_ == 0)
{
v___x_2340_ = v___x_2337_;
goto v_reusejp_2339_;
}
else
{
lean_object* v_reuseFailAlloc_2341_; 
v_reuseFailAlloc_2341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2341_, 0, v_a_2334_);
lean_ctor_set(v_reuseFailAlloc_2341_, 1, v_a_2335_);
v___x_2340_ = v_reuseFailAlloc_2341_;
goto v_reusejp_2339_;
}
v_reusejp_2339_:
{
return v___x_2340_;
}
}
}
}
}
else
{
lean_object* v_a_2343_; lean_object* v_a_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2351_; 
lean_dec_ref(v___y_2248_);
lean_dec_ref(v_self_2246_);
lean_dec_ref(v_dir_2245_);
lean_dec_ref(v_pkg_2244_);
lean_dec(v___x_2243_);
lean_dec(v___x_2242_);
lean_dec_ref(v_config_2238_);
v_a_2343_ = lean_ctor_get(v___x_2322_, 0);
v_a_2344_ = lean_ctor_get(v___x_2322_, 1);
v_isSharedCheck_2351_ = !lean_is_exclusive(v___x_2322_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2346_ = v___x_2322_;
v_isShared_2347_ = v_isSharedCheck_2351_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_a_2344_);
lean_inc(v_a_2343_);
lean_dec(v___x_2322_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2351_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2349_; 
if (v_isShared_2347_ == 0)
{
v___x_2349_ = v___x_2346_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_a_2343_);
lean_ctor_set(v_reuseFailAlloc_2350_, 1, v_a_2344_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
}
}
else
{
lean_object* v_a_2352_; lean_object* v_a_2353_; lean_object* v___x_2355_; uint8_t v_isShared_2356_; uint8_t v_isSharedCheck_2360_; 
lean_dec_ref(v___y_2248_);
lean_dec_ref(v_self_2246_);
lean_dec_ref(v_dir_2245_);
lean_dec_ref(v_pkg_2244_);
lean_dec(v___x_2243_);
lean_dec(v___x_2242_);
lean_dec_ref(v_config_2238_);
v_a_2352_ = lean_ctor_get(v___x_2319_, 0);
v_a_2353_ = lean_ctor_get(v___x_2319_, 1);
v_isSharedCheck_2360_ = !lean_is_exclusive(v___x_2319_);
if (v_isSharedCheck_2360_ == 0)
{
v___x_2355_ = v___x_2319_;
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
else
{
lean_inc(v_a_2353_);
lean_inc(v_a_2352_);
lean_dec(v___x_2319_);
v___x_2355_ = lean_box(0);
v_isShared_2356_ = v_isSharedCheck_2360_;
goto v_resetjp_2354_;
}
v_resetjp_2354_:
{
lean_object* v___x_2358_; 
if (v_isShared_2356_ == 0)
{
v___x_2358_ = v___x_2355_;
goto v_reusejp_2357_;
}
else
{
lean_object* v_reuseFailAlloc_2359_; 
v_reuseFailAlloc_2359_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2359_, 0, v_a_2352_);
lean_ctor_set(v_reuseFailAlloc_2359_, 1, v_a_2353_);
v___x_2358_ = v_reuseFailAlloc_2359_;
goto v_reusejp_2357_;
}
v_reusejp_2357_:
{
return v___x_2358_;
}
}
}
v___jp_2255_:
{
lean_object* v___x_2262_; lean_object* v___x_2263_; lean_object* v___x_2264_; lean_object* v___x_2265_; lean_object* v___f_2266_; lean_object* v___x_2267_; lean_object* v___x_2268_; lean_object* v___x_2269_; lean_object* v___x_2270_; uint8_t v___x_2271_; lean_object* v___x_2272_; lean_object* v___x_2273_; lean_object* v___x_2274_; 
v___x_2262_ = lean_box(v___y_2256_);
v___x_2263_ = lean_box(v_shouldExport_2240_);
v___x_2264_ = lean_box(v___x_2241_);
v___x_2265_ = lean_box_usize(v___y_2257_);
v___f_2266_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__1___boxed), 13, 5);
lean_closure_set(v___f_2266_, 0, v___x_2262_);
lean_closure_set(v___f_2266_, 1, v___y_2261_);
lean_closure_set(v___f_2266_, 2, v___x_2263_);
lean_closure_set(v___f_2266_, 3, v___x_2264_);
lean_closure_set(v___f_2266_, 4, v___x_2265_);
v___x_2267_ = l_Array_append___redArg(v___y_2258_, v___y_2260_);
lean_dec_ref(v___y_2260_);
v___x_2268_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__0));
v___x_2269_ = l_Lake_Job_collectArray___redArg(v___x_2267_, v___x_2268_);
lean_dec_ref(v___x_2267_);
v___x_2270_ = lean_unsigned_to_nat(0u);
v___x_2271_ = 0;
v___x_2272_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1);
v___x_2273_ = l_Lake_Job_mapM___redArg(v___x_2242_, v___x_2269_, v___f_2266_, v___x_2270_, v___x_2271_, v___y_2248_, v___x_2243_, v___y_2250_, v___y_2251_, v___y_2252_, v___x_2272_);
lean_dec(v___x_2243_);
v___x_2274_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2274_, 0, v___x_2273_);
lean_ctor_set(v___x_2274_, 1, v___y_2259_);
return v___x_2274_;
}
v___jp_2275_:
{
lean_object* v_toLeanConfig_2278_; lean_object* v_toLeanConfig_2279_; uint8_t v_bootstrap_2280_; lean_object* v_buildDir_2281_; lean_object* v_nativeLibDir_2282_; lean_object* v_moreLinkObjs_2283_; lean_object* v_moreLinkObjs_2284_; lean_object* v___x_2285_; size_t v_sz_2286_; size_t v___x_2287_; lean_object* v___x_2288_; 
v_toLeanConfig_2278_ = lean_ctor_get(v_config_2238_, 1);
lean_inc_ref(v_toLeanConfig_2278_);
v_toLeanConfig_2279_ = lean_ctor_get(v_config_2239_, 0);
v_bootstrap_2280_ = lean_ctor_get_uint8(v_config_2238_, sizeof(void*)*29);
v_buildDir_2281_ = lean_ctor_get(v_config_2238_, 5);
lean_inc_ref(v_buildDir_2281_);
v_nativeLibDir_2282_ = lean_ctor_get(v_config_2238_, 7);
lean_inc_ref(v_nativeLibDir_2282_);
lean_dec_ref(v_config_2238_);
v_moreLinkObjs_2283_ = lean_ctor_get(v_toLeanConfig_2278_, 6);
lean_inc_ref(v_moreLinkObjs_2283_);
lean_dec_ref(v_toLeanConfig_2278_);
v_moreLinkObjs_2284_ = lean_ctor_get(v_toLeanConfig_2279_, 6);
v___x_2285_ = l_Array_append___redArg(v_moreLinkObjs_2283_, v_moreLinkObjs_2284_);
v_sz_2286_ = lean_array_size(v___x_2285_);
v___x_2287_ = ((size_t)0ULL);
lean_inc_ref(v___y_2248_);
v___x_2288_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__2(v_pkg_2244_, v_sz_2286_, v___x_2287_, v___x_2285_, v___y_2248_, v___x_2243_, v___y_2250_, v___y_2251_, v___y_2252_, v_a_2277_);
if (lean_ptr_tag(v___x_2288_) == 0)
{
if (v_shouldExport_2240_ == 0)
{
lean_object* v_a_2289_; lean_object* v_a_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
v_a_2289_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_a_2289_);
v_a_2290_ = lean_ctor_get(v___x_2288_, 1);
lean_inc(v_a_2290_);
lean_dec_ref_known(v___x_2288_, 2);
v___x_2291_ = l_System_FilePath_normalize(v_buildDir_2281_);
v___x_2292_ = l_Lake_joinRelative(v_dir_2245_, v___x_2291_);
v___x_2293_ = l_System_FilePath_normalize(v_nativeLibDir_2282_);
v___x_2294_ = l_Lake_joinRelative(v___x_2292_, v___x_2293_);
v___x_2295_ = l_Lake_LeanLib_libName(v_self_2246_);
v___x_2296_ = l_Lake_nameToStaticLib(v___x_2295_, v_shouldExport_2240_);
v___x_2297_ = l_Lake_joinRelative(v___x_2294_, v___x_2296_);
v___y_2256_ = v_bootstrap_2280_;
v___y_2257_ = v___x_2287_;
v___y_2258_ = v_a_2276_;
v___y_2259_ = v_a_2290_;
v___y_2260_ = v_a_2289_;
v___y_2261_ = v___x_2297_;
goto v___jp_2255_;
}
else
{
lean_object* v_a_2298_; lean_object* v_a_2299_; lean_object* v___x_2300_; lean_object* v___x_2301_; lean_object* v___x_2302_; lean_object* v___x_2303_; lean_object* v___x_2304_; uint8_t v___x_2305_; lean_object* v___x_2306_; lean_object* v___x_2307_; lean_object* v___x_2308_; lean_object* v___x_2309_; 
v_a_2298_ = lean_ctor_get(v___x_2288_, 0);
lean_inc(v_a_2298_);
v_a_2299_ = lean_ctor_get(v___x_2288_, 1);
lean_inc(v_a_2299_);
lean_dec_ref_known(v___x_2288_, 2);
v___x_2300_ = l_System_FilePath_normalize(v_buildDir_2281_);
v___x_2301_ = l_Lake_joinRelative(v_dir_2245_, v___x_2300_);
v___x_2302_ = l_System_FilePath_normalize(v_nativeLibDir_2282_);
v___x_2303_ = l_Lake_joinRelative(v___x_2301_, v___x_2302_);
v___x_2304_ = l_Lake_LeanLib_libName(v_self_2246_);
v___x_2305_ = 0;
v___x_2306_ = l_Lake_nameToStaticLib(v___x_2304_, v___x_2305_);
v___x_2307_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__1));
v___x_2308_ = l_System_FilePath_addExtension(v___x_2306_, v___x_2307_);
v___x_2309_ = l_Lake_joinRelative(v___x_2303_, v___x_2308_);
v___y_2256_ = v_bootstrap_2280_;
v___y_2257_ = v___x_2287_;
v___y_2258_ = v_a_2276_;
v___y_2259_ = v_a_2299_;
v___y_2260_ = v_a_2298_;
v___y_2261_ = v___x_2309_;
goto v___jp_2255_;
}
}
else
{
lean_object* v_a_2310_; lean_object* v_a_2311_; lean_object* v___x_2313_; uint8_t v_isShared_2314_; uint8_t v_isSharedCheck_2318_; 
lean_dec_ref(v_nativeLibDir_2282_);
lean_dec_ref(v_buildDir_2281_);
lean_dec_ref(v_a_2276_);
lean_dec_ref(v___y_2248_);
lean_dec_ref(v_self_2246_);
lean_dec_ref(v_dir_2245_);
lean_dec(v___x_2243_);
lean_dec(v___x_2242_);
v_a_2310_ = lean_ctor_get(v___x_2288_, 0);
v_a_2311_ = lean_ctor_get(v___x_2288_, 1);
v_isSharedCheck_2318_ = !lean_is_exclusive(v___x_2288_);
if (v_isSharedCheck_2318_ == 0)
{
v___x_2313_ = v___x_2288_;
v_isShared_2314_ = v_isSharedCheck_2318_;
goto v_resetjp_2312_;
}
else
{
lean_inc(v_a_2311_);
lean_inc(v_a_2310_);
lean_dec(v___x_2288_);
v___x_2313_ = lean_box(0);
v_isShared_2314_ = v_isSharedCheck_2318_;
goto v_resetjp_2312_;
}
v_resetjp_2312_:
{
lean_object* v___x_2316_; 
if (v_isShared_2314_ == 0)
{
v___x_2316_ = v___x_2313_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v_a_2310_);
lean_ctor_set(v_reuseFailAlloc_2317_, 1, v_a_2311_);
v___x_2316_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
return v___x_2316_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__2___boxed(lean_object** _args){
lean_object* v_config_2361_ = _args[0];
lean_object* v_config_2362_ = _args[1];
lean_object* v_shouldExport_2363_ = _args[2];
lean_object* v___x_2364_ = _args[3];
lean_object* v___x_2365_ = _args[4];
lean_object* v___x_2366_ = _args[5];
lean_object* v_pkg_2367_ = _args[6];
lean_object* v_dir_2368_ = _args[7];
lean_object* v_self_2369_ = _args[8];
lean_object* v___x_2370_ = _args[9];
lean_object* v___y_2371_ = _args[10];
lean_object* v___y_2372_ = _args[11];
lean_object* v___y_2373_ = _args[12];
lean_object* v___y_2374_ = _args[13];
lean_object* v___y_2375_ = _args[14];
lean_object* v___y_2376_ = _args[15];
lean_object* v___y_2377_ = _args[16];
_start:
{
uint8_t v_shouldExport_boxed_2378_; uint8_t v___x_4673__boxed_2379_; lean_object* v_res_2380_; 
v_shouldExport_boxed_2378_ = lean_unbox(v_shouldExport_2363_);
v___x_4673__boxed_2379_ = lean_unbox(v___x_2364_);
v_res_2380_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__2(v_config_2361_, v_config_2362_, v_shouldExport_boxed_2378_, v___x_4673__boxed_2379_, v___x_2365_, v___x_2366_, v_pkg_2367_, v_dir_2368_, v_self_2369_, v___x_2370_, v___y_2371_, v___y_2372_, v___y_2373_, v___y_2374_, v___y_2375_, v___y_2376_);
lean_dec_ref(v___y_2375_);
lean_dec_ref(v___y_2374_);
lean_dec(v___y_2373_);
lean_dec(v___y_2372_);
lean_dec(v_config_2362_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0(lean_object* v___y_2381_, lean_object* v_self_2382_, uint8_t v_shouldExport_2383_, lean_object* v_a_2384_, lean_object* v_a_2385_, lean_object* v_a_2386_, lean_object* v_a_2387_, lean_object* v_a_2388_){
_start:
{
lean_object* v_toBuildConfig_2390_; lean_object* v_registeredJobs_2391_; uint8_t v_verbosity_2392_; lean_object* v___x_2393_; lean_object* v___x_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; uint8_t v___x_2398_; lean_object* v___y_2400_; 
v_toBuildConfig_2390_ = lean_ctor_get(v_a_2387_, 0);
v_registeredJobs_2391_ = lean_ctor_get(v_a_2387_, 4);
v_verbosity_2392_ = lean_ctor_get_uint8(v_toBuildConfig_2390_, sizeof(void*)*6 + 4);
v___x_2393_ = l_Lake_instDataKindFilePath;
v___x_2394_ = lean_box(v_verbosity_2392_);
v___x_2395_ = lean_obj_tag_nat(v___x_2394_);
lean_dec(v___x_2394_);
v___x_2396_ = lean_unsigned_to_nat(2u);
v___x_2397_ = lean_nat_dec_eq(v___x_2395_, v___x_2396_);
v___x_2398_ = 1;
if (v___x_2397_ == 0)
{
lean_object* v___x_2445_; 
v___x_2445_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
v___y_2400_ = v___x_2445_;
goto v___jp_2399_;
}
else
{
if (v_shouldExport_2383_ == 0)
{
lean_object* v___x_2446_; 
v___x_2446_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__1));
v___y_2400_ = v___x_2446_;
goto v___jp_2399_;
}
else
{
lean_object* v___x_2447_; 
v___x_2447_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__2));
v___y_2400_ = v___x_2447_;
goto v___jp_2399_;
}
}
v___jp_2399_:
{
lean_object* v_pkg_2401_; lean_object* v_name_2402_; lean_object* v_config_2403_; lean_object* v_keyName_2404_; lean_object* v_dir_2405_; lean_object* v_config_2406_; lean_object* v___x_2407_; lean_object* v___x_2408_; lean_object* v___x_2409_; lean_object* v___x_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; lean_object* v___x_2414_; lean_object* v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___f_2418_; uint8_t v___x_2419_; lean_object* v___x_2420_; 
v_pkg_2401_ = lean_ctor_get(v_self_2382_, 0);
lean_inc_ref_n(v_pkg_2401_, 2);
v_name_2402_ = lean_ctor_get(v_self_2382_, 1);
v_config_2403_ = lean_ctor_get(v_self_2382_, 2);
lean_inc(v_config_2403_);
v_keyName_2404_ = lean_ctor_get(v_pkg_2401_, 2);
v_dir_2405_ = lean_ctor_get(v_pkg_2401_, 4);
lean_inc_ref(v_dir_2405_);
v_config_2406_ = lean_ctor_get(v_pkg_2401_, 6);
lean_inc_ref(v_config_2406_);
lean_inc_n(v_name_2402_, 2);
v___x_2407_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2402_, v___x_2398_);
v___x_2408_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___closed__0));
v___x_2409_ = lean_string_append(v___x_2407_, v___x_2408_);
v___x_2410_ = lean_string_append(v___x_2409_, v___y_2400_);
v___x_2411_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_keyName_2404_);
v___x_2412_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2412_, 0, v_keyName_2404_);
lean_ctor_set(v___x_2412_, 1, v_name_2402_);
v___x_2413_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
lean_inc_ref(v_self_2382_);
v___x_2414_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2414_, 0, v___x_2412_);
lean_ctor_set(v___x_2414_, 1, v___x_2413_);
lean_ctor_set(v___x_2414_, 2, v_self_2382_);
lean_ctor_set(v___x_2414_, 3, v___x_2411_);
v___x_2415_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2415_, 0, v_pkg_2401_);
v___x_2416_ = lean_box(v_shouldExport_2383_);
v___x_2417_ = lean_box(v___x_2398_);
v___f_2418_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___lam__2___boxed), 17, 10);
lean_closure_set(v___f_2418_, 0, v_config_2406_);
lean_closure_set(v___f_2418_, 1, v_config_2403_);
lean_closure_set(v___f_2418_, 2, v___x_2416_);
lean_closure_set(v___f_2418_, 3, v___x_2417_);
lean_closure_set(v___f_2418_, 4, v___x_2393_);
lean_closure_set(v___f_2418_, 5, v___x_2415_);
lean_closure_set(v___f_2418_, 6, v_pkg_2401_);
lean_closure_set(v___f_2418_, 7, v_dir_2405_);
lean_closure_set(v___f_2418_, 8, v_self_2382_);
lean_closure_set(v___f_2418_, 9, v___x_2414_);
v___x_2419_ = 0;
v___x_2420_ = l_Lake_ensureJob___redArg(v___x_2393_, v___f_2418_, v___y_2381_, v_a_2384_, v_a_2385_, v_a_2386_, v_a_2387_, v_a_2388_);
if (lean_ptr_tag(v___x_2420_) == 0)
{
lean_object* v_a_2421_; lean_object* v_a_2422_; lean_object* v___x_2424_; uint8_t v_isShared_2425_; uint8_t v_isSharedCheck_2444_; 
v_a_2421_ = lean_ctor_get(v___x_2420_, 0);
v_a_2422_ = lean_ctor_get(v___x_2420_, 1);
v_isSharedCheck_2444_ = !lean_is_exclusive(v___x_2420_);
if (v_isSharedCheck_2444_ == 0)
{
v___x_2424_ = v___x_2420_;
v_isShared_2425_ = v_isSharedCheck_2444_;
goto v_resetjp_2423_;
}
else
{
lean_inc(v_a_2422_);
lean_inc(v_a_2421_);
lean_dec(v___x_2420_);
v___x_2424_ = lean_box(0);
v_isShared_2425_ = v_isSharedCheck_2444_;
goto v_resetjp_2423_;
}
v_resetjp_2423_:
{
lean_object* v_task_2426_; lean_object* v_kind_2427_; lean_object* v___x_2429_; uint8_t v_isShared_2430_; uint8_t v_isSharedCheck_2442_; 
v_task_2426_ = lean_ctor_get(v_a_2421_, 0);
v_kind_2427_ = lean_ctor_get(v_a_2421_, 1);
v_isSharedCheck_2442_ = !lean_is_exclusive(v_a_2421_);
if (v_isSharedCheck_2442_ == 0)
{
lean_object* v_unused_2443_; 
v_unused_2443_ = lean_ctor_get(v_a_2421_, 2);
lean_dec(v_unused_2443_);
v___x_2429_ = v_a_2421_;
v_isShared_2430_ = v_isSharedCheck_2442_;
goto v_resetjp_2428_;
}
else
{
lean_inc(v_kind_2427_);
lean_inc(v_task_2426_);
lean_dec(v_a_2421_);
v___x_2429_ = lean_box(0);
v_isShared_2430_ = v_isSharedCheck_2442_;
goto v_resetjp_2428_;
}
v_resetjp_2428_:
{
lean_object* v_job_2432_; 
if (v_isShared_2430_ == 0)
{
lean_ctor_set(v___x_2429_, 2, v___x_2410_);
v_job_2432_ = v___x_2429_;
goto v_reusejp_2431_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v_task_2426_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v_kind_2427_);
lean_ctor_set(v_reuseFailAlloc_2441_, 2, v___x_2410_);
v_job_2432_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2431_;
}
v_reusejp_2431_:
{
lean_object* v___x_2433_; lean_object* v___x_2434_; lean_object* v___x_2435_; lean_object* v___x_2436_; lean_object* v___x_2437_; lean_object* v___x_2439_; 
lean_ctor_set_uint8(v_job_2432_, sizeof(void*)*3, v___x_2419_);
v___x_2433_ = lean_st_ref_take(v_registeredJobs_2391_);
lean_inc_ref(v_job_2432_);
v___x_2434_ = l_Lake_Job_toOpaque___redArg(v_job_2432_);
v___x_2435_ = lean_array_push(v___x_2433_, v___x_2434_);
v___x_2436_ = lean_st_ref_put(v_registeredJobs_2391_, v___x_2435_);
v___x_2437_ = l_Lake_Job_renew___redArg(v_job_2432_);
if (v_isShared_2425_ == 0)
{
lean_ctor_set(v___x_2424_, 0, v___x_2437_);
v___x_2439_ = v___x_2424_;
goto v_reusejp_2438_;
}
else
{
lean_object* v_reuseFailAlloc_2440_; 
v_reuseFailAlloc_2440_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2440_, 0, v___x_2437_);
lean_ctor_set(v_reuseFailAlloc_2440_, 1, v_a_2422_);
v___x_2439_ = v_reuseFailAlloc_2440_;
goto v_reusejp_2438_;
}
v_reusejp_2438_:
{
return v___x_2439_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2410_);
return v___x_2420_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0___boxed(lean_object* v___y_2448_, lean_object* v_self_2449_, lean_object* v_shouldExport_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_, lean_object* v_a_2456_){
_start:
{
uint8_t v_shouldExport_boxed_2457_; lean_object* v_res_2458_; 
v_shouldExport_boxed_2457_ = lean_unbox(v_shouldExport_2450_);
v_res_2458_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0(v___y_2448_, v_self_2449_, v_shouldExport_boxed_2457_, v_a_2451_, v_a_2452_, v_a_2453_, v_a_2454_, v_a_2455_);
lean_dec_ref(v_a_2454_);
lean_dec_ref(v_a_2453_);
lean_dec(v_a_2452_);
lean_dec(v_a_2451_);
return v_res_2458_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticFacetConfig___lam__0(lean_object* v_x_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_){
_start:
{
uint8_t v___x_2467_; lean_object* v___x_2468_; 
v___x_2467_ = 0;
v___x_2468_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0(v___y_2460_, v_x_2459_, v___x_2467_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_);
return v___x_2468_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticFacetConfig___lam__0___boxed(lean_object* v_x_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_, lean_object* v___y_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_){
_start:
{
lean_object* v_res_2477_; 
v_res_2477_ = l_Lake_LeanLib_staticFacetConfig___lam__0(v_x_2469_, v___y_2470_, v___y_2471_, v___y_2472_, v___y_2473_, v___y_2474_, v___y_2475_);
lean_dec_ref(v___y_2474_);
lean_dec_ref(v___y_2473_);
lean_dec(v___y_2472_);
lean_dec(v___y_2471_);
return v_res_2477_;
}
}
static lean_object* _init_l_Lake_LeanLib_staticFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_2480_; uint8_t v___x_2481_; lean_object* v___x_2482_; lean_object* v___f_2483_; lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___f_2480_ = ((lean_object*)(l_Lake_LeanLib_staticFacetConfig___closed__1));
v___x_2481_ = 1;
v___x_2482_ = l_Lake_instDataKindFilePath;
v___f_2483_ = ((lean_object*)(l_Lake_LeanLib_staticFacetConfig___closed__0));
v___x_2484_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_2485_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2485_, 0, v___x_2484_);
lean_ctor_set(v___x_2485_, 1, v___f_2483_);
lean_ctor_set(v___x_2485_, 2, v___x_2482_);
lean_ctor_set(v___x_2485_, 3, v___f_2480_);
lean_ctor_set_uint8(v___x_2485_, sizeof(void*)*4, v___x_2481_);
lean_ctor_set_uint8(v___x_2485_, sizeof(void*)*4 + 1, v___x_2481_);
return v___x_2485_;
}
}
static lean_object* _init_l_Lake_LeanLib_staticFacetConfig(void){
_start:
{
lean_object* v___x_2486_; 
v___x_2486_ = lean_obj_once(&l_Lake_LeanLib_staticFacetConfig___closed__2, &l_Lake_LeanLib_staticFacetConfig___closed__2_once, _init_l_Lake_LeanLib_staticFacetConfig___closed__2);
return v___x_2486_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3(lean_object* v_a_2487_, lean_object* v_as_2488_, size_t v_i_2489_, size_t v_stop_2490_, lean_object* v_b_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_){
_start:
{
lean_object* v___x_2499_; 
v___x_2499_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___redArg(v_a_2487_, v_as_2488_, v_i_2489_, v_stop_2490_, v_b_2491_, v___y_2497_);
return v___x_2499_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3___boxed(lean_object* v_a_2500_, lean_object* v_as_2501_, lean_object* v_i_2502_, lean_object* v_stop_2503_, lean_object* v_b_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_){
_start:
{
size_t v_i_boxed_2512_; size_t v_stop_boxed_2513_; lean_object* v_res_2514_; 
v_i_boxed_2512_ = lean_unbox_usize(v_i_2502_);
lean_dec(v_i_2502_);
v_stop_boxed_2513_ = lean_unbox_usize(v_stop_2503_);
lean_dec(v_stop_2503_);
v_res_2514_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__3(v_a_2500_, v_as_2501_, v_i_boxed_2512_, v_stop_boxed_2513_, v_b_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_, v___y_2509_, v___y_2510_);
lean_dec_ref(v___y_2509_);
lean_dec_ref(v___y_2508_);
lean_dec(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
lean_dec_ref(v_as_2501_);
lean_dec(v_a_2500_);
return v_res_2514_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticExportFacetConfig___lam__0(lean_object* v_x_2515_, lean_object* v___y_2516_, lean_object* v___y_2517_, lean_object* v___y_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_){
_start:
{
uint8_t v___x_2523_; lean_object* v___x_2524_; 
v___x_2523_ = 1;
v___x_2524_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0(v___y_2516_, v_x_2515_, v___x_2523_, v___y_2517_, v___y_2518_, v___y_2519_, v___y_2520_, v___y_2521_);
return v___x_2524_;
}
}
LEAN_EXPORT lean_object* l_Lake_LeanLib_staticExportFacetConfig___lam__0___boxed(lean_object* v_x_2525_, lean_object* v___y_2526_, lean_object* v___y_2527_, lean_object* v___y_2528_, lean_object* v___y_2529_, lean_object* v___y_2530_, lean_object* v___y_2531_, lean_object* v___y_2532_){
_start:
{
lean_object* v_res_2533_; 
v_res_2533_ = l_Lake_LeanLib_staticExportFacetConfig___lam__0(v_x_2525_, v___y_2526_, v___y_2527_, v___y_2528_, v___y_2529_, v___y_2530_, v___y_2531_);
lean_dec_ref(v___y_2530_);
lean_dec_ref(v___y_2529_);
lean_dec(v___y_2528_);
lean_dec(v___y_2527_);
return v_res_2533_;
}
}
static lean_object* _init_l_Lake_LeanLib_staticExportFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_2535_; uint8_t v___x_2536_; lean_object* v___x_2537_; lean_object* v___f_2538_; lean_object* v___x_2539_; lean_object* v___x_2540_; 
v___f_2535_ = ((lean_object*)(l_Lake_LeanLib_staticFacetConfig___closed__1));
v___x_2536_ = 1;
v___x_2537_ = l_Lake_instDataKindFilePath;
v___f_2538_ = ((lean_object*)(l_Lake_LeanLib_staticExportFacetConfig___closed__0));
v___x_2539_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_2540_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2540_, 0, v___x_2539_);
lean_ctor_set(v___x_2540_, 1, v___f_2538_);
lean_ctor_set(v___x_2540_, 2, v___x_2537_);
lean_ctor_set(v___x_2540_, 3, v___f_2535_);
lean_ctor_set_uint8(v___x_2540_, sizeof(void*)*4, v___x_2536_);
lean_ctor_set_uint8(v___x_2540_, sizeof(void*)*4 + 1, v___x_2536_);
return v___x_2540_;
}
}
static lean_object* _init_l_Lake_LeanLib_staticExportFacetConfig(void){
_start:
{
lean_object* v___x_2541_; 
v___x_2541_ = lean_obj_once(&l_Lake_LeanLib_staticExportFacetConfig___closed__1, &l_Lake_LeanLib_staticExportFacetConfig___closed__1_once, _init_l_Lake_LeanLib_staticExportFacetConfig___closed__1);
return v___x_2541_;
}
}
static lean_object* _init_l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___closed__0(void){
_start:
{
uint8_t v___x_2542_; lean_object* v_name_2543_; lean_object* v___x_2544_; 
v___x_2542_ = 1;
v_name_2543_ = l_Lake_instDataKindDynlib;
v___x_2544_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_2543_, v___x_2542_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1(lean_object* v_defaultPkg_2545_, lean_object* v_self_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
lean_object* v_name_2554_; uint8_t v___x_2555_; lean_object* v___x_2556_; 
v_name_2554_ = l_Lake_instDataKindDynlib;
v___x_2555_ = 1;
lean_inc_ref_n(v_self_2546_, 2);
v___x_2556_ = l___private_Lake_Build_Target_Fetch_0__Lake_PartialBuildKey_fetchInCoreAux(v_defaultPkg_2545_, v_self_2546_, v_self_2546_, v___x_2555_, v_a_2547_, v_a_2548_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_);
if (lean_ptr_tag(v___x_2556_) == 0)
{
lean_object* v_a_2557_; lean_object* v_a_2558_; lean_object* v___x_2560_; uint8_t v_isShared_2561_; uint8_t v_isSharedCheck_2598_; 
v_a_2557_ = lean_ctor_get(v___x_2556_, 0);
v_a_2558_ = lean_ctor_get(v___x_2556_, 1);
v_isSharedCheck_2598_ = !lean_is_exclusive(v___x_2556_);
if (v_isSharedCheck_2598_ == 0)
{
v___x_2560_ = v___x_2556_;
v_isShared_2561_ = v_isSharedCheck_2598_;
goto v_resetjp_2559_;
}
else
{
lean_inc(v_a_2558_);
lean_inc(v_a_2557_);
lean_dec(v___x_2556_);
v___x_2560_ = lean_box(0);
v_isShared_2561_ = v_isSharedCheck_2598_;
goto v_resetjp_2559_;
}
v_resetjp_2559_:
{
lean_object* v___y_2563_; lean_object* v_snd_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2596_; 
v_snd_2581_ = lean_ctor_get(v_a_2557_, 1);
v_isSharedCheck_2596_ = !lean_is_exclusive(v_a_2557_);
if (v_isSharedCheck_2596_ == 0)
{
lean_object* v_unused_2597_; 
v_unused_2597_ = lean_ctor_get(v_a_2557_, 0);
lean_dec(v_unused_2597_);
v___x_2583_ = v_a_2557_;
v_isShared_2584_ = v_isSharedCheck_2596_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_snd_2581_);
lean_dec(v_a_2557_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2596_;
goto v_resetjp_2582_;
}
v___jp_2562_:
{
lean_object* v___x_2564_; lean_object* v___x_2565_; lean_object* v___x_2566_; lean_object* v___x_2567_; lean_object* v___x_2568_; lean_object* v___x_2569_; lean_object* v___x_2570_; lean_object* v___x_2571_; lean_object* v___x_2572_; lean_object* v___x_2573_; uint8_t v___x_2574_; lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___x_2577_; lean_object* v___x_2579_; 
v___x_2564_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__0));
v___x_2565_ = l_Lake_PartialBuildKey_toString(v_self_2546_);
v___x_2566_ = lean_string_append(v___x_2564_, v___x_2565_);
lean_dec_ref(v___x_2565_);
v___x_2567_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__1));
v___x_2568_ = lean_string_append(v___x_2566_, v___x_2567_);
v___x_2569_ = lean_obj_once(&l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___closed__0, &l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___closed__0_once, _init_l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___closed__0);
v___x_2570_ = lean_string_append(v___x_2568_, v___x_2569_);
v___x_2571_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__3));
v___x_2572_ = lean_string_append(v___x_2570_, v___x_2571_);
v___x_2573_ = lean_string_append(v___x_2572_, v___y_2563_);
lean_dec_ref(v___y_2563_);
v___x_2574_ = 3;
v___x_2575_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2575_, 0, v___x_2573_);
lean_ctor_set_uint8(v___x_2575_, sizeof(void*)*1, v___x_2574_);
v___x_2576_ = lean_array_get_size(v_a_2558_);
v___x_2577_ = lean_array_push(v_a_2558_, v___x_2575_);
if (v_isShared_2561_ == 0)
{
lean_ctor_set_tag(v___x_2560_, 1);
lean_ctor_set(v___x_2560_, 1, v___x_2577_);
lean_ctor_set(v___x_2560_, 0, v___x_2576_);
v___x_2579_ = v___x_2560_;
goto v_reusejp_2578_;
}
else
{
lean_object* v_reuseFailAlloc_2580_; 
v_reuseFailAlloc_2580_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2580_, 0, v___x_2576_);
lean_ctor_set(v_reuseFailAlloc_2580_, 1, v___x_2577_);
v___x_2579_ = v_reuseFailAlloc_2580_;
goto v_reusejp_2578_;
}
v_reusejp_2578_:
{
return v___x_2579_;
}
}
v_resetjp_2582_:
{
lean_object* v_kind_2585_; uint8_t v___x_2586_; 
v_kind_2585_ = lean_ctor_get(v_snd_2581_, 1);
v___x_2586_ = lean_name_eq(v_kind_2585_, v_name_2554_);
if (v___x_2586_ == 0)
{
uint8_t v___x_2587_; 
lean_inc(v_kind_2585_);
lean_del_object(v___x_2583_);
lean_dec(v_snd_2581_);
v___x_2587_ = l_Lean_Name_isAnonymous(v_kind_2585_);
if (v___x_2587_ == 0)
{
lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; 
v___x_2588_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__4));
v___x_2589_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_kind_2585_, v___x_2555_);
v___x_2590_ = lean_string_append(v___x_2588_, v___x_2589_);
lean_dec_ref(v___x_2589_);
v___x_2591_ = lean_string_append(v___x_2590_, v___x_2588_);
v___y_2563_ = v___x_2591_;
goto v___jp_2562_;
}
else
{
lean_object* v___x_2592_; 
lean_dec(v_kind_2585_);
v___x_2592_ = ((lean_object*)(l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1___closed__5));
v___y_2563_ = v___x_2592_;
goto v___jp_2562_;
}
}
else
{
lean_object* v___x_2594_; 
lean_del_object(v___x_2560_);
lean_dec_ref(v_self_2546_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 1, v_a_2558_);
lean_ctor_set(v___x_2583_, 0, v_snd_2581_);
v___x_2594_ = v___x_2583_;
goto v_reusejp_2593_;
}
else
{
lean_object* v_reuseFailAlloc_2595_; 
v_reuseFailAlloc_2595_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2595_, 0, v_snd_2581_);
lean_ctor_set(v_reuseFailAlloc_2595_, 1, v_a_2558_);
v___x_2594_ = v_reuseFailAlloc_2595_;
goto v_reusejp_2593_;
}
v_reusejp_2593_:
{
return v___x_2594_;
}
}
}
}
}
else
{
lean_object* v_a_2599_; lean_object* v_a_2600_; lean_object* v___x_2602_; uint8_t v_isShared_2603_; uint8_t v_isSharedCheck_2607_; 
lean_dec_ref(v_self_2546_);
v_a_2599_ = lean_ctor_get(v___x_2556_, 0);
v_a_2600_ = lean_ctor_get(v___x_2556_, 1);
v_isSharedCheck_2607_ = !lean_is_exclusive(v___x_2556_);
if (v_isSharedCheck_2607_ == 0)
{
v___x_2602_ = v___x_2556_;
v_isShared_2603_ = v_isSharedCheck_2607_;
goto v_resetjp_2601_;
}
else
{
lean_inc(v_a_2600_);
lean_inc(v_a_2599_);
lean_dec(v___x_2556_);
v___x_2602_ = lean_box(0);
v_isShared_2603_ = v_isSharedCheck_2607_;
goto v_resetjp_2601_;
}
v_resetjp_2601_:
{
lean_object* v___x_2605_; 
if (v_isShared_2603_ == 0)
{
v___x_2605_ = v___x_2602_;
goto v_reusejp_2604_;
}
else
{
lean_object* v_reuseFailAlloc_2606_; 
v_reuseFailAlloc_2606_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2606_, 0, v_a_2599_);
lean_ctor_set(v_reuseFailAlloc_2606_, 1, v_a_2600_);
v___x_2605_ = v_reuseFailAlloc_2606_;
goto v_reusejp_2604_;
}
v_reusejp_2604_:
{
return v___x_2605_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1___boxed(lean_object* v_defaultPkg_2608_, lean_object* v_self_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_){
_start:
{
lean_object* v_res_2617_; 
v_res_2617_ = l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1(v_defaultPkg_2608_, v_self_2609_, v_a_2610_, v_a_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_);
lean_dec_ref(v_a_2614_);
lean_dec_ref(v_a_2613_);
lean_dec(v_a_2612_);
lean_dec(v_a_2611_);
return v_res_2617_;
}
}
static lean_object* _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__1(void){
_start:
{
lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; 
v___x_2620_ = ((lean_object*)(l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__0));
v___x_2621_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___closed__2);
v___x_2622_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2622_, 0, v___x_2621_);
lean_ctor_set(v___x_2622_, 1, v___x_2620_);
return v___x_2622_;
}
}
static lean_object* _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5(void){
_start:
{
lean_object* v___x_2623_; 
v___x_2623_ = lean_obj_once(&l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__1, &l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__1_once, _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5___closed__1);
return v___x_2623_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__8(lean_object* v___x_2624_, lean_object* v_as_2625_, size_t v_i_2626_, size_t v_stop_2627_, lean_object* v_b_2628_, lean_object* v___y_2629_, lean_object* v___y_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_){
_start:
{
uint8_t v___x_2636_; 
v___x_2636_ = lean_usize_dec_eq(v_i_2626_, v_stop_2627_);
if (v___x_2636_ == 0)
{
lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2637_ = lean_array_uget_borrowed(v_as_2625_, v_i_2626_);
lean_inc_ref(v___y_2629_);
lean_inc(v___x_2637_);
lean_inc_ref(v___x_2624_);
v___x_2638_ = l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__1(v___x_2624_, v___x_2637_, v___y_2629_, v___y_2630_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
if (lean_ptr_tag(v___x_2638_) == 0)
{
lean_object* v_a_2639_; lean_object* v_a_2640_; lean_object* v___x_2641_; size_t v___x_2642_; size_t v___x_2643_; 
v_a_2639_ = lean_ctor_get(v___x_2638_, 0);
lean_inc(v_a_2639_);
v_a_2640_ = lean_ctor_get(v___x_2638_, 1);
lean_inc(v_a_2640_);
lean_dec_ref_known(v___x_2638_, 2);
v___x_2641_ = lean_array_push(v_b_2628_, v_a_2639_);
v___x_2642_ = ((size_t)1ULL);
v___x_2643_ = lean_usize_add(v_i_2626_, v___x_2642_);
v_i_2626_ = v___x_2643_;
v_b_2628_ = v___x_2641_;
v___y_2634_ = v_a_2640_;
goto _start;
}
else
{
lean_object* v_a_2645_; lean_object* v_a_2646_; lean_object* v___x_2648_; uint8_t v_isShared_2649_; uint8_t v_isSharedCheck_2653_; 
lean_dec_ref(v___y_2629_);
lean_dec_ref(v_b_2628_);
lean_dec_ref(v___x_2624_);
v_a_2645_ = lean_ctor_get(v___x_2638_, 0);
v_a_2646_ = lean_ctor_get(v___x_2638_, 1);
v_isSharedCheck_2653_ = !lean_is_exclusive(v___x_2638_);
if (v_isSharedCheck_2653_ == 0)
{
v___x_2648_ = v___x_2638_;
v_isShared_2649_ = v_isSharedCheck_2653_;
goto v_resetjp_2647_;
}
else
{
lean_inc(v_a_2646_);
lean_inc(v_a_2645_);
lean_dec(v___x_2638_);
v___x_2648_ = lean_box(0);
v_isShared_2649_ = v_isSharedCheck_2653_;
goto v_resetjp_2647_;
}
v_resetjp_2647_:
{
lean_object* v___x_2651_; 
if (v_isShared_2649_ == 0)
{
v___x_2651_ = v___x_2648_;
goto v_reusejp_2650_;
}
else
{
lean_object* v_reuseFailAlloc_2652_; 
v_reuseFailAlloc_2652_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2652_, 0, v_a_2645_);
lean_ctor_set(v_reuseFailAlloc_2652_, 1, v_a_2646_);
v___x_2651_ = v_reuseFailAlloc_2652_;
goto v_reusejp_2650_;
}
v_reusejp_2650_:
{
return v___x_2651_;
}
}
}
}
else
{
lean_object* v___x_2654_; 
lean_dec_ref(v___y_2629_);
lean_dec_ref(v___x_2624_);
v___x_2654_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2654_, 0, v_b_2628_);
lean_ctor_set(v___x_2654_, 1, v___y_2634_);
return v___x_2654_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__8___boxed(lean_object* v___x_2655_, lean_object* v_as_2656_, lean_object* v_i_2657_, lean_object* v_stop_2658_, lean_object* v_b_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_){
_start:
{
size_t v_i_boxed_2667_; size_t v_stop_boxed_2668_; lean_object* v_res_2669_; 
v_i_boxed_2667_ = lean_unbox_usize(v_i_2657_);
lean_dec(v_i_2657_);
v_stop_boxed_2668_ = lean_unbox_usize(v_stop_2658_);
lean_dec(v_stop_2658_);
v_res_2669_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__8(v___x_2655_, v_as_2656_, v_i_boxed_2667_, v_stop_boxed_2668_, v_b_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec_ref(v___y_2663_);
lean_dec(v___y_2662_);
lean_dec(v___y_2661_);
lean_dec_ref(v_as_2656_);
return v_res_2669_;
}
}
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_insert___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__0(lean_object* v_self_2670_, lean_object* v_a_2671_){
_start:
{
lean_object* v_toHashSet_2672_; lean_object* v_toArray_2673_; uint8_t v___x_2674_; 
v_toHashSet_2672_ = lean_ctor_get(v_self_2670_, 0);
v_toArray_2673_ = lean_ctor_get(v_self_2670_, 1);
v___x_2674_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__0___redArg(v_toHashSet_2672_, v_a_2671_);
if (v___x_2674_ == 0)
{
lean_object* v___x_2676_; uint8_t v_isShared_2677_; uint8_t v_isSharedCheck_2684_; 
lean_inc_ref(v_toArray_2673_);
lean_inc_ref(v_toHashSet_2672_);
v_isSharedCheck_2684_ = !lean_is_exclusive(v_self_2670_);
if (v_isSharedCheck_2684_ == 0)
{
lean_object* v_unused_2685_; lean_object* v_unused_2686_; 
v_unused_2685_ = lean_ctor_get(v_self_2670_, 1);
lean_dec(v_unused_2685_);
v_unused_2686_ = lean_ctor_get(v_self_2670_, 0);
lean_dec(v_unused_2686_);
v___x_2676_ = v_self_2670_;
v_isShared_2677_ = v_isSharedCheck_2684_;
goto v_resetjp_2675_;
}
else
{
lean_dec(v_self_2670_);
v___x_2676_ = lean_box(0);
v_isShared_2677_ = v_isSharedCheck_2684_;
goto v_resetjp_2675_;
}
v_resetjp_2675_:
{
lean_object* v___x_2678_; lean_object* v___x_2679_; lean_object* v___x_2680_; lean_object* v___x_2682_; 
v___x_2678_ = lean_box(0);
lean_inc_ref(v_a_2671_);
v___x_2679_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go_spec__1___redArg(v_toHashSet_2672_, v_a_2671_, v___x_2678_);
v___x_2680_ = lean_array_push(v_toArray_2673_, v_a_2671_);
if (v_isShared_2677_ == 0)
{
lean_ctor_set(v___x_2676_, 1, v___x_2680_);
lean_ctor_set(v___x_2676_, 0, v___x_2679_);
v___x_2682_ = v___x_2676_;
goto v_reusejp_2681_;
}
else
{
lean_object* v_reuseFailAlloc_2683_; 
v_reuseFailAlloc_2683_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2683_, 0, v___x_2679_);
lean_ctor_set(v_reuseFailAlloc_2683_, 1, v___x_2680_);
v___x_2682_ = v_reuseFailAlloc_2683_;
goto v_reusejp_2681_;
}
v_reusejp_2681_:
{
return v___x_2682_;
}
}
}
else
{
lean_dec_ref(v_a_2671_);
return v_self_2670_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__1(lean_object* v_as_2687_, size_t v_i_2688_, size_t v_stop_2689_, lean_object* v_b_2690_){
_start:
{
uint8_t v___x_2691_; 
v___x_2691_ = lean_usize_dec_eq(v_i_2688_, v_stop_2689_);
if (v___x_2691_ == 0)
{
lean_object* v___x_2692_; lean_object* v___x_2693_; size_t v___x_2694_; size_t v___x_2695_; 
v___x_2692_ = lean_array_uget_borrowed(v_as_2687_, v_i_2688_);
lean_inc(v___x_2692_);
v___x_2693_ = l_Lake_OrdHashSet_insert___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__0(v_b_2690_, v___x_2692_);
v___x_2694_ = ((size_t)1ULL);
v___x_2695_ = lean_usize_add(v_i_2688_, v___x_2694_);
v_i_2688_ = v___x_2695_;
v_b_2690_ = v___x_2693_;
goto _start;
}
else
{
return v_b_2690_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__1___boxed(lean_object* v_as_2697_, lean_object* v_i_2698_, lean_object* v_stop_2699_, lean_object* v_b_2700_){
_start:
{
size_t v_i_boxed_2701_; size_t v_stop_boxed_2702_; lean_object* v_res_2703_; 
v_i_boxed_2701_ = lean_unbox_usize(v_i_2698_);
lean_dec(v_i_2698_);
v_stop_boxed_2702_ = lean_unbox_usize(v_stop_2699_);
lean_dec(v_stop_2699_);
v_res_2703_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__1(v_as_2697_, v_i_boxed_2701_, v_stop_boxed_2702_, v_b_2700_);
lean_dec_ref(v_as_2697_);
return v_res_2703_;
}
}
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0(lean_object* v_self_2704_, lean_object* v_arr_2705_){
_start:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; uint8_t v___x_2708_; 
v___x_2706_ = lean_unsigned_to_nat(0u);
v___x_2707_ = lean_array_get_size(v_arr_2705_);
v___x_2708_ = lean_nat_dec_lt(v___x_2706_, v___x_2707_);
if (v___x_2708_ == 0)
{
return v_self_2704_;
}
else
{
size_t v___x_2709_; size_t v___x_2710_; lean_object* v___x_2711_; 
v___x_2709_ = ((size_t)0ULL);
v___x_2710_ = lean_usize_of_nat(v___x_2707_);
v___x_2711_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0_spec__1(v_arr_2705_, v___x_2709_, v___x_2710_, v_self_2704_);
return v___x_2711_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0___boxed(lean_object* v_self_2712_, lean_object* v_arr_2713_){
_start:
{
lean_object* v_res_2714_; 
v_res_2714_ = l_Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0(v_self_2712_, v_arr_2713_);
lean_dec_ref(v_arr_2713_);
return v_res_2714_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__7(lean_object* v_as_2715_, size_t v_i_2716_, size_t v_stop_2717_, lean_object* v_b_2718_, lean_object* v___y_2719_, lean_object* v___y_2720_, lean_object* v___y_2721_, lean_object* v___y_2722_, lean_object* v___y_2723_, lean_object* v___y_2724_){
_start:
{
uint8_t v___x_2726_; 
v___x_2726_ = lean_usize_dec_eq(v_i_2716_, v_stop_2717_);
if (v___x_2726_ == 0)
{
lean_object* v___x_2727_; lean_object* v_lib_2728_; lean_object* v_pkg_2729_; lean_object* v_name_2730_; lean_object* v_keyName_2731_; lean_object* v___x_2732_; lean_object* v___x_2733_; lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; 
v___x_2727_ = lean_array_uget_borrowed(v_as_2715_, v_i_2716_);
v_lib_2728_ = lean_ctor_get(v___x_2727_, 0);
v_pkg_2729_ = lean_ctor_get(v_lib_2728_, 0);
v_name_2730_ = lean_ctor_get(v___x_2727_, 1);
v_keyName_2731_ = lean_ctor_get(v_pkg_2729_, 2);
v___x_2732_ = l_Lake_Module_transImportsFacet;
lean_inc(v_name_2730_);
lean_inc(v_keyName_2731_);
v___x_2733_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_2733_, 0, v_keyName_2731_);
lean_ctor_set(v___x_2733_, 1, v_name_2730_);
v___x_2734_ = l_Lake_Module_keyword;
lean_inc(v___x_2727_);
v___x_2735_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2733_);
lean_ctor_set(v___x_2735_, 1, v___x_2734_);
lean_ctor_set(v___x_2735_, 2, v___x_2727_);
lean_ctor_set(v___x_2735_, 3, v___x_2732_);
lean_inc_ref(v___y_2719_);
lean_inc_ref(v___y_2723_);
lean_inc_ref(v___y_2722_);
lean_inc(v___y_2721_);
lean_inc(v___y_2720_);
v___x_2736_ = lean_apply_7(v___y_2719_, v___x_2735_, v___y_2720_, v___y_2721_, v___y_2722_, v___y_2723_, v___y_2724_, lean_box(0));
if (lean_ptr_tag(v___x_2736_) == 0)
{
lean_object* v_a_2737_; lean_object* v_a_2738_; lean_object* v___x_2739_; 
v_a_2737_ = lean_ctor_get(v___x_2736_, 0);
lean_inc(v_a_2737_);
v_a_2738_ = lean_ctor_get(v___x_2736_, 1);
lean_inc(v_a_2738_);
lean_dec_ref_known(v___x_2736_, 2);
v___x_2739_ = l_Lake_Job_await___redArg(v_a_2737_, v_a_2738_);
if (lean_ptr_tag(v___x_2739_) == 0)
{
lean_object* v_a_2740_; lean_object* v_a_2741_; lean_object* v___x_2742_; size_t v___x_2743_; size_t v___x_2744_; 
v_a_2740_ = lean_ctor_get(v___x_2739_, 0);
lean_inc(v_a_2740_);
v_a_2741_ = lean_ctor_get(v___x_2739_, 1);
lean_inc(v_a_2741_);
lean_dec_ref_known(v___x_2739_, 2);
v___x_2742_ = l_Lake_OrdHashSet_appendArray___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__0(v_b_2718_, v_a_2740_);
lean_dec(v_a_2740_);
v___x_2743_ = ((size_t)1ULL);
v___x_2744_ = lean_usize_add(v_i_2716_, v___x_2743_);
v_i_2716_ = v___x_2744_;
v_b_2718_ = v___x_2742_;
v___y_2724_ = v_a_2741_;
goto _start;
}
else
{
lean_object* v_a_2746_; lean_object* v_a_2747_; lean_object* v___x_2749_; uint8_t v_isShared_2750_; uint8_t v_isSharedCheck_2754_; 
lean_dec_ref(v___y_2719_);
lean_dec_ref(v_b_2718_);
v_a_2746_ = lean_ctor_get(v___x_2739_, 0);
v_a_2747_ = lean_ctor_get(v___x_2739_, 1);
v_isSharedCheck_2754_ = !lean_is_exclusive(v___x_2739_);
if (v_isSharedCheck_2754_ == 0)
{
v___x_2749_ = v___x_2739_;
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
else
{
lean_inc(v_a_2747_);
lean_inc(v_a_2746_);
lean_dec(v___x_2739_);
v___x_2749_ = lean_box(0);
v_isShared_2750_ = v_isSharedCheck_2754_;
goto v_resetjp_2748_;
}
v_resetjp_2748_:
{
lean_object* v___x_2752_; 
if (v_isShared_2750_ == 0)
{
v___x_2752_ = v___x_2749_;
goto v_reusejp_2751_;
}
else
{
lean_object* v_reuseFailAlloc_2753_; 
v_reuseFailAlloc_2753_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2753_, 0, v_a_2746_);
lean_ctor_set(v_reuseFailAlloc_2753_, 1, v_a_2747_);
v___x_2752_ = v_reuseFailAlloc_2753_;
goto v_reusejp_2751_;
}
v_reusejp_2751_:
{
return v___x_2752_;
}
}
}
}
else
{
lean_object* v_a_2755_; lean_object* v_a_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2763_; 
lean_dec_ref(v___y_2719_);
lean_dec_ref(v_b_2718_);
v_a_2755_ = lean_ctor_get(v___x_2736_, 0);
v_a_2756_ = lean_ctor_get(v___x_2736_, 1);
v_isSharedCheck_2763_ = !lean_is_exclusive(v___x_2736_);
if (v_isSharedCheck_2763_ == 0)
{
v___x_2758_ = v___x_2736_;
v_isShared_2759_ = v_isSharedCheck_2763_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_a_2756_);
lean_inc(v_a_2755_);
lean_dec(v___x_2736_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2763_;
goto v_resetjp_2757_;
}
v_resetjp_2757_:
{
lean_object* v___x_2761_; 
if (v_isShared_2759_ == 0)
{
v___x_2761_ = v___x_2758_;
goto v_reusejp_2760_;
}
else
{
lean_object* v_reuseFailAlloc_2762_; 
v_reuseFailAlloc_2762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2762_, 0, v_a_2755_);
lean_ctor_set(v_reuseFailAlloc_2762_, 1, v_a_2756_);
v___x_2761_ = v_reuseFailAlloc_2762_;
goto v_reusejp_2760_;
}
v_reusejp_2760_:
{
return v___x_2761_;
}
}
}
}
else
{
lean_object* v___x_2764_; 
lean_dec_ref(v___y_2719_);
v___x_2764_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2764_, 0, v_b_2718_);
lean_ctor_set(v___x_2764_, 1, v___y_2724_);
return v___x_2764_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__7___boxed(lean_object* v_as_2765_, lean_object* v_i_2766_, lean_object* v_stop_2767_, lean_object* v_b_2768_, lean_object* v___y_2769_, lean_object* v___y_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_, lean_object* v___y_2773_, lean_object* v___y_2774_, lean_object* v___y_2775_){
_start:
{
size_t v_i_boxed_2776_; size_t v_stop_boxed_2777_; lean_object* v_res_2778_; 
v_i_boxed_2776_ = lean_unbox_usize(v_i_2766_);
lean_dec(v_i_2766_);
v_stop_boxed_2777_ = lean_unbox_usize(v_stop_2767_);
lean_dec(v_stop_2767_);
v_res_2778_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__7(v_as_2765_, v_i_boxed_2776_, v_stop_boxed_2777_, v_b_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_, v___y_2773_, v___y_2774_);
lean_dec_ref(v___y_2773_);
lean_dec_ref(v___y_2772_);
lean_dec(v___y_2771_);
lean_dec(v___y_2770_);
lean_dec_ref(v_as_2765_);
return v_res_2778_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__2(lean_object* v_as_2779_, size_t v_i_2780_, size_t v_stop_2781_, lean_object* v_b_2782_, lean_object* v___y_2783_, lean_object* v___y_2784_, lean_object* v___y_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_){
_start:
{
uint8_t v___x_2790_; 
v___x_2790_ = lean_usize_dec_eq(v_i_2780_, v_stop_2781_);
if (v___x_2790_ == 0)
{
lean_object* v___x_2791_; lean_object* v_pkg_2792_; lean_object* v_name_2793_; lean_object* v_keyName_2794_; lean_object* v___x_2795_; lean_object* v___x_2796_; lean_object* v___x_2797_; lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2791_ = lean_array_uget_borrowed(v_as_2779_, v_i_2780_);
v_pkg_2792_ = lean_ctor_get(v___x_2791_, 0);
v_name_2793_ = lean_ctor_get(v___x_2791_, 1);
v_keyName_2794_ = lean_ctor_get(v_pkg_2792_, 2);
v___x_2795_ = l_Lake_ExternLib_dynlibFacet;
lean_inc(v_name_2793_);
lean_inc(v_keyName_2794_);
v___x_2796_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_2796_, 0, v_keyName_2794_);
lean_ctor_set(v___x_2796_, 1, v_name_2793_);
v___x_2797_ = l_Lake_ExternLib_keyword;
lean_inc(v___x_2791_);
v___x_2798_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2798_, 0, v___x_2796_);
lean_ctor_set(v___x_2798_, 1, v___x_2797_);
lean_ctor_set(v___x_2798_, 2, v___x_2791_);
lean_ctor_set(v___x_2798_, 3, v___x_2795_);
lean_inc_ref(v___y_2783_);
lean_inc_ref(v___y_2787_);
lean_inc_ref(v___y_2786_);
lean_inc(v___y_2785_);
lean_inc(v___y_2784_);
v___x_2799_ = lean_apply_7(v___y_2783_, v___x_2798_, v___y_2784_, v___y_2785_, v___y_2786_, v___y_2787_, v___y_2788_, lean_box(0));
if (lean_ptr_tag(v___x_2799_) == 0)
{
lean_object* v_a_2800_; lean_object* v_a_2801_; lean_object* v___x_2802_; size_t v___x_2803_; size_t v___x_2804_; 
v_a_2800_ = lean_ctor_get(v___x_2799_, 0);
lean_inc(v_a_2800_);
v_a_2801_ = lean_ctor_get(v___x_2799_, 1);
lean_inc(v_a_2801_);
lean_dec_ref_known(v___x_2799_, 2);
v___x_2802_ = lean_array_push(v_b_2782_, v_a_2800_);
v___x_2803_ = ((size_t)1ULL);
v___x_2804_ = lean_usize_add(v_i_2780_, v___x_2803_);
v_i_2780_ = v___x_2804_;
v_b_2782_ = v___x_2802_;
v___y_2788_ = v_a_2801_;
goto _start;
}
else
{
lean_object* v_a_2806_; lean_object* v_a_2807_; lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2814_; 
lean_dec_ref(v___y_2783_);
lean_dec_ref(v_b_2782_);
v_a_2806_ = lean_ctor_get(v___x_2799_, 0);
v_a_2807_ = lean_ctor_get(v___x_2799_, 1);
v_isSharedCheck_2814_ = !lean_is_exclusive(v___x_2799_);
if (v_isSharedCheck_2814_ == 0)
{
v___x_2809_ = v___x_2799_;
v_isShared_2810_ = v_isSharedCheck_2814_;
goto v_resetjp_2808_;
}
else
{
lean_inc(v_a_2807_);
lean_inc(v_a_2806_);
lean_dec(v___x_2799_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2814_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
lean_object* v___x_2812_; 
if (v_isShared_2810_ == 0)
{
v___x_2812_ = v___x_2809_;
goto v_reusejp_2811_;
}
else
{
lean_object* v_reuseFailAlloc_2813_; 
v_reuseFailAlloc_2813_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2813_, 0, v_a_2806_);
lean_ctor_set(v_reuseFailAlloc_2813_, 1, v_a_2807_);
v___x_2812_ = v_reuseFailAlloc_2813_;
goto v_reusejp_2811_;
}
v_reusejp_2811_:
{
return v___x_2812_;
}
}
}
}
else
{
lean_object* v___x_2815_; 
lean_dec_ref(v___y_2783_);
v___x_2815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2815_, 0, v_b_2782_);
lean_ctor_set(v___x_2815_, 1, v___y_2788_);
return v___x_2815_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__2___boxed(lean_object* v_as_2816_, lean_object* v_i_2817_, lean_object* v_stop_2818_, lean_object* v_b_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_, lean_object* v___y_2823_, lean_object* v___y_2824_, lean_object* v___y_2825_, lean_object* v___y_2826_){
_start:
{
size_t v_i_boxed_2827_; size_t v_stop_boxed_2828_; lean_object* v_res_2829_; 
v_i_boxed_2827_ = lean_unbox_usize(v_i_2817_);
lean_dec(v_i_2817_);
v_stop_boxed_2828_ = lean_unbox_usize(v_stop_2818_);
lean_dec(v_stop_2818_);
v_res_2829_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__2(v_as_2816_, v_i_boxed_2827_, v_stop_boxed_2828_, v_b_2819_, v___y_2820_, v___y_2821_, v___y_2822_, v___y_2823_, v___y_2824_, v___y_2825_);
lean_dec_ref(v___y_2824_);
lean_dec_ref(v___y_2823_);
lean_dec(v___y_2822_);
lean_dec(v___y_2821_);
lean_dec_ref(v_as_2816_);
return v_res_2829_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__6(lean_object* v_as_2830_, size_t v_i_2831_, size_t v_stop_2832_, lean_object* v_b_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_, lean_object* v___y_2837_, lean_object* v___y_2838_, lean_object* v___y_2839_){
_start:
{
lean_object* v_a_2842_; lean_object* v_a_2843_; uint8_t v___x_2847_; 
v___x_2847_ = lean_usize_dec_eq(v_i_2831_, v_stop_2832_);
if (v___x_2847_ == 0)
{
lean_object* v_fst_2848_; lean_object* v_snd_2849_; lean_object* v___x_2850_; lean_object* v_lib_2851_; lean_object* v___x_2853_; uint8_t v_isShared_2854_; uint8_t v_isSharedCheck_2888_; 
v_fst_2848_ = lean_ctor_get(v_b_2833_, 0);
v_snd_2849_ = lean_ctor_get(v_b_2833_, 1);
v___x_2850_ = lean_array_uget(v_as_2830_, v_i_2831_);
v_lib_2851_ = lean_ctor_get(v___x_2850_, 0);
v_isSharedCheck_2888_ = !lean_is_exclusive(v___x_2850_);
if (v_isSharedCheck_2888_ == 0)
{
lean_object* v_unused_2889_; 
v_unused_2889_ = lean_ctor_get(v___x_2850_, 1);
lean_dec(v_unused_2889_);
v___x_2853_ = v___x_2850_;
v_isShared_2854_ = v_isSharedCheck_2888_;
goto v_resetjp_2852_;
}
else
{
lean_inc(v_lib_2851_);
lean_dec(v___x_2850_);
v___x_2853_ = lean_box(0);
v_isShared_2854_ = v_isSharedCheck_2888_;
goto v_resetjp_2852_;
}
v_resetjp_2852_:
{
lean_object* v_pkg_2855_; lean_object* v_name_2856_; uint8_t v___x_2857_; 
v_pkg_2855_ = lean_ctor_get(v_lib_2851_, 0);
v_name_2856_ = lean_ctor_get(v_lib_2851_, 1);
lean_inc(v_name_2856_);
v___x_2857_ = l_Lean_NameSet_contains(v_fst_2848_, v_name_2856_);
if (v___x_2857_ == 0)
{
lean_object* v___x_2859_; uint8_t v_isShared_2860_; uint8_t v_isSharedCheck_2885_; 
lean_inc(v_snd_2849_);
lean_inc(v_fst_2848_);
v_isSharedCheck_2885_ = !lean_is_exclusive(v_b_2833_);
if (v_isSharedCheck_2885_ == 0)
{
lean_object* v_unused_2886_; lean_object* v_unused_2887_; 
v_unused_2886_ = lean_ctor_get(v_b_2833_, 1);
lean_dec(v_unused_2886_);
v_unused_2887_ = lean_ctor_get(v_b_2833_, 0);
lean_dec(v_unused_2887_);
v___x_2859_ = v_b_2833_;
v_isShared_2860_ = v_isSharedCheck_2885_;
goto v_resetjp_2858_;
}
else
{
lean_dec(v_b_2833_);
v___x_2859_ = lean_box(0);
v_isShared_2860_ = v_isSharedCheck_2885_;
goto v_resetjp_2858_;
}
v_resetjp_2858_:
{
lean_object* v_keyName_2861_; lean_object* v___x_2862_; lean_object* v___x_2864_; 
v_keyName_2861_ = lean_ctor_get(v_pkg_2855_, 2);
v___x_2862_ = l_Lake_LeanLib_sharedFacet;
lean_inc(v_name_2856_);
lean_inc(v_keyName_2861_);
if (v_isShared_2854_ == 0)
{
lean_ctor_set_tag(v___x_2853_, 3);
lean_ctor_set(v___x_2853_, 1, v_name_2856_);
lean_ctor_set(v___x_2853_, 0, v_keyName_2861_);
v___x_2864_ = v___x_2853_;
goto v_reusejp_2863_;
}
else
{
lean_object* v_reuseFailAlloc_2884_; 
v_reuseFailAlloc_2884_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2884_, 0, v_keyName_2861_);
lean_ctor_set(v_reuseFailAlloc_2884_, 1, v_name_2856_);
v___x_2864_ = v_reuseFailAlloc_2884_;
goto v_reusejp_2863_;
}
v_reusejp_2863_:
{
lean_object* v___x_2865_; lean_object* v___x_2866_; lean_object* v___x_2867_; 
v___x_2865_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_2866_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_2866_, 0, v___x_2864_);
lean_ctor_set(v___x_2866_, 1, v___x_2865_);
lean_ctor_set(v___x_2866_, 2, v_lib_2851_);
lean_ctor_set(v___x_2866_, 3, v___x_2862_);
lean_inc_ref(v___y_2834_);
lean_inc_ref(v___y_2838_);
lean_inc_ref(v___y_2837_);
lean_inc(v___y_2836_);
lean_inc(v___y_2835_);
v___x_2867_ = lean_apply_7(v___y_2834_, v___x_2866_, v___y_2835_, v___y_2836_, v___y_2837_, v___y_2838_, v___y_2839_, lean_box(0));
if (lean_ptr_tag(v___x_2867_) == 0)
{
lean_object* v_a_2868_; lean_object* v_a_2869_; lean_object* v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
v_a_2868_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_a_2868_);
v_a_2869_ = lean_ctor_get(v___x_2867_, 1);
lean_inc(v_a_2869_);
lean_dec_ref_known(v___x_2867_, 2);
v___x_2870_ = lean_array_push(v_snd_2849_, v_a_2868_);
v___x_2871_ = l_Lean_NameSet_insert(v_fst_2848_, v_name_2856_);
if (v_isShared_2860_ == 0)
{
lean_ctor_set(v___x_2859_, 1, v___x_2870_);
lean_ctor_set(v___x_2859_, 0, v___x_2871_);
v___x_2873_ = v___x_2859_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v___x_2871_);
lean_ctor_set(v_reuseFailAlloc_2874_, 1, v___x_2870_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
v_a_2842_ = v___x_2873_;
v_a_2843_ = v_a_2869_;
goto v___jp_2841_;
}
}
else
{
lean_object* v_a_2875_; lean_object* v_a_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2883_; 
lean_del_object(v___x_2859_);
lean_dec(v_name_2856_);
lean_dec(v_snd_2849_);
lean_dec(v_fst_2848_);
lean_dec_ref(v___y_2834_);
v_a_2875_ = lean_ctor_get(v___x_2867_, 0);
v_a_2876_ = lean_ctor_get(v___x_2867_, 1);
v_isSharedCheck_2883_ = !lean_is_exclusive(v___x_2867_);
if (v_isSharedCheck_2883_ == 0)
{
v___x_2878_ = v___x_2867_;
v_isShared_2879_ = v_isSharedCheck_2883_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_a_2876_);
lean_inc(v_a_2875_);
lean_dec(v___x_2867_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2883_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___x_2881_; 
if (v_isShared_2879_ == 0)
{
v___x_2881_ = v___x_2878_;
goto v_reusejp_2880_;
}
else
{
lean_object* v_reuseFailAlloc_2882_; 
v_reuseFailAlloc_2882_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2882_, 0, v_a_2875_);
lean_ctor_set(v_reuseFailAlloc_2882_, 1, v_a_2876_);
v___x_2881_ = v_reuseFailAlloc_2882_;
goto v_reusejp_2880_;
}
v_reusejp_2880_:
{
return v___x_2881_;
}
}
}
}
}
}
else
{
lean_dec(v_name_2856_);
lean_del_object(v___x_2853_);
lean_dec_ref(v_lib_2851_);
v_a_2842_ = v_b_2833_;
v_a_2843_ = v___y_2839_;
goto v___jp_2841_;
}
}
}
else
{
lean_object* v___x_2890_; 
lean_dec_ref(v___y_2834_);
v___x_2890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2890_, 0, v_b_2833_);
lean_ctor_set(v___x_2890_, 1, v___y_2839_);
return v___x_2890_;
}
v___jp_2841_:
{
size_t v___x_2844_; size_t v___x_2845_; 
v___x_2844_ = ((size_t)1ULL);
v___x_2845_ = lean_usize_add(v_i_2831_, v___x_2844_);
v_i_2831_ = v___x_2845_;
v_b_2833_ = v_a_2842_;
v___y_2839_ = v_a_2843_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__6___boxed(lean_object* v_as_2891_, lean_object* v_i_2892_, lean_object* v_stop_2893_, lean_object* v_b_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_, lean_object* v___y_2900_, lean_object* v___y_2901_){
_start:
{
size_t v_i_boxed_2902_; size_t v_stop_boxed_2903_; lean_object* v_res_2904_; 
v_i_boxed_2902_ = lean_unbox_usize(v_i_2892_);
lean_dec(v_i_2892_);
v_stop_boxed_2903_ = lean_unbox_usize(v_stop_2893_);
lean_dec(v_stop_2893_);
v_res_2904_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__6(v_as_2891_, v_i_boxed_2902_, v_stop_boxed_2903_, v_b_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_, v___y_2899_, v___y_2900_);
lean_dec_ref(v___y_2899_);
lean_dec_ref(v___y_2898_);
lean_dec(v___y_2897_);
lean_dec(v___y_2896_);
lean_dec_ref(v_as_2891_);
return v_res_2904_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__4(lean_object* v___x_2905_, lean_object* v_as_2906_, size_t v_i_2907_, size_t v_stop_2908_, lean_object* v_b_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_, lean_object* v___y_2915_){
_start:
{
uint8_t v___x_2917_; 
v___x_2917_ = lean_usize_dec_eq(v_i_2907_, v_stop_2908_);
if (v___x_2917_ == 0)
{
lean_object* v___x_2918_; lean_object* v___x_2919_; 
v___x_2918_ = lean_array_uget_borrowed(v_as_2906_, v_i_2907_);
lean_inc_ref(v___y_2910_);
lean_inc(v___x_2918_);
lean_inc_ref(v___x_2905_);
v___x_2919_ = l_Lake_Target_fetchIn___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__1(v___x_2905_, v___x_2918_, v___y_2910_, v___y_2911_, v___y_2912_, v___y_2913_, v___y_2914_, v___y_2915_);
if (lean_ptr_tag(v___x_2919_) == 0)
{
lean_object* v_a_2920_; lean_object* v_a_2921_; lean_object* v___x_2922_; size_t v___x_2923_; size_t v___x_2924_; 
v_a_2920_ = lean_ctor_get(v___x_2919_, 0);
lean_inc(v_a_2920_);
v_a_2921_ = lean_ctor_get(v___x_2919_, 1);
lean_inc(v_a_2921_);
lean_dec_ref_known(v___x_2919_, 2);
v___x_2922_ = lean_array_push(v_b_2909_, v_a_2920_);
v___x_2923_ = ((size_t)1ULL);
v___x_2924_ = lean_usize_add(v_i_2907_, v___x_2923_);
v_i_2907_ = v___x_2924_;
v_b_2909_ = v___x_2922_;
v___y_2915_ = v_a_2921_;
goto _start;
}
else
{
lean_object* v_a_2926_; lean_object* v_a_2927_; lean_object* v___x_2929_; uint8_t v_isShared_2930_; uint8_t v_isSharedCheck_2934_; 
lean_dec_ref(v___y_2910_);
lean_dec_ref(v_b_2909_);
lean_dec_ref(v___x_2905_);
v_a_2926_ = lean_ctor_get(v___x_2919_, 0);
v_a_2927_ = lean_ctor_get(v___x_2919_, 1);
v_isSharedCheck_2934_ = !lean_is_exclusive(v___x_2919_);
if (v_isSharedCheck_2934_ == 0)
{
v___x_2929_ = v___x_2919_;
v_isShared_2930_ = v_isSharedCheck_2934_;
goto v_resetjp_2928_;
}
else
{
lean_inc(v_a_2927_);
lean_inc(v_a_2926_);
lean_dec(v___x_2919_);
v___x_2929_ = lean_box(0);
v_isShared_2930_ = v_isSharedCheck_2934_;
goto v_resetjp_2928_;
}
v_resetjp_2928_:
{
lean_object* v___x_2932_; 
if (v_isShared_2930_ == 0)
{
v___x_2932_ = v___x_2929_;
goto v_reusejp_2931_;
}
else
{
lean_object* v_reuseFailAlloc_2933_; 
v_reuseFailAlloc_2933_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2933_, 0, v_a_2926_);
lean_ctor_set(v_reuseFailAlloc_2933_, 1, v_a_2927_);
v___x_2932_ = v_reuseFailAlloc_2933_;
goto v_reusejp_2931_;
}
v_reusejp_2931_:
{
return v___x_2932_;
}
}
}
}
else
{
lean_object* v___x_2935_; 
lean_dec_ref(v___y_2910_);
lean_dec_ref(v___x_2905_);
v___x_2935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2935_, 0, v_b_2909_);
lean_ctor_set(v___x_2935_, 1, v___y_2915_);
return v___x_2935_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__4___boxed(lean_object* v___x_2936_, lean_object* v_as_2937_, lean_object* v_i_2938_, lean_object* v_stop_2939_, lean_object* v_b_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_){
_start:
{
size_t v_i_boxed_2948_; size_t v_stop_boxed_2949_; lean_object* v_res_2950_; 
v_i_boxed_2948_ = lean_unbox_usize(v_i_2938_);
lean_dec(v_i_2938_);
v_stop_boxed_2949_ = lean_unbox_usize(v_stop_2939_);
lean_dec(v_stop_2939_);
v_res_2950_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__4(v___x_2936_, v_as_2937_, v_i_boxed_2948_, v_stop_boxed_2949_, v_b_2940_, v___y_2941_, v___y_2942_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_);
lean_dec_ref(v___y_2945_);
lean_dec_ref(v___y_2944_);
lean_dec(v___y_2943_);
lean_dec(v___y_2942_);
lean_dec_ref(v_as_2937_);
return v_res_2950_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__3(lean_object* v___x_2951_, lean_object* v_as_2952_, size_t v_i_2953_, size_t v_stop_2954_, lean_object* v_b_2955_){
_start:
{
lean_object* v___y_2957_; uint8_t v___x_2961_; 
v___x_2961_ = lean_usize_dec_eq(v_i_2953_, v_stop_2954_);
if (v___x_2961_ == 0)
{
lean_object* v_toConfigDecl_2962_; lean_object* v_name_2963_; lean_object* v_kind_2964_; lean_object* v_config_2965_; lean_object* v___x_2966_; uint8_t v___x_2967_; 
v_toConfigDecl_2962_ = lean_array_uget_borrowed(v_as_2952_, v_i_2953_);
v_name_2963_ = lean_ctor_get(v_toConfigDecl_2962_, 1);
v_kind_2964_ = lean_ctor_get(v_toConfigDecl_2962_, 2);
v_config_2965_ = lean_ctor_get(v_toConfigDecl_2962_, 3);
v___x_2966_ = l_Lake_ExternLib_keyword;
v___x_2967_ = lean_name_eq(v_kind_2964_, v___x_2966_);
if (v___x_2967_ == 0)
{
v___y_2957_ = v_b_2955_;
goto v___jp_2956_;
}
else
{
lean_object* v___x_2968_; lean_object* v___x_2969_; 
lean_inc(v_config_2965_);
lean_inc(v_name_2963_);
lean_inc_ref(v___x_2951_);
v___x_2968_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2968_, 0, v___x_2951_);
lean_ctor_set(v___x_2968_, 1, v_name_2963_);
lean_ctor_set(v___x_2968_, 2, v_config_2965_);
v___x_2969_ = lean_array_push(v_b_2955_, v___x_2968_);
v___y_2957_ = v___x_2969_;
goto v___jp_2956_;
}
}
else
{
lean_dec_ref(v___x_2951_);
return v_b_2955_;
}
v___jp_2956_:
{
size_t v___x_2958_; size_t v___x_2959_; 
v___x_2958_ = ((size_t)1ULL);
v___x_2959_ = lean_usize_add(v_i_2953_, v___x_2958_);
v_i_2953_ = v___x_2959_;
v_b_2955_ = v___y_2957_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__3___boxed(lean_object* v___x_2970_, lean_object* v_as_2971_, lean_object* v_i_2972_, lean_object* v_stop_2973_, lean_object* v_b_2974_){
_start:
{
size_t v_i_boxed_2975_; size_t v_stop_boxed_2976_; lean_object* v_res_2977_; 
v_i_boxed_2975_ = lean_unbox_usize(v_i_2972_);
lean_dec(v_i_2972_);
v_stop_boxed_2976_ = lean_unbox_usize(v_stop_2973_);
lean_dec(v_stop_2973_);
v_res_2977_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__3(v___x_2970_, v_as_2971_, v_i_boxed_2975_, v_stop_boxed_2976_, v_b_2974_);
lean_dec_ref(v_as_2971_);
return v_res_2977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__9(lean_object* v_as_2978_, size_t v_i_2979_, size_t v_stop_2980_, lean_object* v_b_2981_, lean_object* v___y_2982_, lean_object* v___y_2983_, lean_object* v___y_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_){
_start:
{
uint8_t v___x_2989_; 
v___x_2989_ = lean_usize_dec_eq(v_i_2979_, v_stop_2980_);
if (v___x_2989_ == 0)
{
lean_object* v___x_2990_; lean_object* v_lib_2991_; lean_object* v_config_2992_; lean_object* v_nativeFacets_2993_; uint8_t v___x_2994_; lean_object* v___x_2995_; lean_object* v___x_2996_; size_t v_sz_2997_; size_t v___x_2998_; lean_object* v___x_2999_; 
v___x_2990_ = lean_array_uget_borrowed(v_as_2978_, v_i_2979_);
v_lib_2991_ = lean_ctor_get(v___x_2990_, 0);
v_config_2992_ = lean_ctor_get(v_lib_2991_, 2);
v_nativeFacets_2993_ = lean_ctor_get(v_config_2992_, 8);
v___x_2994_ = 1;
v___x_2995_ = lean_box(v___x_2994_);
lean_inc_ref(v_nativeFacets_2993_);
v___x_2996_ = lean_apply_1(v_nativeFacets_2993_, v___x_2995_);
v_sz_2997_ = lean_array_size(v___x_2996_);
v___x_2998_ = ((size_t)0ULL);
lean_inc_ref(v___y_2982_);
lean_inc(v___x_2990_);
v___x_2999_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___at___00Lake_LeanLib_staticFacetConfig_spec__0_spec__0(v___x_2990_, v_sz_2997_, v___x_2998_, v___x_2996_, v___y_2982_, v___y_2983_, v___y_2984_, v___y_2985_, v___y_2986_, v___y_2987_);
if (lean_ptr_tag(v___x_2999_) == 0)
{
lean_object* v_a_3000_; lean_object* v_a_3001_; lean_object* v___x_3002_; size_t v___x_3003_; size_t v___x_3004_; 
v_a_3000_ = lean_ctor_get(v___x_2999_, 0);
lean_inc(v_a_3000_);
v_a_3001_ = lean_ctor_get(v___x_2999_, 1);
lean_inc(v_a_3001_);
lean_dec_ref_known(v___x_2999_, 2);
v___x_3002_ = l_Array_append___redArg(v_b_2981_, v_a_3000_);
lean_dec(v_a_3000_);
v___x_3003_ = ((size_t)1ULL);
v___x_3004_ = lean_usize_add(v_i_2979_, v___x_3003_);
v_i_2979_ = v___x_3004_;
v_b_2981_ = v___x_3002_;
v___y_2987_ = v_a_3001_;
goto _start;
}
else
{
lean_dec_ref(v___y_2982_);
lean_dec_ref(v_b_2981_);
return v___x_2999_;
}
}
else
{
lean_object* v___x_3006_; 
lean_dec_ref(v___y_2982_);
v___x_3006_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3006_, 0, v_b_2981_);
lean_ctor_set(v___x_3006_, 1, v___y_2987_);
return v___x_3006_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__9___boxed(lean_object* v_as_3007_, lean_object* v_i_3008_, lean_object* v_stop_3009_, lean_object* v_b_3010_, lean_object* v___y_3011_, lean_object* v___y_3012_, lean_object* v___y_3013_, lean_object* v___y_3014_, lean_object* v___y_3015_, lean_object* v___y_3016_, lean_object* v___y_3017_){
_start:
{
size_t v_i_boxed_3018_; size_t v_stop_boxed_3019_; lean_object* v_res_3020_; 
v_i_boxed_3018_ = lean_unbox_usize(v_i_3008_);
lean_dec(v_i_3008_);
v_stop_boxed_3019_ = lean_unbox_usize(v_stop_3009_);
lean_dec(v_stop_3009_);
v_res_3020_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__9(v_as_3007_, v_i_boxed_3018_, v_stop_boxed_3019_, v_b_3010_, v___y_3011_, v___y_3012_, v___y_3013_, v___y_3014_, v___y_3015_, v___y_3016_);
lean_dec_ref(v___y_3015_);
lean_dec_ref(v___y_3014_);
lean_dec(v___y_3013_);
lean_dec(v___y_3012_);
lean_dec_ref(v_as_3007_);
return v_res_3020_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___lam__0(lean_object* v_self_3021_, lean_object* v_dir_3022_, lean_object* v___x_3023_, lean_object* v_targetDecls_3024_, lean_object* v_pkg_3025_, lean_object* v_name_3026_, lean_object* v___x_3027_, lean_object* v_config_3028_, lean_object* v_config_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_, lean_object* v___y_3033_, lean_object* v___y_3034_, lean_object* v___y_3035_){
_start:
{
lean_object* v_a_3038_; lean_object* v_a_3039_; lean_object* v___y_3042_; lean_object* v___y_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v_a_3049_; lean_object* v_a_3050_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; lean_object* v___y_3075_; lean_object* v___y_3076_; lean_object* v___y_3077_; lean_object* v___y_3078_; lean_object* v___y_3089_; lean_object* v___y_3090_; lean_object* v___y_3091_; lean_object* v___y_3092_; lean_object* v___y_3093_; lean_object* v___y_3094_; lean_object* v___y_3095_; lean_object* v___y_3096_; lean_object* v_a_3097_; lean_object* v_a_3098_; lean_object* v___y_3106_; lean_object* v___y_3107_; lean_object* v___y_3108_; lean_object* v___y_3109_; lean_object* v___y_3110_; lean_object* v___y_3111_; lean_object* v___y_3112_; lean_object* v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v_snd_3116_; lean_object* v_a_3117_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v___y_3135_; lean_object* v___y_3136_; lean_object* v___y_3137_; lean_object* v___y_3138_; lean_object* v_a_3139_; lean_object* v_a_3140_; lean_object* v___x_3163_; 
lean_inc_ref(v___y_3030_);
lean_inc_ref(v___y_3034_);
lean_inc_ref(v___y_3033_);
lean_inc(v___y_3032_);
lean_inc(v___x_3023_);
v___x_3163_ = lean_apply_7(v___y_3030_, v___x_3027_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3035_, lean_box(0));
if (lean_ptr_tag(v___x_3163_) == 0)
{
lean_object* v_a_3164_; lean_object* v_a_3165_; lean_object* v___x_3166_; 
v_a_3164_ = lean_ctor_get(v___x_3163_, 0);
lean_inc(v_a_3164_);
v_a_3165_ = lean_ctor_get(v___x_3163_, 1);
lean_inc(v_a_3165_);
lean_dec_ref_known(v___x_3163_, 2);
v___x_3166_ = l_Lake_Job_await___redArg(v_a_3164_, v_a_3165_);
if (lean_ptr_tag(v___x_3166_) == 0)
{
lean_object* v_a_3167_; lean_object* v_a_3168_; lean_object* v___y_3170_; lean_object* v___y_3171_; lean_object* v___y_3172_; lean_object* v___y_3173_; lean_object* v___y_3174_; lean_object* v___y_3175_; lean_object* v___y_3176_; lean_object* v___y_3177_; lean_object* v___y_3178_; lean_object* v_a_3179_; lean_object* v_a_3180_; lean_object* v_a_3192_; lean_object* v_a_3193_; lean_object* v___x_3224_; lean_object* v___x_3225_; lean_object* v___x_3226_; uint8_t v___x_3227_; 
v_a_3167_ = lean_ctor_get(v___x_3166_, 0);
lean_inc(v_a_3167_);
v_a_3168_ = lean_ctor_get(v___x_3166_, 1);
lean_inc(v_a_3168_);
lean_dec_ref_known(v___x_3166_, 2);
v___x_3224_ = lean_unsigned_to_nat(0u);
v___x_3225_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildStatic___lam__6___closed__2));
v___x_3226_ = lean_array_get_size(v_a_3167_);
v___x_3227_ = lean_nat_dec_lt(v___x_3224_, v___x_3226_);
if (v___x_3227_ == 0)
{
v_a_3192_ = v___x_3225_;
v_a_3193_ = v_a_3168_;
goto v___jp_3191_;
}
else
{
size_t v___x_3228_; size_t v___x_3229_; lean_object* v___x_3230_; 
v___x_3228_ = ((size_t)0ULL);
v___x_3229_ = lean_usize_of_nat(v___x_3226_);
lean_inc_ref(v___y_3030_);
v___x_3230_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__9(v_a_3167_, v___x_3228_, v___x_3229_, v___x_3225_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v_a_3168_);
if (lean_ptr_tag(v___x_3230_) == 0)
{
lean_object* v_a_3231_; lean_object* v_a_3232_; 
v_a_3231_ = lean_ctor_get(v___x_3230_, 0);
lean_inc(v_a_3231_);
v_a_3232_ = lean_ctor_get(v___x_3230_, 1);
lean_inc(v_a_3232_);
lean_dec_ref_known(v___x_3230_, 2);
v_a_3192_ = v_a_3231_;
v_a_3193_ = v_a_3232_;
goto v___jp_3191_;
}
else
{
lean_object* v_a_3233_; lean_object* v_a_3234_; lean_object* v___x_3236_; uint8_t v_isShared_3237_; uint8_t v_isSharedCheck_3241_; 
lean_dec(v_a_3167_);
lean_dec_ref(v___y_3030_);
lean_dec_ref(v_config_3028_);
lean_dec(v_name_3026_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3233_ = lean_ctor_get(v___x_3230_, 0);
v_a_3234_ = lean_ctor_get(v___x_3230_, 1);
v_isSharedCheck_3241_ = !lean_is_exclusive(v___x_3230_);
if (v_isSharedCheck_3241_ == 0)
{
v___x_3236_ = v___x_3230_;
v_isShared_3237_ = v_isSharedCheck_3241_;
goto v_resetjp_3235_;
}
else
{
lean_inc(v_a_3234_);
lean_inc(v_a_3233_);
lean_dec(v___x_3230_);
v___x_3236_ = lean_box(0);
v_isShared_3237_ = v_isSharedCheck_3241_;
goto v_resetjp_3235_;
}
v_resetjp_3235_:
{
lean_object* v___x_3239_; 
if (v_isShared_3237_ == 0)
{
v___x_3239_ = v___x_3236_;
goto v_reusejp_3238_;
}
else
{
lean_object* v_reuseFailAlloc_3240_; 
v_reuseFailAlloc_3240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3240_, 0, v_a_3233_);
lean_ctor_set(v_reuseFailAlloc_3240_, 1, v_a_3234_);
v___x_3239_ = v_reuseFailAlloc_3240_;
goto v_reusejp_3238_;
}
v_reusejp_3238_:
{
return v___x_3239_;
}
}
}
}
v___jp_3169_:
{
lean_object* v___x_3181_; lean_object* v___x_3182_; uint8_t v___x_3183_; 
v___x_3181_ = l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5;
v___x_3182_ = lean_array_get_size(v_a_3167_);
v___x_3183_ = lean_nat_dec_lt(v___y_3176_, v___x_3182_);
if (v___x_3183_ == 0)
{
lean_dec(v_a_3167_);
v___y_3129_ = v___y_3170_;
v___y_3130_ = v___y_3171_;
v___y_3131_ = v___y_3172_;
v___y_3132_ = v___y_3173_;
v___y_3133_ = v___y_3174_;
v___y_3134_ = v___y_3175_;
v___y_3135_ = v___y_3176_;
v___y_3136_ = v_a_3179_;
v___y_3137_ = v___y_3177_;
v___y_3138_ = v___y_3178_;
v_a_3139_ = v___x_3181_;
v_a_3140_ = v_a_3180_;
goto v___jp_3128_;
}
else
{
size_t v___x_3184_; size_t v___x_3185_; lean_object* v___x_3186_; 
v___x_3184_ = ((size_t)0ULL);
v___x_3185_ = lean_usize_of_nat(v___x_3182_);
lean_inc_ref(v___y_3030_);
v___x_3186_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__7(v_a_3167_, v___x_3184_, v___x_3185_, v___x_3181_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v_a_3180_);
lean_dec(v_a_3167_);
if (lean_ptr_tag(v___x_3186_) == 0)
{
lean_object* v_a_3187_; lean_object* v_a_3188_; 
v_a_3187_ = lean_ctor_get(v___x_3186_, 0);
lean_inc(v_a_3187_);
v_a_3188_ = lean_ctor_get(v___x_3186_, 1);
lean_inc(v_a_3188_);
lean_dec_ref_known(v___x_3186_, 2);
v___y_3129_ = v___y_3170_;
v___y_3130_ = v___y_3171_;
v___y_3131_ = v___y_3172_;
v___y_3132_ = v___y_3173_;
v___y_3133_ = v___y_3174_;
v___y_3134_ = v___y_3175_;
v___y_3135_ = v___y_3176_;
v___y_3136_ = v_a_3179_;
v___y_3137_ = v___y_3177_;
v___y_3138_ = v___y_3178_;
v_a_3139_ = v_a_3187_;
v_a_3140_ = v_a_3188_;
goto v___jp_3128_;
}
else
{
lean_object* v_a_3189_; lean_object* v_a_3190_; 
lean_dec_ref(v_a_3179_);
lean_dec_ref(v___y_3177_);
lean_dec_ref(v___y_3175_);
lean_dec_ref(v___y_3174_);
lean_dec_ref(v___y_3172_);
lean_dec_ref(v___y_3171_);
lean_dec_ref(v___y_3030_);
lean_dec(v_name_3026_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3189_ = lean_ctor_get(v___x_3186_, 0);
lean_inc(v_a_3189_);
v_a_3190_ = lean_ctor_get(v___x_3186_, 1);
lean_inc(v_a_3190_);
lean_dec_ref_known(v___x_3186_, 2);
v_a_3038_ = v_a_3189_;
v_a_3039_ = v_a_3190_;
goto v___jp_3037_;
}
}
}
v___jp_3191_:
{
lean_object* v_toLeanConfig_3194_; lean_object* v_toLeanConfig_3195_; lean_object* v_buildDir_3196_; lean_object* v_nativeLibDir_3197_; lean_object* v_moreLinkObjs_3198_; lean_object* v_moreLinkLibs_3199_; lean_object* v_moreLinkArgs_3200_; lean_object* v_weakLinkArgs_3201_; lean_object* v_moreLinkObjs_3202_; lean_object* v_moreLinkLibs_3203_; lean_object* v_moreLinkArgs_3204_; lean_object* v_weakLinkArgs_3205_; lean_object* v___x_3206_; lean_object* v___x_3207_; lean_object* v___x_3208_; uint8_t v___x_3209_; 
v_toLeanConfig_3194_ = lean_ctor_get(v_config_3028_, 1);
lean_inc_ref(v_toLeanConfig_3194_);
v_toLeanConfig_3195_ = lean_ctor_get(v_config_3029_, 0);
v_buildDir_3196_ = lean_ctor_get(v_config_3028_, 5);
lean_inc_ref(v_buildDir_3196_);
v_nativeLibDir_3197_ = lean_ctor_get(v_config_3028_, 7);
lean_inc_ref(v_nativeLibDir_3197_);
lean_dec_ref(v_config_3028_);
v_moreLinkObjs_3198_ = lean_ctor_get(v_toLeanConfig_3194_, 6);
lean_inc_ref(v_moreLinkObjs_3198_);
v_moreLinkLibs_3199_ = lean_ctor_get(v_toLeanConfig_3194_, 7);
lean_inc_ref(v_moreLinkLibs_3199_);
v_moreLinkArgs_3200_ = lean_ctor_get(v_toLeanConfig_3194_, 8);
lean_inc_ref(v_moreLinkArgs_3200_);
v_weakLinkArgs_3201_ = lean_ctor_get(v_toLeanConfig_3194_, 9);
lean_inc_ref(v_weakLinkArgs_3201_);
lean_dec_ref(v_toLeanConfig_3194_);
v_moreLinkObjs_3202_ = lean_ctor_get(v_toLeanConfig_3195_, 6);
v_moreLinkLibs_3203_ = lean_ctor_get(v_toLeanConfig_3195_, 7);
v_moreLinkArgs_3204_ = lean_ctor_get(v_toLeanConfig_3195_, 8);
v_weakLinkArgs_3205_ = lean_ctor_get(v_toLeanConfig_3195_, 9);
v___x_3206_ = l_Array_append___redArg(v_moreLinkObjs_3198_, v_moreLinkObjs_3202_);
v___x_3207_ = lean_unsigned_to_nat(0u);
v___x_3208_ = lean_array_get_size(v___x_3206_);
v___x_3209_ = lean_nat_dec_lt(v___x_3207_, v___x_3208_);
if (v___x_3209_ == 0)
{
lean_dec_ref(v___x_3206_);
v___y_3170_ = v_moreLinkLibs_3203_;
v___y_3171_ = v_buildDir_3196_;
v___y_3172_ = v_nativeLibDir_3197_;
v___y_3173_ = v_moreLinkArgs_3204_;
v___y_3174_ = v_moreLinkArgs_3200_;
v___y_3175_ = v_moreLinkLibs_3199_;
v___y_3176_ = v___x_3207_;
v___y_3177_ = v_weakLinkArgs_3201_;
v___y_3178_ = v_weakLinkArgs_3205_;
v_a_3179_ = v_a_3192_;
v_a_3180_ = v_a_3193_;
goto v___jp_3169_;
}
else
{
size_t v___x_3210_; size_t v___x_3211_; lean_object* v___x_3212_; 
v___x_3210_ = ((size_t)0ULL);
v___x_3211_ = lean_usize_of_nat(v___x_3208_);
lean_inc_ref(v___y_3030_);
lean_inc_ref(v_pkg_3025_);
v___x_3212_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__8(v_pkg_3025_, v___x_3206_, v___x_3210_, v___x_3211_, v_a_3192_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v_a_3193_);
lean_dec_ref(v___x_3206_);
if (lean_ptr_tag(v___x_3212_) == 0)
{
lean_object* v_a_3213_; lean_object* v_a_3214_; 
v_a_3213_ = lean_ctor_get(v___x_3212_, 0);
lean_inc(v_a_3213_);
v_a_3214_ = lean_ctor_get(v___x_3212_, 1);
lean_inc(v_a_3214_);
lean_dec_ref_known(v___x_3212_, 2);
v___y_3170_ = v_moreLinkLibs_3203_;
v___y_3171_ = v_buildDir_3196_;
v___y_3172_ = v_nativeLibDir_3197_;
v___y_3173_ = v_moreLinkArgs_3204_;
v___y_3174_ = v_moreLinkArgs_3200_;
v___y_3175_ = v_moreLinkLibs_3199_;
v___y_3176_ = v___x_3207_;
v___y_3177_ = v_weakLinkArgs_3201_;
v___y_3178_ = v_weakLinkArgs_3205_;
v_a_3179_ = v_a_3213_;
v_a_3180_ = v_a_3214_;
goto v___jp_3169_;
}
else
{
lean_object* v_a_3215_; lean_object* v_a_3216_; lean_object* v___x_3218_; uint8_t v_isShared_3219_; uint8_t v_isSharedCheck_3223_; 
lean_dec_ref(v_weakLinkArgs_3201_);
lean_dec_ref(v_moreLinkArgs_3200_);
lean_dec_ref(v_moreLinkLibs_3199_);
lean_dec_ref(v_nativeLibDir_3197_);
lean_dec_ref(v_buildDir_3196_);
lean_dec(v_a_3167_);
lean_dec_ref(v___y_3030_);
lean_dec(v_name_3026_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3215_ = lean_ctor_get(v___x_3212_, 0);
v_a_3216_ = lean_ctor_get(v___x_3212_, 1);
v_isSharedCheck_3223_ = !lean_is_exclusive(v___x_3212_);
if (v_isSharedCheck_3223_ == 0)
{
v___x_3218_ = v___x_3212_;
v_isShared_3219_ = v_isSharedCheck_3223_;
goto v_resetjp_3217_;
}
else
{
lean_inc(v_a_3216_);
lean_inc(v_a_3215_);
lean_dec(v___x_3212_);
v___x_3218_ = lean_box(0);
v_isShared_3219_ = v_isSharedCheck_3223_;
goto v_resetjp_3217_;
}
v_resetjp_3217_:
{
lean_object* v___x_3221_; 
if (v_isShared_3219_ == 0)
{
v___x_3221_ = v___x_3218_;
goto v_reusejp_3220_;
}
else
{
lean_object* v_reuseFailAlloc_3222_; 
v_reuseFailAlloc_3222_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3222_, 0, v_a_3215_);
lean_ctor_set(v_reuseFailAlloc_3222_, 1, v_a_3216_);
v___x_3221_ = v_reuseFailAlloc_3222_;
goto v_reusejp_3220_;
}
v_reusejp_3220_:
{
return v___x_3221_;
}
}
}
}
}
}
else
{
lean_object* v_a_3242_; lean_object* v_a_3243_; lean_object* v___x_3245_; uint8_t v_isShared_3246_; uint8_t v_isSharedCheck_3250_; 
lean_dec_ref(v___y_3030_);
lean_dec_ref(v_config_3028_);
lean_dec(v_name_3026_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3242_ = lean_ctor_get(v___x_3166_, 0);
v_a_3243_ = lean_ctor_get(v___x_3166_, 1);
v_isSharedCheck_3250_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3250_ == 0)
{
v___x_3245_ = v___x_3166_;
v_isShared_3246_ = v_isSharedCheck_3250_;
goto v_resetjp_3244_;
}
else
{
lean_inc(v_a_3243_);
lean_inc(v_a_3242_);
lean_dec(v___x_3166_);
v___x_3245_ = lean_box(0);
v_isShared_3246_ = v_isSharedCheck_3250_;
goto v_resetjp_3244_;
}
v_resetjp_3244_:
{
lean_object* v___x_3248_; 
if (v_isShared_3246_ == 0)
{
v___x_3248_ = v___x_3245_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v_a_3242_);
lean_ctor_set(v_reuseFailAlloc_3249_, 1, v_a_3243_);
v___x_3248_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
return v___x_3248_;
}
}
}
}
else
{
lean_object* v_a_3251_; lean_object* v_a_3252_; lean_object* v___x_3254_; uint8_t v_isShared_3255_; uint8_t v_isSharedCheck_3259_; 
lean_dec_ref(v___y_3030_);
lean_dec_ref(v_config_3028_);
lean_dec(v_name_3026_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3251_ = lean_ctor_get(v___x_3163_, 0);
v_a_3252_ = lean_ctor_get(v___x_3163_, 1);
v_isSharedCheck_3259_ = !lean_is_exclusive(v___x_3163_);
if (v_isSharedCheck_3259_ == 0)
{
v___x_3254_ = v___x_3163_;
v_isShared_3255_ = v_isSharedCheck_3259_;
goto v_resetjp_3253_;
}
else
{
lean_inc(v_a_3252_);
lean_inc(v_a_3251_);
lean_dec(v___x_3163_);
v___x_3254_ = lean_box(0);
v_isShared_3255_ = v_isSharedCheck_3259_;
goto v_resetjp_3253_;
}
v_resetjp_3253_:
{
lean_object* v___x_3257_; 
if (v_isShared_3255_ == 0)
{
v___x_3257_ = v___x_3254_;
goto v_reusejp_3256_;
}
else
{
lean_object* v_reuseFailAlloc_3258_; 
v_reuseFailAlloc_3258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3258_, 0, v_a_3251_);
lean_ctor_set(v_reuseFailAlloc_3258_, 1, v_a_3252_);
v___x_3257_ = v_reuseFailAlloc_3258_;
goto v_reusejp_3256_;
}
v_reusejp_3256_:
{
return v___x_3257_;
}
}
}
v___jp_3037_:
{
lean_object* v___x_3040_; 
v___x_3040_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3040_, 0, v_a_3038_);
lean_ctor_set(v___x_3040_, 1, v_a_3039_);
return v___x_3040_;
}
v___jp_3041_:
{
lean_object* v___x_3051_; lean_object* v___x_3052_; lean_object* v___x_3053_; lean_object* v___x_3054_; lean_object* v___x_3055_; uint8_t v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; lean_object* v___x_3059_; lean_object* v___x_3060_; uint8_t v___x_3061_; uint8_t v___x_3062_; lean_object* v___x_3063_; lean_object* v___x_3064_; lean_object* v___x_3065_; lean_object* v___x_3066_; 
lean_inc_ref(v_self_3021_);
v___x_3051_ = l_Lake_LeanLib_libName(v_self_3021_);
v___x_3052_ = l_System_FilePath_normalize(v___y_3042_);
v___x_3053_ = l_Lake_joinRelative(v_dir_3022_, v___x_3052_);
v___x_3054_ = l_System_FilePath_normalize(v___y_3043_);
v___x_3055_ = l_Lake_joinRelative(v___x_3053_, v___x_3054_);
v___x_3056_ = 0;
v___x_3057_ = l_Lake_nameToSharedLib(v___x_3051_, v___x_3056_);
v___x_3058_ = l_Lake_joinRelative(v___x_3055_, v___x_3057_);
v___x_3059_ = l_Array_append___redArg(v___y_3047_, v___y_3048_);
v___x_3060_ = l_Array_append___redArg(v___y_3045_, v___y_3044_);
v___x_3061_ = l_Lake_LeanLib_isPlugin(v_self_3021_);
v___x_3062_ = l_System_Platform_isWindows;
v___x_3063_ = lean_box(0);
v___x_3064_ = lean_obj_once(&l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1, &l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1_once, _init_l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules_go___closed__1);
v___x_3065_ = l_Lake_buildLeanSharedLib(v___x_3051_, v___x_3058_, v___y_3046_, v_a_3049_, v___x_3059_, v___x_3060_, v___x_3061_, v___x_3062_, v___x_3063_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v___x_3064_);
lean_dec(v___x_3023_);
lean_dec_ref(v___y_3046_);
v___x_3066_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3066_, 0, v___x_3065_);
lean_ctor_set(v___x_3066_, 1, v_a_3050_);
return v___x_3066_;
}
v___jp_3067_:
{
lean_object* v___x_3079_; uint8_t v___x_3080_; 
v___x_3079_ = lean_array_get_size(v___y_3078_);
v___x_3080_ = lean_nat_dec_lt(v___y_3073_, v___x_3079_);
if (v___x_3080_ == 0)
{
lean_dec_ref(v___y_3078_);
v___y_3042_ = v___y_3068_;
v___y_3043_ = v___y_3069_;
v___y_3044_ = v___y_3070_;
v___y_3045_ = v___y_3072_;
v___y_3046_ = v___y_3074_;
v___y_3047_ = v___y_3076_;
v___y_3048_ = v___y_3077_;
v_a_3049_ = v___y_3075_;
v_a_3050_ = v___y_3071_;
goto v___jp_3041_;
}
else
{
size_t v___x_3081_; size_t v___x_3082_; lean_object* v___x_3083_; 
v___x_3081_ = ((size_t)0ULL);
v___x_3082_ = lean_usize_of_nat(v___x_3079_);
lean_inc_ref(v___y_3030_);
v___x_3083_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__2(v___y_3078_, v___x_3081_, v___x_3082_, v___y_3075_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v___y_3071_);
lean_dec_ref(v___y_3078_);
if (lean_ptr_tag(v___x_3083_) == 0)
{
lean_object* v_a_3084_; lean_object* v_a_3085_; 
v_a_3084_ = lean_ctor_get(v___x_3083_, 0);
lean_inc(v_a_3084_);
v_a_3085_ = lean_ctor_get(v___x_3083_, 1);
lean_inc(v_a_3085_);
lean_dec_ref_known(v___x_3083_, 2);
v___y_3042_ = v___y_3068_;
v___y_3043_ = v___y_3069_;
v___y_3044_ = v___y_3070_;
v___y_3045_ = v___y_3072_;
v___y_3046_ = v___y_3074_;
v___y_3047_ = v___y_3076_;
v___y_3048_ = v___y_3077_;
v_a_3049_ = v_a_3084_;
v_a_3050_ = v_a_3085_;
goto v___jp_3041_;
}
else
{
lean_object* v_a_3086_; lean_object* v_a_3087_; 
lean_dec_ref(v___y_3076_);
lean_dec_ref(v___y_3074_);
lean_dec_ref(v___y_3072_);
lean_dec_ref(v___y_3069_);
lean_dec_ref(v___y_3068_);
lean_dec_ref(v___y_3030_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3086_ = lean_ctor_get(v___x_3083_, 0);
lean_inc(v_a_3086_);
v_a_3087_ = lean_ctor_get(v___x_3083_, 1);
lean_inc(v_a_3087_);
lean_dec_ref_known(v___x_3083_, 2);
v_a_3038_ = v_a_3086_;
v_a_3039_ = v_a_3087_;
goto v___jp_3037_;
}
}
}
v___jp_3088_:
{
lean_object* v___x_3099_; lean_object* v___x_3100_; uint8_t v___x_3101_; 
v___x_3099_ = lean_mk_empty_array_with_capacity(v___y_3093_);
v___x_3100_ = lean_array_get_size(v_targetDecls_3024_);
v___x_3101_ = lean_nat_dec_lt(v___y_3093_, v___x_3100_);
if (v___x_3101_ == 0)
{
lean_dec_ref(v_pkg_3025_);
v___y_3068_ = v___y_3089_;
v___y_3069_ = v___y_3090_;
v___y_3070_ = v___y_3091_;
v___y_3071_ = v_a_3098_;
v___y_3072_ = v___y_3092_;
v___y_3073_ = v___y_3093_;
v___y_3074_ = v___y_3094_;
v___y_3075_ = v_a_3097_;
v___y_3076_ = v___y_3095_;
v___y_3077_ = v___y_3096_;
v___y_3078_ = v___x_3099_;
goto v___jp_3067_;
}
else
{
size_t v___x_3102_; size_t v___x_3103_; lean_object* v___x_3104_; 
v___x_3102_ = ((size_t)0ULL);
v___x_3103_ = lean_usize_of_nat(v___x_3100_);
v___x_3104_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__3(v_pkg_3025_, v_targetDecls_3024_, v___x_3102_, v___x_3103_, v___x_3099_);
v___y_3068_ = v___y_3089_;
v___y_3069_ = v___y_3090_;
v___y_3070_ = v___y_3091_;
v___y_3071_ = v_a_3098_;
v___y_3072_ = v___y_3092_;
v___y_3073_ = v___y_3093_;
v___y_3074_ = v___y_3094_;
v___y_3075_ = v_a_3097_;
v___y_3076_ = v___y_3095_;
v___y_3077_ = v___y_3096_;
v___y_3078_ = v___x_3104_;
goto v___jp_3067_;
}
}
v___jp_3105_:
{
lean_object* v___x_3118_; lean_object* v___x_3119_; uint8_t v___x_3120_; 
v___x_3118_ = l_Array_append___redArg(v___y_3112_, v___y_3106_);
v___x_3119_ = lean_array_get_size(v___x_3118_);
v___x_3120_ = lean_nat_dec_lt(v___y_3111_, v___x_3119_);
if (v___x_3120_ == 0)
{
lean_dec_ref(v___x_3118_);
v___y_3089_ = v___y_3107_;
v___y_3090_ = v___y_3108_;
v___y_3091_ = v___y_3109_;
v___y_3092_ = v___y_3110_;
v___y_3093_ = v___y_3111_;
v___y_3094_ = v___y_3113_;
v___y_3095_ = v___y_3114_;
v___y_3096_ = v___y_3115_;
v_a_3097_ = v_snd_3116_;
v_a_3098_ = v_a_3117_;
goto v___jp_3088_;
}
else
{
size_t v___x_3121_; size_t v___x_3122_; lean_object* v___x_3123_; 
v___x_3121_ = ((size_t)0ULL);
v___x_3122_ = lean_usize_of_nat(v___x_3119_);
lean_inc_ref(v___y_3030_);
lean_inc_ref(v_pkg_3025_);
v___x_3123_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__4(v_pkg_3025_, v___x_3118_, v___x_3121_, v___x_3122_, v_snd_3116_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v_a_3117_);
lean_dec_ref(v___x_3118_);
if (lean_ptr_tag(v___x_3123_) == 0)
{
lean_object* v_a_3124_; lean_object* v_a_3125_; 
v_a_3124_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_a_3124_);
v_a_3125_ = lean_ctor_get(v___x_3123_, 1);
lean_inc(v_a_3125_);
lean_dec_ref_known(v___x_3123_, 2);
v___y_3089_ = v___y_3107_;
v___y_3090_ = v___y_3108_;
v___y_3091_ = v___y_3109_;
v___y_3092_ = v___y_3110_;
v___y_3093_ = v___y_3111_;
v___y_3094_ = v___y_3113_;
v___y_3095_ = v___y_3114_;
v___y_3096_ = v___y_3115_;
v_a_3097_ = v_a_3124_;
v_a_3098_ = v_a_3125_;
goto v___jp_3088_;
}
else
{
lean_object* v_a_3126_; lean_object* v_a_3127_; 
lean_dec_ref(v___y_3114_);
lean_dec_ref(v___y_3113_);
lean_dec_ref(v___y_3110_);
lean_dec_ref(v___y_3108_);
lean_dec_ref(v___y_3107_);
lean_dec_ref(v___y_3030_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3126_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_a_3126_);
v_a_3127_ = lean_ctor_get(v___x_3123_, 1);
lean_inc(v_a_3127_);
lean_dec_ref_known(v___x_3123_, 2);
v_a_3038_ = v_a_3126_;
v_a_3039_ = v_a_3127_;
goto v___jp_3037_;
}
}
}
v___jp_3128_:
{
lean_object* v_toArray_3141_; lean_object* v___x_3143_; uint8_t v_isShared_3144_; uint8_t v_isSharedCheck_3161_; 
v_toArray_3141_ = lean_ctor_get(v_a_3139_, 1);
v_isSharedCheck_3161_ = !lean_is_exclusive(v_a_3139_);
if (v_isSharedCheck_3161_ == 0)
{
lean_object* v_unused_3162_; 
v_unused_3162_ = lean_ctor_get(v_a_3139_, 0);
lean_dec(v_unused_3162_);
v___x_3143_ = v_a_3139_;
v_isShared_3144_ = v_isSharedCheck_3161_;
goto v_resetjp_3142_;
}
else
{
lean_inc(v_toArray_3141_);
lean_dec(v_a_3139_);
v___x_3143_ = lean_box(0);
v_isShared_3144_ = v_isSharedCheck_3161_;
goto v_resetjp_3142_;
}
v_resetjp_3142_:
{
lean_object* v___x_3145_; lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3145_ = lean_mk_empty_array_with_capacity(v___y_3135_);
v___x_3146_ = lean_array_get_size(v_toArray_3141_);
v___x_3147_ = lean_nat_dec_lt(v___y_3135_, v___x_3146_);
if (v___x_3147_ == 0)
{
lean_del_object(v___x_3143_);
lean_dec_ref(v_toArray_3141_);
lean_dec(v_name_3026_);
v___y_3106_ = v___y_3129_;
v___y_3107_ = v___y_3130_;
v___y_3108_ = v___y_3131_;
v___y_3109_ = v___y_3132_;
v___y_3110_ = v___y_3133_;
v___y_3111_ = v___y_3135_;
v___y_3112_ = v___y_3134_;
v___y_3113_ = v___y_3136_;
v___y_3114_ = v___y_3137_;
v___y_3115_ = v___y_3138_;
v_snd_3116_ = v___x_3145_;
v_a_3117_ = v_a_3140_;
goto v___jp_3105_;
}
else
{
lean_object* v___x_3148_; lean_object* v___x_3149_; lean_object* v___x_3151_; 
v___x_3148_ = l_Lean_NameSet_empty;
v___x_3149_ = l_Lean_NameSet_insert(v___x_3148_, v_name_3026_);
if (v_isShared_3144_ == 0)
{
lean_ctor_set(v___x_3143_, 1, v___x_3145_);
lean_ctor_set(v___x_3143_, 0, v___x_3149_);
v___x_3151_ = v___x_3143_;
goto v_reusejp_3150_;
}
else
{
lean_object* v_reuseFailAlloc_3160_; 
v_reuseFailAlloc_3160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3160_, 0, v___x_3149_);
lean_ctor_set(v_reuseFailAlloc_3160_, 1, v___x_3145_);
v___x_3151_ = v_reuseFailAlloc_3160_;
goto v_reusejp_3150_;
}
v_reusejp_3150_:
{
size_t v___x_3152_; size_t v___x_3153_; lean_object* v___x_3154_; 
v___x_3152_ = ((size_t)0ULL);
v___x_3153_ = lean_usize_of_nat(v___x_3146_);
lean_inc_ref(v___y_3030_);
v___x_3154_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__6(v_toArray_3141_, v___x_3152_, v___x_3153_, v___x_3151_, v___y_3030_, v___x_3023_, v___y_3032_, v___y_3033_, v___y_3034_, v_a_3140_);
lean_dec_ref(v_toArray_3141_);
if (lean_ptr_tag(v___x_3154_) == 0)
{
lean_object* v_a_3155_; lean_object* v_a_3156_; lean_object* v_snd_3157_; 
v_a_3155_ = lean_ctor_get(v___x_3154_, 0);
lean_inc(v_a_3155_);
v_a_3156_ = lean_ctor_get(v___x_3154_, 1);
lean_inc(v_a_3156_);
lean_dec_ref_known(v___x_3154_, 2);
v_snd_3157_ = lean_ctor_get(v_a_3155_, 1);
lean_inc(v_snd_3157_);
lean_dec(v_a_3155_);
v___y_3106_ = v___y_3129_;
v___y_3107_ = v___y_3130_;
v___y_3108_ = v___y_3131_;
v___y_3109_ = v___y_3132_;
v___y_3110_ = v___y_3133_;
v___y_3111_ = v___y_3135_;
v___y_3112_ = v___y_3134_;
v___y_3113_ = v___y_3136_;
v___y_3114_ = v___y_3137_;
v___y_3115_ = v___y_3138_;
v_snd_3116_ = v_snd_3157_;
v_a_3117_ = v_a_3156_;
goto v___jp_3105_;
}
else
{
lean_object* v_a_3158_; lean_object* v_a_3159_; 
lean_dec_ref(v___y_3137_);
lean_dec_ref(v___y_3136_);
lean_dec_ref(v___y_3134_);
lean_dec_ref(v___y_3133_);
lean_dec_ref(v___y_3131_);
lean_dec_ref(v___y_3130_);
lean_dec_ref(v___y_3030_);
lean_dec_ref(v_pkg_3025_);
lean_dec(v___x_3023_);
lean_dec_ref(v_dir_3022_);
lean_dec_ref(v_self_3021_);
v_a_3158_ = lean_ctor_get(v___x_3154_, 0);
lean_inc(v_a_3158_);
v_a_3159_ = lean_ctor_get(v___x_3154_, 1);
lean_inc(v_a_3159_);
lean_dec_ref_known(v___x_3154_, 2);
v_a_3038_ = v_a_3158_;
v_a_3039_ = v_a_3159_;
goto v___jp_3037_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___lam__0___boxed(lean_object* v_self_3260_, lean_object* v_dir_3261_, lean_object* v___x_3262_, lean_object* v_targetDecls_3263_, lean_object* v_pkg_3264_, lean_object* v_name_3265_, lean_object* v___x_3266_, lean_object* v_config_3267_, lean_object* v_config_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_, lean_object* v___y_3271_, lean_object* v___y_3272_, lean_object* v___y_3273_, lean_object* v___y_3274_, lean_object* v___y_3275_){
_start:
{
lean_object* v_res_3276_; 
v_res_3276_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___lam__0(v_self_3260_, v_dir_3261_, v___x_3262_, v_targetDecls_3263_, v_pkg_3264_, v_name_3265_, v___x_3266_, v_config_3267_, v_config_3268_, v___y_3269_, v___y_3270_, v___y_3271_, v___y_3272_, v___y_3273_, v___y_3274_);
lean_dec_ref(v___y_3273_);
lean_dec_ref(v___y_3272_);
lean_dec(v___y_3271_);
lean_dec(v___y_3270_);
lean_dec(v_config_3268_);
lean_dec_ref(v_targetDecls_3263_);
return v_res_3276_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared(lean_object* v_self_3278_, lean_object* v_a_3279_, lean_object* v_a_3280_, lean_object* v_a_3281_, lean_object* v_a_3282_, lean_object* v_a_3283_, lean_object* v_a_3284_){
_start:
{
lean_object* v_pkg_3286_; lean_object* v_name_3287_; lean_object* v_config_3288_; lean_object* v_keyName_3289_; lean_object* v_dir_3290_; lean_object* v_config_3291_; lean_object* v_targetDecls_3292_; lean_object* v___x_3293_; uint8_t v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3297_; lean_object* v___x_3298_; lean_object* v___x_3299_; lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___f_3303_; uint8_t v___x_3304_; lean_object* v___x_3305_; 
v_pkg_3286_ = lean_ctor_get(v_self_3278_, 0);
lean_inc_ref_n(v_pkg_3286_, 2);
v_name_3287_ = lean_ctor_get(v_self_3278_, 1);
lean_inc_n(v_name_3287_, 3);
v_config_3288_ = lean_ctor_get(v_self_3278_, 2);
lean_inc(v_config_3288_);
v_keyName_3289_ = lean_ctor_get(v_pkg_3286_, 2);
v_dir_3290_ = lean_ctor_get(v_pkg_3286_, 4);
lean_inc_ref(v_dir_3290_);
v_config_3291_ = lean_ctor_get(v_pkg_3286_, 6);
lean_inc_ref(v_config_3291_);
v_targetDecls_3292_ = lean_ctor_get(v_pkg_3286_, 15);
lean_inc_ref(v_targetDecls_3292_);
v___x_3293_ = l_Lake_instDataKindDynlib;
v___x_3294_ = 1;
v___x_3295_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3287_, v___x_3294_);
v___x_3296_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___closed__0));
v___x_3297_ = lean_string_append(v___x_3295_, v___x_3296_);
v___x_3298_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_keyName_3289_);
v___x_3299_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3299_, 0, v_keyName_3289_);
lean_ctor_set(v___x_3299_, 1, v_name_3287_);
v___x_3300_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
lean_inc_ref(v_self_3278_);
v___x_3301_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3301_, 0, v___x_3299_);
lean_ctor_set(v___x_3301_, 1, v___x_3300_);
lean_ctor_set(v___x_3301_, 2, v_self_3278_);
lean_ctor_set(v___x_3301_, 3, v___x_3298_);
v___x_3302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3302_, 0, v_pkg_3286_);
v___f_3303_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___lam__0___boxed), 16, 9);
lean_closure_set(v___f_3303_, 0, v_self_3278_);
lean_closure_set(v___f_3303_, 1, v_dir_3290_);
lean_closure_set(v___f_3303_, 2, v___x_3302_);
lean_closure_set(v___f_3303_, 3, v_targetDecls_3292_);
lean_closure_set(v___f_3303_, 4, v_pkg_3286_);
lean_closure_set(v___f_3303_, 5, v_name_3287_);
lean_closure_set(v___f_3303_, 6, v___x_3301_);
lean_closure_set(v___f_3303_, 7, v_config_3291_);
lean_closure_set(v___f_3303_, 8, v_config_3288_);
v___x_3304_ = 0;
v___x_3305_ = l_Lake_ensureJob___redArg(v___x_3293_, v___f_3303_, v_a_3279_, v_a_3280_, v_a_3281_, v_a_3282_, v_a_3283_, v_a_3284_);
if (lean_ptr_tag(v___x_3305_) == 0)
{
lean_object* v_a_3306_; lean_object* v_a_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3330_; 
v_a_3306_ = lean_ctor_get(v___x_3305_, 0);
v_a_3307_ = lean_ctor_get(v___x_3305_, 1);
v_isSharedCheck_3330_ = !lean_is_exclusive(v___x_3305_);
if (v_isSharedCheck_3330_ == 0)
{
v___x_3309_ = v___x_3305_;
v_isShared_3310_ = v_isSharedCheck_3330_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_a_3307_);
lean_inc(v_a_3306_);
lean_dec(v___x_3305_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3330_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v_task_3311_; lean_object* v_kind_3312_; lean_object* v___x_3314_; uint8_t v_isShared_3315_; uint8_t v_isSharedCheck_3328_; 
v_task_3311_ = lean_ctor_get(v_a_3306_, 0);
v_kind_3312_ = lean_ctor_get(v_a_3306_, 1);
v_isSharedCheck_3328_ = !lean_is_exclusive(v_a_3306_);
if (v_isSharedCheck_3328_ == 0)
{
lean_object* v_unused_3329_; 
v_unused_3329_ = lean_ctor_get(v_a_3306_, 2);
lean_dec(v_unused_3329_);
v___x_3314_ = v_a_3306_;
v_isShared_3315_ = v_isSharedCheck_3328_;
goto v_resetjp_3313_;
}
else
{
lean_inc(v_kind_3312_);
lean_inc(v_task_3311_);
lean_dec(v_a_3306_);
v___x_3314_ = lean_box(0);
v_isShared_3315_ = v_isSharedCheck_3328_;
goto v_resetjp_3313_;
}
v_resetjp_3313_:
{
lean_object* v_registeredJobs_3316_; lean_object* v_job_3318_; 
v_registeredJobs_3316_ = lean_ctor_get(v_a_3283_, 4);
if (v_isShared_3315_ == 0)
{
lean_ctor_set(v___x_3314_, 2, v___x_3297_);
v_job_3318_ = v___x_3314_;
goto v_reusejp_3317_;
}
else
{
lean_object* v_reuseFailAlloc_3327_; 
v_reuseFailAlloc_3327_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3327_, 0, v_task_3311_);
lean_ctor_set(v_reuseFailAlloc_3327_, 1, v_kind_3312_);
lean_ctor_set(v_reuseFailAlloc_3327_, 2, v___x_3297_);
v_job_3318_ = v_reuseFailAlloc_3327_;
goto v_reusejp_3317_;
}
v_reusejp_3317_:
{
lean_object* v___x_3319_; lean_object* v___x_3320_; lean_object* v___x_3321_; lean_object* v___x_3322_; lean_object* v___x_3323_; lean_object* v___x_3325_; 
lean_ctor_set_uint8(v_job_3318_, sizeof(void*)*3, v___x_3304_);
v___x_3319_ = lean_st_ref_take(v_registeredJobs_3316_);
lean_inc_ref(v_job_3318_);
v___x_3320_ = l_Lake_Job_toOpaque___redArg(v_job_3318_);
v___x_3321_ = lean_array_push(v___x_3319_, v___x_3320_);
v___x_3322_ = lean_st_ref_put(v_registeredJobs_3316_, v___x_3321_);
v___x_3323_ = l_Lake_Job_renew___redArg(v_job_3318_);
if (v_isShared_3310_ == 0)
{
lean_ctor_set(v___x_3309_, 0, v___x_3323_);
v___x_3325_ = v___x_3309_;
goto v_reusejp_3324_;
}
else
{
lean_object* v_reuseFailAlloc_3326_; 
v_reuseFailAlloc_3326_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3326_, 0, v___x_3323_);
lean_ctor_set(v_reuseFailAlloc_3326_, 1, v_a_3307_);
v___x_3325_ = v_reuseFailAlloc_3326_;
goto v_reusejp_3324_;
}
v_reusejp_3324_:
{
return v___x_3325_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3297_);
return v___x_3305_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared___boxed(lean_object* v_self_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_, lean_object* v_a_3334_, lean_object* v_a_3335_, lean_object* v_a_3336_, lean_object* v_a_3337_, lean_object* v_a_3338_){
_start:
{
lean_object* v_res_3339_; 
v_res_3339_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared(v_self_3331_, v_a_3332_, v_a_3333_, v_a_3334_, v_a_3335_, v_a_3336_, v_a_3337_);
lean_dec_ref(v_a_3336_);
lean_dec_ref(v_a_3335_);
lean_dec(v_a_3334_);
lean_dec(v_a_3333_);
return v_res_3339_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_sharedFacetConfig_spec__0(uint8_t v_fmt_3340_, lean_object* v_a_3341_){
_start:
{
if (v_fmt_3340_ == 0)
{
lean_object* v_path_3342_; 
v_path_3342_ = lean_ctor_get(v_a_3341_, 0);
lean_inc_ref(v_path_3342_);
return v_path_3342_;
}
else
{
lean_object* v_path_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; 
v_path_3343_ = lean_ctor_get(v_a_3341_, 0);
lean_inc_ref(v_path_3343_);
v___x_3344_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_3344_, 0, v_path_3343_);
v___x_3345_ = l_Lean_Json_compress(v___x_3344_);
return v___x_3345_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_LeanLib_sharedFacetConfig_spec__0___boxed(lean_object* v_fmt_3346_, lean_object* v_a_3347_){
_start:
{
uint8_t v_fmt_boxed_3348_; lean_object* v_res_3349_; 
v_fmt_boxed_3348_ = lean_unbox(v_fmt_3346_);
v_res_3349_ = l_Lake_formatQuery___at___00Lake_LeanLib_sharedFacetConfig_spec__0(v_fmt_boxed_3348_, v_a_3347_);
lean_dec_ref(v_a_3347_);
return v_res_3349_;
}
}
static lean_object* _init_l_Lake_LeanLib_sharedFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_3352_; uint8_t v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; lean_object* v___x_3356_; lean_object* v___x_3357_; 
v___f_3352_ = ((lean_object*)(l_Lake_LeanLib_sharedFacetConfig___closed__0));
v___x_3353_ = 1;
v___x_3354_ = l_Lake_instDataKindDynlib;
v___x_3355_ = ((lean_object*)(l_Lake_LeanLib_sharedFacetConfig___closed__1));
v___x_3356_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_3357_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3357_, 0, v___x_3356_);
lean_ctor_set(v___x_3357_, 1, v___x_3355_);
lean_ctor_set(v___x_3357_, 2, v___x_3354_);
lean_ctor_set(v___x_3357_, 3, v___f_3352_);
lean_ctor_set_uint8(v___x_3357_, sizeof(void*)*4, v___x_3353_);
lean_ctor_set_uint8(v___x_3357_, sizeof(void*)*4 + 1, v___x_3353_);
return v___x_3357_;
}
}
static lean_object* _init_l_Lake_LeanLib_sharedFacetConfig(void){
_start:
{
lean_object* v___x_3358_; 
v___x_3358_ = lean_obj_once(&l_Lake_LeanLib_sharedFacetConfig___closed__2, &l_Lake_LeanLib_sharedFacetConfig___closed__2_once, _init_l_Lake_LeanLib_sharedFacetConfig___closed__2);
return v___x_3358_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__1(lean_object* v___x_3359_, lean_object* v_as_3360_, size_t v_sz_3361_, size_t v_i_3362_, lean_object* v_b_3363_, lean_object* v___y_3364_, lean_object* v___y_3365_, lean_object* v___y_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_){
_start:
{
uint8_t v___x_3371_; 
v___x_3371_ = lean_usize_dec_lt(v_i_3362_, v_sz_3361_);
if (v___x_3371_ == 0)
{
lean_object* v___x_3372_; 
lean_dec_ref(v___y_3364_);
lean_dec_ref(v___x_3359_);
v___x_3372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3372_, 0, v_b_3363_);
lean_ctor_set(v___x_3372_, 1, v___y_3369_);
return v___x_3372_;
}
else
{
lean_object* v_a_3373_; lean_object* v___x_3374_; 
v_a_3373_ = lean_array_uget_borrowed(v_as_3360_, v_i_3362_);
lean_inc_ref(v___y_3364_);
lean_inc_n(v_a_3373_, 2);
lean_inc_ref(v___x_3359_);
v___x_3374_ = l___private_Lake_Build_Target_Fetch_0__Lake_PartialBuildKey_fetchInCoreAux(v___x_3359_, v_a_3373_, v_a_3373_, v___x_3371_, v___y_3364_, v___y_3365_, v___y_3366_, v___y_3367_, v___y_3368_, v___y_3369_);
if (lean_ptr_tag(v___x_3374_) == 0)
{
lean_object* v_a_3375_; lean_object* v_a_3376_; lean_object* v_snd_3377_; lean_object* v___x_3378_; lean_object* v___x_3379_; size_t v___x_3380_; size_t v___x_3381_; 
v_a_3375_ = lean_ctor_get(v___x_3374_, 0);
lean_inc(v_a_3375_);
v_a_3376_ = lean_ctor_get(v___x_3374_, 1);
lean_inc(v_a_3376_);
lean_dec_ref_known(v___x_3374_, 2);
v_snd_3377_ = lean_ctor_get(v_a_3375_, 1);
lean_inc(v_snd_3377_);
lean_dec(v_a_3375_);
v___x_3378_ = l_Lake_Job_toOpaque___redArg(v_snd_3377_);
v___x_3379_ = l_Lake_Job_mix___redArg(v_b_3363_, v___x_3378_);
v___x_3380_ = ((size_t)1ULL);
v___x_3381_ = lean_usize_add(v_i_3362_, v___x_3380_);
v_i_3362_ = v___x_3381_;
v_b_3363_ = v___x_3379_;
v___y_3369_ = v_a_3376_;
goto _start;
}
else
{
lean_object* v_a_3383_; lean_object* v_a_3384_; lean_object* v___x_3386_; uint8_t v_isShared_3387_; uint8_t v_isSharedCheck_3391_; 
lean_dec_ref(v___y_3364_);
lean_dec_ref(v_b_3363_);
lean_dec_ref(v___x_3359_);
v_a_3383_ = lean_ctor_get(v___x_3374_, 0);
v_a_3384_ = lean_ctor_get(v___x_3374_, 1);
v_isSharedCheck_3391_ = !lean_is_exclusive(v___x_3374_);
if (v_isSharedCheck_3391_ == 0)
{
v___x_3386_ = v___x_3374_;
v_isShared_3387_ = v_isSharedCheck_3391_;
goto v_resetjp_3385_;
}
else
{
lean_inc(v_a_3384_);
lean_inc(v_a_3383_);
lean_dec(v___x_3374_);
v___x_3386_ = lean_box(0);
v_isShared_3387_ = v_isSharedCheck_3391_;
goto v_resetjp_3385_;
}
v_resetjp_3385_:
{
lean_object* v___x_3389_; 
if (v_isShared_3387_ == 0)
{
v___x_3389_ = v___x_3386_;
goto v_reusejp_3388_;
}
else
{
lean_object* v_reuseFailAlloc_3390_; 
v_reuseFailAlloc_3390_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3390_, 0, v_a_3383_);
lean_ctor_set(v_reuseFailAlloc_3390_, 1, v_a_3384_);
v___x_3389_ = v_reuseFailAlloc_3390_;
goto v_reusejp_3388_;
}
v_reusejp_3388_:
{
return v___x_3389_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__1___boxed(lean_object* v___x_3392_, lean_object* v_as_3393_, lean_object* v_sz_3394_, lean_object* v_i_3395_, lean_object* v_b_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_){
_start:
{
size_t v_sz_boxed_3404_; size_t v_i_boxed_3405_; lean_object* v_res_3406_; 
v_sz_boxed_3404_ = lean_unbox_usize(v_sz_3394_);
lean_dec(v_sz_3394_);
v_i_boxed_3405_ = lean_unbox_usize(v_i_3395_);
lean_dec(v_i_3395_);
v_res_3406_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__1(v___x_3392_, v_as_3393_, v_sz_boxed_3404_, v_i_boxed_3405_, v_b_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_);
lean_dec_ref(v___y_3401_);
lean_dec_ref(v___y_3400_);
lean_dec(v___y_3399_);
lean_dec(v___y_3398_);
lean_dec_ref(v_as_3393_);
return v_res_3406_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__0(lean_object* v___x_3407_, lean_object* v_as_3408_, size_t v_sz_3409_, size_t v_i_3410_, lean_object* v_b_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_){
_start:
{
uint8_t v___x_3419_; 
v___x_3419_ = lean_usize_dec_lt(v_i_3410_, v_sz_3409_);
if (v___x_3419_ == 0)
{
lean_object* v___x_3420_; 
lean_dec_ref(v___y_3412_);
lean_dec_ref(v___x_3407_);
v___x_3420_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3420_, 0, v_b_3411_);
lean_ctor_set(v___x_3420_, 1, v___y_3417_);
return v___x_3420_;
}
else
{
lean_object* v_a_3421_; lean_object* v___x_3422_; 
v_a_3421_ = lean_array_uget_borrowed(v_as_3408_, v_i_3410_);
lean_inc_ref(v___y_3412_);
lean_inc(v_a_3421_);
lean_inc_ref(v___x_3407_);
v___x_3422_ = l_Lake_Package_fetchTargetJob(v___x_3407_, v_a_3421_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_);
if (lean_ptr_tag(v___x_3422_) == 0)
{
lean_object* v_a_3423_; lean_object* v_a_3424_; lean_object* v___x_3425_; size_t v___x_3426_; size_t v___x_3427_; 
v_a_3423_ = lean_ctor_get(v___x_3422_, 0);
lean_inc(v_a_3423_);
v_a_3424_ = lean_ctor_get(v___x_3422_, 1);
lean_inc(v_a_3424_);
lean_dec_ref_known(v___x_3422_, 2);
v___x_3425_ = l_Lake_Job_mix___redArg(v_b_3411_, v_a_3423_);
v___x_3426_ = ((size_t)1ULL);
v___x_3427_ = lean_usize_add(v_i_3410_, v___x_3426_);
v_i_3410_ = v___x_3427_;
v_b_3411_ = v___x_3425_;
v___y_3417_ = v_a_3424_;
goto _start;
}
else
{
lean_object* v_a_3429_; lean_object* v_a_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3437_; 
lean_dec_ref(v___y_3412_);
lean_dec_ref(v_b_3411_);
lean_dec_ref(v___x_3407_);
v_a_3429_ = lean_ctor_get(v___x_3422_, 0);
v_a_3430_ = lean_ctor_get(v___x_3422_, 1);
v_isSharedCheck_3437_ = !lean_is_exclusive(v___x_3422_);
if (v_isSharedCheck_3437_ == 0)
{
v___x_3432_ = v___x_3422_;
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_a_3430_);
lean_inc(v_a_3429_);
lean_dec(v___x_3422_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3437_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___x_3435_; 
if (v_isShared_3433_ == 0)
{
v___x_3435_ = v___x_3432_;
goto v_reusejp_3434_;
}
else
{
lean_object* v_reuseFailAlloc_3436_; 
v_reuseFailAlloc_3436_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3436_, 0, v_a_3429_);
lean_ctor_set(v_reuseFailAlloc_3436_, 1, v_a_3430_);
v___x_3435_ = v_reuseFailAlloc_3436_;
goto v_reusejp_3434_;
}
v_reusejp_3434_:
{
return v___x_3435_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__0___boxed(lean_object* v___x_3438_, lean_object* v_as_3439_, lean_object* v_sz_3440_, lean_object* v_i_3441_, lean_object* v_b_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_){
_start:
{
size_t v_sz_boxed_3450_; size_t v_i_boxed_3451_; lean_object* v_res_3452_; 
v_sz_boxed_3450_ = lean_unbox_usize(v_sz_3440_);
lean_dec(v_sz_3440_);
v_i_boxed_3451_ = lean_unbox_usize(v_i_3441_);
lean_dec(v_i_3441_);
v_res_3452_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__0(v___x_3438_, v_as_3439_, v_sz_boxed_3450_, v_i_boxed_3451_, v_b_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_);
lean_dec_ref(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v_as_3439_);
return v_res_3452_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___lam__0(lean_object* v___x_3453_, lean_object* v_config_3454_, lean_object* v_job_3455_, lean_object* v_pkg_3456_, lean_object* v___y_3457_, lean_object* v___y_3458_, lean_object* v___y_3459_, lean_object* v___y_3460_, lean_object* v___y_3461_, lean_object* v___y_3462_){
_start:
{
lean_object* v___x_3464_; 
lean_inc_ref(v___y_3457_);
lean_inc_ref(v___y_3461_);
lean_inc_ref(v___y_3460_);
lean_inc(v___y_3459_);
lean_inc(v___y_3458_);
v___x_3464_ = lean_apply_7(v___y_3457_, v___x_3453_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, lean_box(0));
if (lean_ptr_tag(v___x_3464_) == 0)
{
lean_object* v_a_3465_; lean_object* v_a_3466_; lean_object* v_needs_3467_; lean_object* v_extraDepTargets_3468_; lean_object* v___x_3469_; size_t v_sz_3470_; size_t v___x_3471_; lean_object* v___x_3472_; 
v_a_3465_ = lean_ctor_get(v___x_3464_, 0);
lean_inc(v_a_3465_);
v_a_3466_ = lean_ctor_get(v___x_3464_, 1);
lean_inc(v_a_3466_);
lean_dec_ref_known(v___x_3464_, 2);
v_needs_3467_ = lean_ctor_get(v_config_3454_, 5);
v_extraDepTargets_3468_ = lean_ctor_get(v_config_3454_, 6);
v___x_3469_ = l_Lake_Job_mix___redArg(v_job_3455_, v_a_3465_);
v_sz_3470_ = lean_array_size(v_extraDepTargets_3468_);
v___x_3471_ = ((size_t)0ULL);
lean_inc_ref(v___y_3457_);
lean_inc_ref(v_pkg_3456_);
v___x_3472_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__0(v_pkg_3456_, v_extraDepTargets_3468_, v_sz_3470_, v___x_3471_, v___x_3469_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v_a_3466_);
if (lean_ptr_tag(v___x_3472_) == 0)
{
lean_object* v_a_3473_; lean_object* v_a_3474_; size_t v_sz_3475_; lean_object* v___x_3476_; 
v_a_3473_ = lean_ctor_get(v___x_3472_, 0);
lean_inc(v_a_3473_);
v_a_3474_ = lean_ctor_get(v___x_3472_, 1);
lean_inc(v_a_3474_);
lean_dec_ref_known(v___x_3472_, 2);
v_sz_3475_ = lean_array_size(v_needs_3467_);
v___x_3476_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets_spec__1(v_pkg_3456_, v_needs_3467_, v_sz_3475_, v___x_3471_, v_a_3473_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v_a_3474_);
return v___x_3476_;
}
else
{
lean_dec_ref(v___y_3457_);
lean_dec_ref(v_pkg_3456_);
return v___x_3472_;
}
}
else
{
lean_dec_ref(v___y_3457_);
lean_dec_ref(v_pkg_3456_);
lean_dec_ref(v_job_3455_);
return v___x_3464_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___lam__0___boxed(lean_object* v___x_3477_, lean_object* v_config_3478_, lean_object* v_job_3479_, lean_object* v_pkg_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_, lean_object* v___y_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_){
_start:
{
lean_object* v_res_3488_; 
v_res_3488_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___lam__0(v___x_3477_, v_config_3478_, v_job_3479_, v_pkg_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_, v___y_3486_);
lean_dec_ref(v___y_3485_);
lean_dec_ref(v___y_3484_);
lean_dec(v___y_3483_);
lean_dec(v___y_3482_);
lean_dec(v_config_3478_);
return v_res_3488_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets(lean_object* v_self_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_){
_start:
{
lean_object* v_pkg_3499_; lean_object* v_name_3500_; lean_object* v_config_3501_; lean_object* v_baseName_3502_; lean_object* v_keyName_3503_; lean_object* v___x_3504_; uint8_t v___x_3505_; lean_object* v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; lean_object* v___x_3509_; lean_object* v___x_3510_; lean_object* v___x_3511_; lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; lean_object* v___x_3515_; lean_object* v___x_3516_; uint8_t v___x_3517_; uint8_t v___x_3518_; lean_object* v___x_3519_; lean_object* v___x_3520_; lean_object* v___x_3521_; lean_object* v___x_3522_; lean_object* v___x_3523_; lean_object* v_job_3524_; lean_object* v___x_3525_; lean_object* v___x_3526_; lean_object* v___x_3527_; lean_object* v___x_3528_; lean_object* v___f_3529_; lean_object* v___x_3530_; 
v_pkg_3499_ = lean_ctor_get(v_self_3491_, 0);
lean_inc_ref_n(v_pkg_3499_, 2);
v_name_3500_ = lean_ctor_get(v_self_3491_, 1);
lean_inc(v_name_3500_);
v_config_3501_ = lean_ctor_get(v_self_3491_, 2);
lean_inc(v_config_3501_);
lean_dec_ref(v_self_3491_);
v_baseName_3502_ = lean_ctor_get(v_pkg_3499_, 1);
v_keyName_3503_ = lean_ctor_get(v_pkg_3499_, 2);
v___x_3504_ = l_Lake_instDataKindUnit;
v___x_3505_ = 1;
lean_inc(v_baseName_3502_);
v___x_3506_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3502_, v___x_3505_);
v___x_3507_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__0));
v___x_3508_ = lean_string_append(v___x_3506_, v___x_3507_);
v___x_3509_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_3500_, v___x_3505_);
v___x_3510_ = lean_string_append(v___x_3508_, v___x_3509_);
lean_dec_ref(v___x_3509_);
v___x_3511_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___closed__1));
v___x_3512_ = lean_string_append(v___x_3510_, v___x_3511_);
v___x_3513_ = lean_box(0);
v___x_3514_ = lean_box(0);
v___x_3515_ = lean_unsigned_to_nat(0u);
v___x_3516_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildElabArts___lam__0___closed__0));
v___x_3517_ = 0;
v___x_3518_ = 0;
lean_inc_ref(v___x_3512_);
v___x_3519_ = l_Lake_BuildTrace_nil(v___x_3512_);
v___x_3520_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3520_, 0, v___x_3516_);
lean_ctor_set(v___x_3520_, 1, v___x_3519_);
lean_ctor_set(v___x_3520_, 2, v___x_3515_);
lean_ctor_set_uint8(v___x_3520_, sizeof(void*)*3, v___x_3517_);
lean_ctor_set_uint8(v___x_3520_, sizeof(void*)*3 + 1, v___x_3518_);
lean_ctor_set_uint8(v___x_3520_, sizeof(void*)*3 + 2, v___x_3518_);
v___x_3521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3521_, 0, v___x_3513_);
lean_ctor_set(v___x_3521_, 1, v___x_3520_);
v___x_3522_ = lean_task_pure(v___x_3521_);
v___x_3523_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recCollectLocalModules___lam__0___closed__0));
v_job_3524_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_job_3524_, 0, v___x_3522_);
lean_ctor_set(v_job_3524_, 1, v___x_3514_);
lean_ctor_set(v_job_3524_, 2, v___x_3523_);
lean_ctor_set_uint8(v_job_3524_, sizeof(void*)*3, v___x_3518_);
v___x_3525_ = l_Lake_Package_extraDepFacet;
lean_inc(v_keyName_3503_);
v___x_3526_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3526_, 0, v_keyName_3503_);
v___x_3527_ = l_Lake_Package_keyword;
v___x_3528_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3528_, 0, v___x_3526_);
lean_ctor_set(v___x_3528_, 1, v___x_3527_);
lean_ctor_set(v___x_3528_, 2, v_pkg_3499_);
lean_ctor_set(v___x_3528_, 3, v___x_3525_);
v___f_3529_ = lean_alloc_closure((void*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___lam__0___boxed), 11, 4);
lean_closure_set(v___f_3529_, 0, v___x_3528_);
lean_closure_set(v___f_3529_, 1, v_config_3501_);
lean_closure_set(v___f_3529_, 2, v_job_3524_);
lean_closure_set(v___f_3529_, 3, v_pkg_3499_);
v___x_3530_ = l_Lake_ensureJob___redArg(v___x_3504_, v___f_3529_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_, v_a_3497_);
if (lean_ptr_tag(v___x_3530_) == 0)
{
lean_object* v_a_3531_; lean_object* v_a_3532_; lean_object* v___x_3534_; uint8_t v_isShared_3535_; uint8_t v_isSharedCheck_3555_; 
v_a_3531_ = lean_ctor_get(v___x_3530_, 0);
v_a_3532_ = lean_ctor_get(v___x_3530_, 1);
v_isSharedCheck_3555_ = !lean_is_exclusive(v___x_3530_);
if (v_isSharedCheck_3555_ == 0)
{
v___x_3534_ = v___x_3530_;
v_isShared_3535_ = v_isSharedCheck_3555_;
goto v_resetjp_3533_;
}
else
{
lean_inc(v_a_3532_);
lean_inc(v_a_3531_);
lean_dec(v___x_3530_);
v___x_3534_ = lean_box(0);
v_isShared_3535_ = v_isSharedCheck_3555_;
goto v_resetjp_3533_;
}
v_resetjp_3533_:
{
lean_object* v_task_3536_; lean_object* v_kind_3537_; lean_object* v___x_3539_; uint8_t v_isShared_3540_; uint8_t v_isSharedCheck_3553_; 
v_task_3536_ = lean_ctor_get(v_a_3531_, 0);
v_kind_3537_ = lean_ctor_get(v_a_3531_, 1);
v_isSharedCheck_3553_ = !lean_is_exclusive(v_a_3531_);
if (v_isSharedCheck_3553_ == 0)
{
lean_object* v_unused_3554_; 
v_unused_3554_ = lean_ctor_get(v_a_3531_, 2);
lean_dec(v_unused_3554_);
v___x_3539_ = v_a_3531_;
v_isShared_3540_ = v_isSharedCheck_3553_;
goto v_resetjp_3538_;
}
else
{
lean_inc(v_kind_3537_);
lean_inc(v_task_3536_);
lean_dec(v_a_3531_);
v___x_3539_ = lean_box(0);
v_isShared_3540_ = v_isSharedCheck_3553_;
goto v_resetjp_3538_;
}
v_resetjp_3538_:
{
lean_object* v_registeredJobs_3541_; lean_object* v_job_3543_; 
v_registeredJobs_3541_ = lean_ctor_get(v_a_3496_, 4);
if (v_isShared_3540_ == 0)
{
lean_ctor_set(v___x_3539_, 2, v___x_3512_);
v_job_3543_ = v___x_3539_;
goto v_reusejp_3542_;
}
else
{
lean_object* v_reuseFailAlloc_3552_; 
v_reuseFailAlloc_3552_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3552_, 0, v_task_3536_);
lean_ctor_set(v_reuseFailAlloc_3552_, 1, v_kind_3537_);
lean_ctor_set(v_reuseFailAlloc_3552_, 2, v___x_3512_);
v_job_3543_ = v_reuseFailAlloc_3552_;
goto v_reusejp_3542_;
}
v_reusejp_3542_:
{
lean_object* v___x_3544_; lean_object* v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3550_; 
lean_ctor_set_uint8(v_job_3543_, sizeof(void*)*3, v___x_3518_);
v___x_3544_ = lean_st_ref_take(v_registeredJobs_3541_);
lean_inc_ref(v_job_3543_);
v___x_3545_ = l_Lake_Job_toOpaque___redArg(v_job_3543_);
v___x_3546_ = lean_array_push(v___x_3544_, v___x_3545_);
v___x_3547_ = lean_st_ref_put(v_registeredJobs_3541_, v___x_3546_);
v___x_3548_ = l_Lake_Job_renew___redArg(v_job_3543_);
if (v_isShared_3535_ == 0)
{
lean_ctor_set(v___x_3534_, 0, v___x_3548_);
v___x_3550_ = v___x_3534_;
goto v_reusejp_3549_;
}
else
{
lean_object* v_reuseFailAlloc_3551_; 
v_reuseFailAlloc_3551_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3551_, 0, v___x_3548_);
lean_ctor_set(v_reuseFailAlloc_3551_, 1, v_a_3532_);
v___x_3550_ = v_reuseFailAlloc_3551_;
goto v_reusejp_3549_;
}
v_reusejp_3549_:
{
return v___x_3550_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3512_);
return v___x_3530_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets___boxed(lean_object* v_self_3556_, lean_object* v_a_3557_, lean_object* v_a_3558_, lean_object* v_a_3559_, lean_object* v_a_3560_, lean_object* v_a_3561_, lean_object* v_a_3562_, lean_object* v_a_3563_){
_start:
{
lean_object* v_res_3564_; 
v_res_3564_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildExtraDepTargets(v_self_3556_, v_a_3557_, v_a_3558_, v_a_3559_, v_a_3560_, v_a_3561_, v_a_3562_);
lean_dec_ref(v_a_3561_);
lean_dec_ref(v_a_3560_);
lean_dec(v_a_3559_);
lean_dec(v_a_3558_);
return v_res_3564_;
}
}
static lean_object* _init_l_Lake_LeanLib_extraDepFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3566_; uint8_t v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; lean_object* v___x_3571_; 
v___f_3566_ = ((lean_object*)(l_Lake_LeanLib_elabArtsFacetConfig___closed__0));
v___x_3567_ = 1;
v___x_3568_ = l_Lake_instDataKindUnit;
v___x_3569_ = ((lean_object*)(l_Lake_LeanLib_extraDepFacetConfig___closed__0));
v___x_3570_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_3571_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3571_, 0, v___x_3570_);
lean_ctor_set(v___x_3571_, 1, v___x_3569_);
lean_ctor_set(v___x_3571_, 2, v___x_3568_);
lean_ctor_set(v___x_3571_, 3, v___f_3566_);
lean_ctor_set_uint8(v___x_3571_, sizeof(void*)*4, v___x_3567_);
lean_ctor_set_uint8(v___x_3571_, sizeof(void*)*4 + 1, v___x_3567_);
return v___x_3571_;
}
}
static lean_object* _init_l_Lake_LeanLib_extraDepFacetConfig(void){
_start:
{
lean_object* v___x_3572_; 
v___x_3572_ = lean_obj_once(&l_Lake_LeanLib_extraDepFacetConfig___closed__1, &l_Lake_LeanLib_extraDepFacetConfig___closed__1_once, _init_l_Lake_LeanLib_extraDepFacetConfig___closed__1);
return v___x_3572_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets_spec__0(lean_object* v_self_3573_, size_t v_sz_3574_, size_t v_i_3575_, lean_object* v_bs_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_){
_start:
{
uint8_t v___x_3584_; 
v___x_3584_ = lean_usize_dec_lt(v_i_3575_, v_sz_3574_);
if (v___x_3584_ == 0)
{
lean_object* v___x_3585_; 
lean_dec_ref(v___y_3577_);
lean_dec_ref(v_self_3573_);
v___x_3585_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3585_, 0, v_bs_3576_);
lean_ctor_set(v___x_3585_, 1, v___y_3582_);
return v___x_3585_;
}
else
{
lean_object* v_pkg_3586_; lean_object* v_name_3587_; lean_object* v_keyName_3588_; lean_object* v_v_3589_; lean_object* v___x_3590_; lean_object* v_bs_x27_3591_; lean_object* v___x_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; 
v_pkg_3586_ = lean_ctor_get(v_self_3573_, 0);
v_name_3587_ = lean_ctor_get(v_self_3573_, 1);
v_keyName_3588_ = lean_ctor_get(v_pkg_3586_, 2);
v_v_3589_ = lean_array_uget(v_bs_3576_, v_i_3575_);
v___x_3590_ = lean_unsigned_to_nat(0u);
v_bs_x27_3591_ = lean_array_uset(v_bs_3576_, v_i_3575_, v___x_3590_);
lean_inc(v_name_3587_);
lean_inc(v_keyName_3588_);
v___x_3592_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_3592_, 0, v_keyName_3588_);
lean_ctor_set(v___x_3592_, 1, v_name_3587_);
v___x_3593_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
lean_inc_ref(v_self_3573_);
v___x_3594_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3594_, 0, v___x_3592_);
lean_ctor_set(v___x_3594_, 1, v___x_3593_);
lean_ctor_set(v___x_3594_, 2, v_self_3573_);
lean_ctor_set(v___x_3594_, 3, v_v_3589_);
lean_inc_ref(v___y_3577_);
lean_inc_ref(v___y_3581_);
lean_inc_ref(v___y_3580_);
lean_inc(v___y_3579_);
lean_inc(v___y_3578_);
v___x_3595_ = lean_apply_7(v___y_3577_, v___x_3594_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_, v___y_3582_, lean_box(0));
if (lean_ptr_tag(v___x_3595_) == 0)
{
lean_object* v_a_3596_; lean_object* v_a_3597_; lean_object* v___x_3598_; size_t v___x_3599_; size_t v___x_3600_; lean_object* v___x_3601_; 
v_a_3596_ = lean_ctor_get(v___x_3595_, 0);
lean_inc(v_a_3596_);
v_a_3597_ = lean_ctor_get(v___x_3595_, 1);
lean_inc(v_a_3597_);
lean_dec_ref_known(v___x_3595_, 2);
v___x_3598_ = l_Lake_Job_toOpaque___redArg(v_a_3596_);
v___x_3599_ = ((size_t)1ULL);
v___x_3600_ = lean_usize_add(v_i_3575_, v___x_3599_);
v___x_3601_ = lean_array_uset(v_bs_x27_3591_, v_i_3575_, v___x_3598_);
v_i_3575_ = v___x_3600_;
v_bs_3576_ = v___x_3601_;
v___y_3582_ = v_a_3597_;
goto _start;
}
else
{
lean_object* v_a_3603_; lean_object* v_a_3604_; lean_object* v___x_3606_; uint8_t v_isShared_3607_; uint8_t v_isSharedCheck_3611_; 
lean_dec_ref(v_bs_x27_3591_);
lean_dec_ref(v___y_3577_);
lean_dec_ref(v_self_3573_);
v_a_3603_ = lean_ctor_get(v___x_3595_, 0);
v_a_3604_ = lean_ctor_get(v___x_3595_, 1);
v_isSharedCheck_3611_ = !lean_is_exclusive(v___x_3595_);
if (v_isSharedCheck_3611_ == 0)
{
v___x_3606_ = v___x_3595_;
v_isShared_3607_ = v_isSharedCheck_3611_;
goto v_resetjp_3605_;
}
else
{
lean_inc(v_a_3604_);
lean_inc(v_a_3603_);
lean_dec(v___x_3595_);
v___x_3606_ = lean_box(0);
v_isShared_3607_ = v_isSharedCheck_3611_;
goto v_resetjp_3605_;
}
v_resetjp_3605_:
{
lean_object* v___x_3609_; 
if (v_isShared_3607_ == 0)
{
v___x_3609_ = v___x_3606_;
goto v_reusejp_3608_;
}
else
{
lean_object* v_reuseFailAlloc_3610_; 
v_reuseFailAlloc_3610_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3610_, 0, v_a_3603_);
lean_ctor_set(v_reuseFailAlloc_3610_, 1, v_a_3604_);
v___x_3609_ = v_reuseFailAlloc_3610_;
goto v_reusejp_3608_;
}
v_reusejp_3608_:
{
return v___x_3609_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets_spec__0___boxed(lean_object* v_self_3612_, lean_object* v_sz_3613_, lean_object* v_i_3614_, lean_object* v_bs_3615_, lean_object* v___y_3616_, lean_object* v___y_3617_, lean_object* v___y_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
size_t v_sz_boxed_3623_; size_t v_i_boxed_3624_; lean_object* v_res_3625_; 
v_sz_boxed_3623_ = lean_unbox_usize(v_sz_3613_);
lean_dec(v_sz_3613_);
v_i_boxed_3624_ = lean_unbox_usize(v_i_3614_);
lean_dec(v_i_3614_);
v_res_3625_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets_spec__0(v_self_3612_, v_sz_boxed_3623_, v_i_boxed_3624_, v_bs_3615_, v___y_3616_, v___y_3617_, v___y_3618_, v___y_3619_, v___y_3620_, v___y_3621_);
lean_dec_ref(v___y_3620_);
lean_dec_ref(v___y_3619_);
lean_dec(v___y_3618_);
lean_dec(v___y_3617_);
return v_res_3625_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets(lean_object* v_self_3627_, lean_object* v_a_3628_, lean_object* v_a_3629_, lean_object* v_a_3630_, lean_object* v_a_3631_, lean_object* v_a_3632_, lean_object* v_a_3633_){
_start:
{
lean_object* v_config_3635_; lean_object* v_defaultFacets_3636_; size_t v_sz_3637_; size_t v___x_3638_; lean_object* v___x_3639_; 
v_config_3635_ = lean_ctor_get(v_self_3627_, 2);
v_defaultFacets_3636_ = lean_ctor_get(v_config_3635_, 7);
lean_inc_ref(v_defaultFacets_3636_);
v_sz_3637_ = lean_array_size(v_defaultFacets_3636_);
v___x_3638_ = ((size_t)0ULL);
v___x_3639_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets_spec__0(v_self_3627_, v_sz_3637_, v___x_3638_, v_defaultFacets_3636_, v_a_3628_, v_a_3629_, v_a_3630_, v_a_3631_, v_a_3632_, v_a_3633_);
if (lean_ptr_tag(v___x_3639_) == 0)
{
lean_object* v_a_3640_; lean_object* v_a_3641_; lean_object* v___x_3643_; uint8_t v_isShared_3644_; uint8_t v_isSharedCheck_3650_; 
v_a_3640_ = lean_ctor_get(v___x_3639_, 0);
v_a_3641_ = lean_ctor_get(v___x_3639_, 1);
v_isSharedCheck_3650_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3650_ == 0)
{
v___x_3643_ = v___x_3639_;
v_isShared_3644_ = v_isSharedCheck_3650_;
goto v_resetjp_3642_;
}
else
{
lean_inc(v_a_3641_);
lean_inc(v_a_3640_);
lean_dec(v___x_3639_);
v___x_3643_ = lean_box(0);
v_isShared_3644_ = v_isSharedCheck_3650_;
goto v_resetjp_3642_;
}
v_resetjp_3642_:
{
lean_object* v___x_3645_; lean_object* v___x_3646_; lean_object* v___x_3648_; 
v___x_3645_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___closed__0));
v___x_3646_ = l_Lake_Job_mixArray___redArg(v_a_3640_, v___x_3645_);
lean_dec(v_a_3640_);
if (v_isShared_3644_ == 0)
{
lean_ctor_set(v___x_3643_, 0, v___x_3646_);
v___x_3648_ = v___x_3643_;
goto v_reusejp_3647_;
}
else
{
lean_object* v_reuseFailAlloc_3649_; 
v_reuseFailAlloc_3649_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3649_, 0, v___x_3646_);
lean_ctor_set(v_reuseFailAlloc_3649_, 1, v_a_3641_);
v___x_3648_ = v_reuseFailAlloc_3649_;
goto v_reusejp_3647_;
}
v_reusejp_3647_:
{
return v___x_3648_;
}
}
}
else
{
lean_object* v_a_3651_; lean_object* v_a_3652_; lean_object* v___x_3654_; uint8_t v_isShared_3655_; uint8_t v_isSharedCheck_3659_; 
v_a_3651_ = lean_ctor_get(v___x_3639_, 0);
v_a_3652_ = lean_ctor_get(v___x_3639_, 1);
v_isSharedCheck_3659_ = !lean_is_exclusive(v___x_3639_);
if (v_isSharedCheck_3659_ == 0)
{
v___x_3654_ = v___x_3639_;
v_isShared_3655_ = v_isSharedCheck_3659_;
goto v_resetjp_3653_;
}
else
{
lean_inc(v_a_3652_);
lean_inc(v_a_3651_);
lean_dec(v___x_3639_);
v___x_3654_ = lean_box(0);
v_isShared_3655_ = v_isSharedCheck_3659_;
goto v_resetjp_3653_;
}
v_resetjp_3653_:
{
lean_object* v___x_3657_; 
if (v_isShared_3655_ == 0)
{
v___x_3657_ = v___x_3654_;
goto v_reusejp_3656_;
}
else
{
lean_object* v_reuseFailAlloc_3658_; 
v_reuseFailAlloc_3658_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3658_, 0, v_a_3651_);
lean_ctor_set(v_reuseFailAlloc_3658_, 1, v_a_3652_);
v___x_3657_ = v_reuseFailAlloc_3658_;
goto v_reusejp_3656_;
}
v_reusejp_3656_:
{
return v___x_3657_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets___boxed(lean_object* v_self_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_, lean_object* v_a_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_){
_start:
{
lean_object* v_res_3668_; 
v_res_3668_ = l___private_Lake_Build_Library_0__Lake_LeanLib_recBuildDefaultFacets(v_self_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, v_a_3666_);
lean_dec_ref(v_a_3665_);
lean_dec_ref(v_a_3664_);
lean_dec(v_a_3663_);
lean_dec(v_a_3662_);
return v_res_3668_;
}
}
static lean_object* _init_l_Lake_LeanLib_defaultFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3670_; uint8_t v___x_3671_; lean_object* v___x_3672_; lean_object* v___x_3673_; lean_object* v___x_3674_; lean_object* v___x_3675_; 
v___f_3670_ = ((lean_object*)(l_Lake_LeanLib_elabArtsFacetConfig___closed__0));
v___x_3671_ = 1;
v___x_3672_ = l_Lake_instDataKindUnit;
v___x_3673_ = ((lean_object*)(l_Lake_LeanLib_defaultFacetConfig___closed__0));
v___x_3674_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig___closed__2));
v___x_3675_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3675_, 0, v___x_3674_);
lean_ctor_set(v___x_3675_, 1, v___x_3673_);
lean_ctor_set(v___x_3675_, 2, v___x_3672_);
lean_ctor_set(v___x_3675_, 3, v___f_3670_);
lean_ctor_set_uint8(v___x_3675_, sizeof(void*)*4, v___x_3671_);
lean_ctor_set_uint8(v___x_3675_, sizeof(void*)*4 + 1, v___x_3671_);
return v___x_3675_;
}
}
static lean_object* _init_l_Lake_LeanLib_defaultFacetConfig(void){
_start:
{
lean_object* v___x_3676_; 
v___x_3676_ = lean_obj_once(&l_Lake_LeanLib_defaultFacetConfig___closed__1, &l_Lake_LeanLib_defaultFacetConfig___closed__1_once, _init_l_Lake_LeanLib_defaultFacetConfig___closed__1);
return v___x_3676_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(lean_object* v_k_3677_, lean_object* v_v_3678_, lean_object* v_t_3679_){
_start:
{
if (!lean_is_scalar(v_t_3679_))
{
lean_object* v_size_3680_; lean_object* v_k_3681_; lean_object* v_v_3682_; lean_object* v_l_3683_; lean_object* v_r_3684_; lean_object* v___x_3686_; uint8_t v_isShared_3687_; uint8_t v_isSharedCheck_3964_; 
v_size_3680_ = lean_ctor_get(v_t_3679_, 0);
v_k_3681_ = lean_ctor_get(v_t_3679_, 1);
v_v_3682_ = lean_ctor_get(v_t_3679_, 2);
v_l_3683_ = lean_ctor_get(v_t_3679_, 3);
v_r_3684_ = lean_ctor_get(v_t_3679_, 4);
v_isSharedCheck_3964_ = !lean_is_exclusive(v_t_3679_);
if (v_isSharedCheck_3964_ == 0)
{
v___x_3686_ = v_t_3679_;
v_isShared_3687_ = v_isSharedCheck_3964_;
goto v_resetjp_3685_;
}
else
{
lean_inc(v_r_3684_);
lean_inc(v_l_3683_);
lean_inc(v_v_3682_);
lean_inc(v_k_3681_);
lean_inc(v_size_3680_);
lean_dec(v_t_3679_);
v___x_3686_ = lean_box(0);
v_isShared_3687_ = v_isSharedCheck_3964_;
goto v_resetjp_3685_;
}
v_resetjp_3685_:
{
uint8_t v___x_3688_; 
v___x_3688_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_3677_, v_k_3681_);
switch(v___x_3688_)
{
case 0:
{
lean_object* v_impl_3689_; lean_object* v___x_3690_; 
lean_dec(v_size_3680_);
v_impl_3689_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v_k_3677_, v_v_3678_, v_l_3683_);
v___x_3690_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_3684_))
{
lean_object* v_size_3691_; lean_object* v_size_3692_; lean_object* v_k_3693_; lean_object* v_v_3694_; lean_object* v_l_3695_; lean_object* v_r_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; uint8_t v___x_3699_; 
v_size_3691_ = lean_ctor_get(v_r_3684_, 0);
v_size_3692_ = lean_ctor_get(v_impl_3689_, 0);
v_k_3693_ = lean_ctor_get(v_impl_3689_, 1);
v_v_3694_ = lean_ctor_get(v_impl_3689_, 2);
v_l_3695_ = lean_ctor_get(v_impl_3689_, 3);
v_r_3696_ = lean_ctor_get(v_impl_3689_, 4);
lean_inc(v_r_3696_);
v___x_3697_ = lean_unsigned_to_nat(3u);
v___x_3698_ = lean_nat_mul(v___x_3697_, v_size_3691_);
v___x_3699_ = lean_nat_dec_lt(v___x_3698_, v_size_3692_);
lean_dec(v___x_3698_);
if (v___x_3699_ == 0)
{
lean_object* v___x_3700_; lean_object* v___x_3701_; lean_object* v___x_3703_; 
lean_dec(v_r_3696_);
v___x_3700_ = lean_nat_add(v___x_3690_, v_size_3692_);
v___x_3701_ = lean_nat_add(v___x_3700_, v_size_3691_);
lean_dec(v___x_3700_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 3, v_impl_3689_);
lean_ctor_set(v___x_3686_, 0, v___x_3701_);
v___x_3703_ = v___x_3686_;
goto v_reusejp_3702_;
}
else
{
lean_object* v_reuseFailAlloc_3704_; 
v_reuseFailAlloc_3704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3704_, 0, v___x_3701_);
lean_ctor_set(v_reuseFailAlloc_3704_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3704_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3704_, 3, v_impl_3689_);
lean_ctor_set(v_reuseFailAlloc_3704_, 4, v_r_3684_);
v___x_3703_ = v_reuseFailAlloc_3704_;
goto v_reusejp_3702_;
}
v_reusejp_3702_:
{
return v___x_3703_;
}
}
else
{
lean_object* v___x_3706_; uint8_t v_isShared_3707_; uint8_t v_isSharedCheck_3770_; 
lean_inc(v_l_3695_);
lean_inc(v_v_3694_);
lean_inc(v_k_3693_);
lean_inc(v_size_3692_);
v_isSharedCheck_3770_ = !lean_is_exclusive(v_impl_3689_);
if (v_isSharedCheck_3770_ == 0)
{
lean_object* v_unused_3771_; lean_object* v_unused_3772_; lean_object* v_unused_3773_; lean_object* v_unused_3774_; lean_object* v_unused_3775_; 
v_unused_3771_ = lean_ctor_get(v_impl_3689_, 4);
lean_dec(v_unused_3771_);
v_unused_3772_ = lean_ctor_get(v_impl_3689_, 3);
lean_dec(v_unused_3772_);
v_unused_3773_ = lean_ctor_get(v_impl_3689_, 2);
lean_dec(v_unused_3773_);
v_unused_3774_ = lean_ctor_get(v_impl_3689_, 1);
lean_dec(v_unused_3774_);
v_unused_3775_ = lean_ctor_get(v_impl_3689_, 0);
lean_dec(v_unused_3775_);
v___x_3706_ = v_impl_3689_;
v_isShared_3707_ = v_isSharedCheck_3770_;
goto v_resetjp_3705_;
}
else
{
lean_dec(v_impl_3689_);
v___x_3706_ = lean_box(0);
v_isShared_3707_ = v_isSharedCheck_3770_;
goto v_resetjp_3705_;
}
v_resetjp_3705_:
{
lean_object* v_size_3708_; lean_object* v_size_3709_; lean_object* v_k_3710_; lean_object* v_v_3711_; lean_object* v_l_3712_; lean_object* v_r_3713_; lean_object* v___x_3714_; lean_object* v___x_3715_; uint8_t v___x_3716_; 
v_size_3708_ = lean_ctor_get(v_l_3695_, 0);
v_size_3709_ = lean_ctor_get(v_r_3696_, 0);
v_k_3710_ = lean_ctor_get(v_r_3696_, 1);
v_v_3711_ = lean_ctor_get(v_r_3696_, 2);
v_l_3712_ = lean_ctor_get(v_r_3696_, 3);
v_r_3713_ = lean_ctor_get(v_r_3696_, 4);
v___x_3714_ = lean_unsigned_to_nat(2u);
v___x_3715_ = lean_nat_mul(v___x_3714_, v_size_3708_);
v___x_3716_ = lean_nat_dec_lt(v_size_3709_, v___x_3715_);
lean_dec(v___x_3715_);
if (v___x_3716_ == 0)
{
lean_object* v___x_3718_; uint8_t v_isShared_3719_; uint8_t v_isSharedCheck_3745_; 
lean_inc(v_r_3713_);
lean_inc(v_l_3712_);
lean_inc(v_v_3711_);
lean_inc(v_k_3710_);
v_isSharedCheck_3745_ = !lean_is_exclusive(v_r_3696_);
if (v_isSharedCheck_3745_ == 0)
{
lean_object* v_unused_3746_; lean_object* v_unused_3747_; lean_object* v_unused_3748_; lean_object* v_unused_3749_; lean_object* v_unused_3750_; 
v_unused_3746_ = lean_ctor_get(v_r_3696_, 4);
lean_dec(v_unused_3746_);
v_unused_3747_ = lean_ctor_get(v_r_3696_, 3);
lean_dec(v_unused_3747_);
v_unused_3748_ = lean_ctor_get(v_r_3696_, 2);
lean_dec(v_unused_3748_);
v_unused_3749_ = lean_ctor_get(v_r_3696_, 1);
lean_dec(v_unused_3749_);
v_unused_3750_ = lean_ctor_get(v_r_3696_, 0);
lean_dec(v_unused_3750_);
v___x_3718_ = v_r_3696_;
v_isShared_3719_ = v_isSharedCheck_3745_;
goto v_resetjp_3717_;
}
else
{
lean_dec(v_r_3696_);
v___x_3718_ = lean_box(0);
v_isShared_3719_ = v_isSharedCheck_3745_;
goto v_resetjp_3717_;
}
v_resetjp_3717_:
{
lean_object* v___x_3720_; lean_object* v___x_3721_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___x_3733_; lean_object* v___y_3735_; 
v___x_3720_ = lean_nat_add(v___x_3690_, v_size_3692_);
lean_dec(v_size_3692_);
v___x_3721_ = lean_nat_add(v___x_3720_, v_size_3691_);
lean_dec(v___x_3720_);
v___x_3733_ = lean_nat_add(v___x_3690_, v_size_3708_);
if (!lean_is_scalar(v_l_3712_))
{
lean_object* v_size_3743_; 
v_size_3743_ = lean_ctor_get(v_l_3712_, 0);
lean_inc(v_size_3743_);
v___y_3735_ = v_size_3743_;
goto v___jp_3734_;
}
else
{
lean_object* v___x_3744_; 
v___x_3744_ = lean_unsigned_to_nat(0u);
v___y_3735_ = v___x_3744_;
goto v___jp_3734_;
}
v___jp_3722_:
{
lean_object* v___x_3726_; lean_object* v___x_3728_; 
v___x_3726_ = lean_nat_add(v___y_3723_, v___y_3725_);
lean_dec(v___y_3725_);
lean_dec(v___y_3723_);
if (v_isShared_3719_ == 0)
{
lean_ctor_set(v___x_3718_, 4, v_r_3684_);
lean_ctor_set(v___x_3718_, 3, v_r_3713_);
lean_ctor_set(v___x_3718_, 2, v_v_3682_);
lean_ctor_set(v___x_3718_, 1, v_k_3681_);
lean_ctor_set(v___x_3718_, 0, v___x_3726_);
v___x_3728_ = v___x_3718_;
goto v_reusejp_3727_;
}
else
{
lean_object* v_reuseFailAlloc_3732_; 
v_reuseFailAlloc_3732_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3732_, 0, v___x_3726_);
lean_ctor_set(v_reuseFailAlloc_3732_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3732_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3732_, 3, v_r_3713_);
lean_ctor_set(v_reuseFailAlloc_3732_, 4, v_r_3684_);
v___x_3728_ = v_reuseFailAlloc_3732_;
goto v_reusejp_3727_;
}
v_reusejp_3727_:
{
lean_object* v___x_3730_; 
if (v_isShared_3707_ == 0)
{
lean_ctor_set(v___x_3706_, 4, v___x_3728_);
lean_ctor_set(v___x_3706_, 3, v___y_3724_);
lean_ctor_set(v___x_3706_, 2, v_v_3711_);
lean_ctor_set(v___x_3706_, 1, v_k_3710_);
lean_ctor_set(v___x_3706_, 0, v___x_3721_);
v___x_3730_ = v___x_3706_;
goto v_reusejp_3729_;
}
else
{
lean_object* v_reuseFailAlloc_3731_; 
v_reuseFailAlloc_3731_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3731_, 0, v___x_3721_);
lean_ctor_set(v_reuseFailAlloc_3731_, 1, v_k_3710_);
lean_ctor_set(v_reuseFailAlloc_3731_, 2, v_v_3711_);
lean_ctor_set(v_reuseFailAlloc_3731_, 3, v___y_3724_);
lean_ctor_set(v_reuseFailAlloc_3731_, 4, v___x_3728_);
v___x_3730_ = v_reuseFailAlloc_3731_;
goto v_reusejp_3729_;
}
v_reusejp_3729_:
{
return v___x_3730_;
}
}
}
v___jp_3734_:
{
lean_object* v___x_3736_; lean_object* v___x_3738_; 
v___x_3736_ = lean_nat_add(v___x_3733_, v___y_3735_);
lean_dec(v___y_3735_);
lean_dec(v___x_3733_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_l_3712_);
lean_ctor_set(v___x_3686_, 3, v_l_3695_);
lean_ctor_set(v___x_3686_, 2, v_v_3694_);
lean_ctor_set(v___x_3686_, 1, v_k_3693_);
lean_ctor_set(v___x_3686_, 0, v___x_3736_);
v___x_3738_ = v___x_3686_;
goto v_reusejp_3737_;
}
else
{
lean_object* v_reuseFailAlloc_3742_; 
v_reuseFailAlloc_3742_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3742_, 0, v___x_3736_);
lean_ctor_set(v_reuseFailAlloc_3742_, 1, v_k_3693_);
lean_ctor_set(v_reuseFailAlloc_3742_, 2, v_v_3694_);
lean_ctor_set(v_reuseFailAlloc_3742_, 3, v_l_3695_);
lean_ctor_set(v_reuseFailAlloc_3742_, 4, v_l_3712_);
v___x_3738_ = v_reuseFailAlloc_3742_;
goto v_reusejp_3737_;
}
v_reusejp_3737_:
{
lean_object* v___x_3739_; 
v___x_3739_ = lean_nat_add(v___x_3690_, v_size_3691_);
if (!lean_is_scalar(v_r_3713_))
{
lean_object* v_size_3740_; 
v_size_3740_ = lean_ctor_get(v_r_3713_, 0);
lean_inc(v_size_3740_);
v___y_3723_ = v___x_3739_;
v___y_3724_ = v___x_3738_;
v___y_3725_ = v_size_3740_;
goto v___jp_3722_;
}
else
{
lean_object* v___x_3741_; 
v___x_3741_ = lean_unsigned_to_nat(0u);
v___y_3723_ = v___x_3739_;
v___y_3724_ = v___x_3738_;
v___y_3725_ = v___x_3741_;
goto v___jp_3722_;
}
}
}
}
}
else
{
lean_object* v___x_3751_; lean_object* v___x_3752_; lean_object* v___x_3753_; lean_object* v___x_3754_; lean_object* v___x_3756_; 
lean_del_object(v___x_3686_);
v___x_3751_ = lean_nat_add(v___x_3690_, v_size_3692_);
lean_dec(v_size_3692_);
v___x_3752_ = lean_nat_add(v___x_3751_, v_size_3691_);
lean_dec(v___x_3751_);
v___x_3753_ = lean_nat_add(v___x_3690_, v_size_3691_);
v___x_3754_ = lean_nat_add(v___x_3753_, v_size_3709_);
lean_dec(v___x_3753_);
lean_inc_ref(v_r_3684_);
if (v_isShared_3707_ == 0)
{
lean_ctor_set(v___x_3706_, 4, v_r_3684_);
lean_ctor_set(v___x_3706_, 3, v_r_3696_);
lean_ctor_set(v___x_3706_, 2, v_v_3682_);
lean_ctor_set(v___x_3706_, 1, v_k_3681_);
lean_ctor_set(v___x_3706_, 0, v___x_3754_);
v___x_3756_ = v___x_3706_;
goto v_reusejp_3755_;
}
else
{
lean_object* v_reuseFailAlloc_3769_; 
v_reuseFailAlloc_3769_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3769_, 0, v___x_3754_);
lean_ctor_set(v_reuseFailAlloc_3769_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3769_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3769_, 3, v_r_3696_);
lean_ctor_set(v_reuseFailAlloc_3769_, 4, v_r_3684_);
v___x_3756_ = v_reuseFailAlloc_3769_;
goto v_reusejp_3755_;
}
v_reusejp_3755_:
{
lean_object* v___x_3758_; uint8_t v_isShared_3759_; uint8_t v_isSharedCheck_3763_; 
v_isSharedCheck_3763_ = !lean_is_exclusive(v_r_3684_);
if (v_isSharedCheck_3763_ == 0)
{
lean_object* v_unused_3764_; lean_object* v_unused_3765_; lean_object* v_unused_3766_; lean_object* v_unused_3767_; lean_object* v_unused_3768_; 
v_unused_3764_ = lean_ctor_get(v_r_3684_, 4);
lean_dec(v_unused_3764_);
v_unused_3765_ = lean_ctor_get(v_r_3684_, 3);
lean_dec(v_unused_3765_);
v_unused_3766_ = lean_ctor_get(v_r_3684_, 2);
lean_dec(v_unused_3766_);
v_unused_3767_ = lean_ctor_get(v_r_3684_, 1);
lean_dec(v_unused_3767_);
v_unused_3768_ = lean_ctor_get(v_r_3684_, 0);
lean_dec(v_unused_3768_);
v___x_3758_ = v_r_3684_;
v_isShared_3759_ = v_isSharedCheck_3763_;
goto v_resetjp_3757_;
}
else
{
lean_dec(v_r_3684_);
v___x_3758_ = lean_box(0);
v_isShared_3759_ = v_isSharedCheck_3763_;
goto v_resetjp_3757_;
}
v_resetjp_3757_:
{
lean_object* v___x_3761_; 
if (v_isShared_3759_ == 0)
{
lean_ctor_set(v___x_3758_, 4, v___x_3756_);
lean_ctor_set(v___x_3758_, 3, v_l_3695_);
lean_ctor_set(v___x_3758_, 2, v_v_3694_);
lean_ctor_set(v___x_3758_, 1, v_k_3693_);
lean_ctor_set(v___x_3758_, 0, v___x_3752_);
v___x_3761_ = v___x_3758_;
goto v_reusejp_3760_;
}
else
{
lean_object* v_reuseFailAlloc_3762_; 
v_reuseFailAlloc_3762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3762_, 0, v___x_3752_);
lean_ctor_set(v_reuseFailAlloc_3762_, 1, v_k_3693_);
lean_ctor_set(v_reuseFailAlloc_3762_, 2, v_v_3694_);
lean_ctor_set(v_reuseFailAlloc_3762_, 3, v_l_3695_);
lean_ctor_set(v_reuseFailAlloc_3762_, 4, v___x_3756_);
v___x_3761_ = v_reuseFailAlloc_3762_;
goto v_reusejp_3760_;
}
v_reusejp_3760_:
{
return v___x_3761_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3776_; 
v_l_3776_ = lean_ctor_get(v_impl_3689_, 3);
if (!lean_is_scalar(v_l_3776_))
{
lean_object* v_r_3777_; lean_object* v_k_3778_; lean_object* v_v_3779_; lean_object* v___x_3781_; uint8_t v_isShared_3782_; uint8_t v_isSharedCheck_3790_; 
lean_inc_ref(v_l_3776_);
v_r_3777_ = lean_ctor_get(v_impl_3689_, 4);
v_k_3778_ = lean_ctor_get(v_impl_3689_, 1);
v_v_3779_ = lean_ctor_get(v_impl_3689_, 2);
v_isSharedCheck_3790_ = !lean_is_exclusive(v_impl_3689_);
if (v_isSharedCheck_3790_ == 0)
{
lean_object* v_unused_3791_; lean_object* v_unused_3792_; 
v_unused_3791_ = lean_ctor_get(v_impl_3689_, 3);
lean_dec(v_unused_3791_);
v_unused_3792_ = lean_ctor_get(v_impl_3689_, 0);
lean_dec(v_unused_3792_);
v___x_3781_ = v_impl_3689_;
v_isShared_3782_ = v_isSharedCheck_3790_;
goto v_resetjp_3780_;
}
else
{
lean_inc(v_r_3777_);
lean_inc(v_v_3779_);
lean_inc(v_k_3778_);
lean_dec(v_impl_3689_);
v___x_3781_ = lean_box(0);
v_isShared_3782_ = v_isSharedCheck_3790_;
goto v_resetjp_3780_;
}
v_resetjp_3780_:
{
lean_object* v___x_3783_; lean_object* v___x_3785_; 
v___x_3783_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_3777_);
if (v_isShared_3782_ == 0)
{
lean_ctor_set(v___x_3781_, 3, v_r_3777_);
lean_ctor_set(v___x_3781_, 2, v_v_3682_);
lean_ctor_set(v___x_3781_, 1, v_k_3681_);
lean_ctor_set(v___x_3781_, 0, v___x_3690_);
v___x_3785_ = v___x_3781_;
goto v_reusejp_3784_;
}
else
{
lean_object* v_reuseFailAlloc_3789_; 
v_reuseFailAlloc_3789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3789_, 0, v___x_3690_);
lean_ctor_set(v_reuseFailAlloc_3789_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3789_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3789_, 3, v_r_3777_);
lean_ctor_set(v_reuseFailAlloc_3789_, 4, v_r_3777_);
v___x_3785_ = v_reuseFailAlloc_3789_;
goto v_reusejp_3784_;
}
v_reusejp_3784_:
{
lean_object* v___x_3787_; 
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v___x_3785_);
lean_ctor_set(v___x_3686_, 3, v_l_3776_);
lean_ctor_set(v___x_3686_, 2, v_v_3779_);
lean_ctor_set(v___x_3686_, 1, v_k_3778_);
lean_ctor_set(v___x_3686_, 0, v___x_3783_);
v___x_3787_ = v___x_3686_;
goto v_reusejp_3786_;
}
else
{
lean_object* v_reuseFailAlloc_3788_; 
v_reuseFailAlloc_3788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3788_, 0, v___x_3783_);
lean_ctor_set(v_reuseFailAlloc_3788_, 1, v_k_3778_);
lean_ctor_set(v_reuseFailAlloc_3788_, 2, v_v_3779_);
lean_ctor_set(v_reuseFailAlloc_3788_, 3, v_l_3776_);
lean_ctor_set(v_reuseFailAlloc_3788_, 4, v___x_3785_);
v___x_3787_ = v_reuseFailAlloc_3788_;
goto v_reusejp_3786_;
}
v_reusejp_3786_:
{
return v___x_3787_;
}
}
}
}
else
{
lean_object* v_r_3793_; 
v_r_3793_ = lean_ctor_get(v_impl_3689_, 4);
lean_inc(v_r_3793_);
if (!lean_is_scalar(v_r_3793_))
{
lean_object* v_k_3794_; lean_object* v_v_3795_; lean_object* v___x_3797_; uint8_t v_isShared_3798_; uint8_t v_isSharedCheck_3818_; 
lean_inc(v_l_3776_);
v_k_3794_ = lean_ctor_get(v_impl_3689_, 1);
v_v_3795_ = lean_ctor_get(v_impl_3689_, 2);
v_isSharedCheck_3818_ = !lean_is_exclusive(v_impl_3689_);
if (v_isSharedCheck_3818_ == 0)
{
lean_object* v_unused_3819_; lean_object* v_unused_3820_; lean_object* v_unused_3821_; 
v_unused_3819_ = lean_ctor_get(v_impl_3689_, 4);
lean_dec(v_unused_3819_);
v_unused_3820_ = lean_ctor_get(v_impl_3689_, 3);
lean_dec(v_unused_3820_);
v_unused_3821_ = lean_ctor_get(v_impl_3689_, 0);
lean_dec(v_unused_3821_);
v___x_3797_ = v_impl_3689_;
v_isShared_3798_ = v_isSharedCheck_3818_;
goto v_resetjp_3796_;
}
else
{
lean_inc(v_v_3795_);
lean_inc(v_k_3794_);
lean_dec(v_impl_3689_);
v___x_3797_ = lean_box(0);
v_isShared_3798_ = v_isSharedCheck_3818_;
goto v_resetjp_3796_;
}
v_resetjp_3796_:
{
lean_object* v_k_3799_; lean_object* v_v_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3814_; 
v_k_3799_ = lean_ctor_get(v_r_3793_, 1);
v_v_3800_ = lean_ctor_get(v_r_3793_, 2);
v_isSharedCheck_3814_ = !lean_is_exclusive(v_r_3793_);
if (v_isSharedCheck_3814_ == 0)
{
lean_object* v_unused_3815_; lean_object* v_unused_3816_; lean_object* v_unused_3817_; 
v_unused_3815_ = lean_ctor_get(v_r_3793_, 4);
lean_dec(v_unused_3815_);
v_unused_3816_ = lean_ctor_get(v_r_3793_, 3);
lean_dec(v_unused_3816_);
v_unused_3817_ = lean_ctor_get(v_r_3793_, 0);
lean_dec(v_unused_3817_);
v___x_3802_ = v_r_3793_;
v_isShared_3803_ = v_isSharedCheck_3814_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_v_3800_);
lean_inc(v_k_3799_);
lean_dec(v_r_3793_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3814_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3804_; lean_object* v___x_3806_; 
v___x_3804_ = lean_unsigned_to_nat(3u);
if (v_isShared_3803_ == 0)
{
lean_ctor_set(v___x_3802_, 4, v_l_3776_);
lean_ctor_set(v___x_3802_, 3, v_l_3776_);
lean_ctor_set(v___x_3802_, 2, v_v_3795_);
lean_ctor_set(v___x_3802_, 1, v_k_3794_);
lean_ctor_set(v___x_3802_, 0, v___x_3690_);
v___x_3806_ = v___x_3802_;
goto v_reusejp_3805_;
}
else
{
lean_object* v_reuseFailAlloc_3813_; 
v_reuseFailAlloc_3813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3813_, 0, v___x_3690_);
lean_ctor_set(v_reuseFailAlloc_3813_, 1, v_k_3794_);
lean_ctor_set(v_reuseFailAlloc_3813_, 2, v_v_3795_);
lean_ctor_set(v_reuseFailAlloc_3813_, 3, v_l_3776_);
lean_ctor_set(v_reuseFailAlloc_3813_, 4, v_l_3776_);
v___x_3806_ = v_reuseFailAlloc_3813_;
goto v_reusejp_3805_;
}
v_reusejp_3805_:
{
lean_object* v___x_3808_; 
if (v_isShared_3798_ == 0)
{
lean_ctor_set(v___x_3797_, 4, v_l_3776_);
lean_ctor_set(v___x_3797_, 2, v_v_3682_);
lean_ctor_set(v___x_3797_, 1, v_k_3681_);
lean_ctor_set(v___x_3797_, 0, v___x_3690_);
v___x_3808_ = v___x_3797_;
goto v_reusejp_3807_;
}
else
{
lean_object* v_reuseFailAlloc_3812_; 
v_reuseFailAlloc_3812_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3812_, 0, v___x_3690_);
lean_ctor_set(v_reuseFailAlloc_3812_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3812_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3812_, 3, v_l_3776_);
lean_ctor_set(v_reuseFailAlloc_3812_, 4, v_l_3776_);
v___x_3808_ = v_reuseFailAlloc_3812_;
goto v_reusejp_3807_;
}
v_reusejp_3807_:
{
lean_object* v___x_3810_; 
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v___x_3808_);
lean_ctor_set(v___x_3686_, 3, v___x_3806_);
lean_ctor_set(v___x_3686_, 2, v_v_3800_);
lean_ctor_set(v___x_3686_, 1, v_k_3799_);
lean_ctor_set(v___x_3686_, 0, v___x_3804_);
v___x_3810_ = v___x_3686_;
goto v_reusejp_3809_;
}
else
{
lean_object* v_reuseFailAlloc_3811_; 
v_reuseFailAlloc_3811_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3811_, 0, v___x_3804_);
lean_ctor_set(v_reuseFailAlloc_3811_, 1, v_k_3799_);
lean_ctor_set(v_reuseFailAlloc_3811_, 2, v_v_3800_);
lean_ctor_set(v_reuseFailAlloc_3811_, 3, v___x_3806_);
lean_ctor_set(v_reuseFailAlloc_3811_, 4, v___x_3808_);
v___x_3810_ = v_reuseFailAlloc_3811_;
goto v_reusejp_3809_;
}
v_reusejp_3809_:
{
return v___x_3810_;
}
}
}
}
}
}
else
{
lean_object* v___x_3822_; lean_object* v___x_3824_; 
v___x_3822_ = lean_unsigned_to_nat(2u);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_r_3793_);
lean_ctor_set(v___x_3686_, 3, v_impl_3689_);
lean_ctor_set(v___x_3686_, 0, v___x_3822_);
v___x_3824_ = v___x_3686_;
goto v_reusejp_3823_;
}
else
{
lean_object* v_reuseFailAlloc_3825_; 
v_reuseFailAlloc_3825_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3825_, 0, v___x_3822_);
lean_ctor_set(v_reuseFailAlloc_3825_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3825_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3825_, 3, v_impl_3689_);
lean_ctor_set(v_reuseFailAlloc_3825_, 4, v_r_3793_);
v___x_3824_ = v_reuseFailAlloc_3825_;
goto v_reusejp_3823_;
}
v_reusejp_3823_:
{
return v___x_3824_;
}
}
}
}
}
case 1:
{
lean_object* v___x_3827_; 
lean_dec(v_v_3682_);
lean_dec(v_k_3681_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 2, v_v_3678_);
lean_ctor_set(v___x_3686_, 1, v_k_3677_);
v___x_3827_ = v___x_3686_;
goto v_reusejp_3826_;
}
else
{
lean_object* v_reuseFailAlloc_3828_; 
v_reuseFailAlloc_3828_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3828_, 0, v_size_3680_);
lean_ctor_set(v_reuseFailAlloc_3828_, 1, v_k_3677_);
lean_ctor_set(v_reuseFailAlloc_3828_, 2, v_v_3678_);
lean_ctor_set(v_reuseFailAlloc_3828_, 3, v_l_3683_);
lean_ctor_set(v_reuseFailAlloc_3828_, 4, v_r_3684_);
v___x_3827_ = v_reuseFailAlloc_3828_;
goto v_reusejp_3826_;
}
v_reusejp_3826_:
{
return v___x_3827_;
}
}
case 2:
{
lean_object* v_impl_3829_; lean_object* v___x_3830_; 
lean_dec(v_size_3680_);
v_impl_3829_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v_k_3677_, v_v_3678_, v_r_3684_);
v___x_3830_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_3683_))
{
lean_object* v_size_3831_; lean_object* v_size_3832_; lean_object* v_k_3833_; lean_object* v_v_3834_; lean_object* v_l_3835_; lean_object* v_r_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; uint8_t v___x_3839_; 
v_size_3831_ = lean_ctor_get(v_l_3683_, 0);
v_size_3832_ = lean_ctor_get(v_impl_3829_, 0);
v_k_3833_ = lean_ctor_get(v_impl_3829_, 1);
v_v_3834_ = lean_ctor_get(v_impl_3829_, 2);
v_l_3835_ = lean_ctor_get(v_impl_3829_, 3);
lean_inc(v_l_3835_);
v_r_3836_ = lean_ctor_get(v_impl_3829_, 4);
v___x_3837_ = lean_unsigned_to_nat(3u);
v___x_3838_ = lean_nat_mul(v___x_3837_, v_size_3831_);
v___x_3839_ = lean_nat_dec_lt(v___x_3838_, v_size_3832_);
lean_dec(v___x_3838_);
if (v___x_3839_ == 0)
{
lean_object* v___x_3840_; lean_object* v___x_3841_; lean_object* v___x_3843_; 
lean_dec(v_l_3835_);
v___x_3840_ = lean_nat_add(v___x_3830_, v_size_3831_);
v___x_3841_ = lean_nat_add(v___x_3840_, v_size_3832_);
lean_dec(v___x_3840_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_impl_3829_);
lean_ctor_set(v___x_3686_, 0, v___x_3841_);
v___x_3843_ = v___x_3686_;
goto v_reusejp_3842_;
}
else
{
lean_object* v_reuseFailAlloc_3844_; 
v_reuseFailAlloc_3844_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3844_, 0, v___x_3841_);
lean_ctor_set(v_reuseFailAlloc_3844_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3844_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3844_, 3, v_l_3683_);
lean_ctor_set(v_reuseFailAlloc_3844_, 4, v_impl_3829_);
v___x_3843_ = v_reuseFailAlloc_3844_;
goto v_reusejp_3842_;
}
v_reusejp_3842_:
{
return v___x_3843_;
}
}
else
{
lean_object* v___x_3846_; uint8_t v_isShared_3847_; uint8_t v_isSharedCheck_3908_; 
lean_inc(v_r_3836_);
lean_inc(v_v_3834_);
lean_inc(v_k_3833_);
lean_inc(v_size_3832_);
v_isSharedCheck_3908_ = !lean_is_exclusive(v_impl_3829_);
if (v_isSharedCheck_3908_ == 0)
{
lean_object* v_unused_3909_; lean_object* v_unused_3910_; lean_object* v_unused_3911_; lean_object* v_unused_3912_; lean_object* v_unused_3913_; 
v_unused_3909_ = lean_ctor_get(v_impl_3829_, 4);
lean_dec(v_unused_3909_);
v_unused_3910_ = lean_ctor_get(v_impl_3829_, 3);
lean_dec(v_unused_3910_);
v_unused_3911_ = lean_ctor_get(v_impl_3829_, 2);
lean_dec(v_unused_3911_);
v_unused_3912_ = lean_ctor_get(v_impl_3829_, 1);
lean_dec(v_unused_3912_);
v_unused_3913_ = lean_ctor_get(v_impl_3829_, 0);
lean_dec(v_unused_3913_);
v___x_3846_ = v_impl_3829_;
v_isShared_3847_ = v_isSharedCheck_3908_;
goto v_resetjp_3845_;
}
else
{
lean_dec(v_impl_3829_);
v___x_3846_ = lean_box(0);
v_isShared_3847_ = v_isSharedCheck_3908_;
goto v_resetjp_3845_;
}
v_resetjp_3845_:
{
lean_object* v_size_3848_; lean_object* v_k_3849_; lean_object* v_v_3850_; lean_object* v_l_3851_; lean_object* v_r_3852_; lean_object* v_size_3853_; lean_object* v___x_3854_; lean_object* v___x_3855_; uint8_t v___x_3856_; 
v_size_3848_ = lean_ctor_get(v_l_3835_, 0);
v_k_3849_ = lean_ctor_get(v_l_3835_, 1);
v_v_3850_ = lean_ctor_get(v_l_3835_, 2);
v_l_3851_ = lean_ctor_get(v_l_3835_, 3);
v_r_3852_ = lean_ctor_get(v_l_3835_, 4);
v_size_3853_ = lean_ctor_get(v_r_3836_, 0);
v___x_3854_ = lean_unsigned_to_nat(2u);
v___x_3855_ = lean_nat_mul(v___x_3854_, v_size_3853_);
v___x_3856_ = lean_nat_dec_lt(v_size_3848_, v___x_3855_);
lean_dec(v___x_3855_);
if (v___x_3856_ == 0)
{
lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3884_; 
lean_inc(v_r_3852_);
lean_inc(v_l_3851_);
lean_inc(v_v_3850_);
lean_inc(v_k_3849_);
v_isSharedCheck_3884_ = !lean_is_exclusive(v_l_3835_);
if (v_isSharedCheck_3884_ == 0)
{
lean_object* v_unused_3885_; lean_object* v_unused_3886_; lean_object* v_unused_3887_; lean_object* v_unused_3888_; lean_object* v_unused_3889_; 
v_unused_3885_ = lean_ctor_get(v_l_3835_, 4);
lean_dec(v_unused_3885_);
v_unused_3886_ = lean_ctor_get(v_l_3835_, 3);
lean_dec(v_unused_3886_);
v_unused_3887_ = lean_ctor_get(v_l_3835_, 2);
lean_dec(v_unused_3887_);
v_unused_3888_ = lean_ctor_get(v_l_3835_, 1);
lean_dec(v_unused_3888_);
v_unused_3889_ = lean_ctor_get(v_l_3835_, 0);
lean_dec(v_unused_3889_);
v___x_3858_ = v_l_3835_;
v_isShared_3859_ = v_isSharedCheck_3884_;
goto v_resetjp_3857_;
}
else
{
lean_dec(v_l_3835_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3884_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3860_; lean_object* v___x_3861_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3874_; 
v___x_3860_ = lean_nat_add(v___x_3830_, v_size_3831_);
v___x_3861_ = lean_nat_add(v___x_3860_, v_size_3832_);
lean_dec(v_size_3832_);
if (!lean_is_scalar(v_l_3851_))
{
lean_object* v_size_3882_; 
v_size_3882_ = lean_ctor_get(v_l_3851_, 0);
lean_inc(v_size_3882_);
v___y_3874_ = v_size_3882_;
goto v___jp_3873_;
}
else
{
lean_object* v___x_3883_; 
v___x_3883_ = lean_unsigned_to_nat(0u);
v___y_3874_ = v___x_3883_;
goto v___jp_3873_;
}
v___jp_3862_:
{
lean_object* v___x_3866_; lean_object* v___x_3868_; 
v___x_3866_ = lean_nat_add(v___y_3864_, v___y_3865_);
lean_dec(v___y_3865_);
lean_dec(v___y_3864_);
if (v_isShared_3859_ == 0)
{
lean_ctor_set(v___x_3858_, 4, v_r_3836_);
lean_ctor_set(v___x_3858_, 3, v_r_3852_);
lean_ctor_set(v___x_3858_, 2, v_v_3834_);
lean_ctor_set(v___x_3858_, 1, v_k_3833_);
lean_ctor_set(v___x_3858_, 0, v___x_3866_);
v___x_3868_ = v___x_3858_;
goto v_reusejp_3867_;
}
else
{
lean_object* v_reuseFailAlloc_3872_; 
v_reuseFailAlloc_3872_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3872_, 0, v___x_3866_);
lean_ctor_set(v_reuseFailAlloc_3872_, 1, v_k_3833_);
lean_ctor_set(v_reuseFailAlloc_3872_, 2, v_v_3834_);
lean_ctor_set(v_reuseFailAlloc_3872_, 3, v_r_3852_);
lean_ctor_set(v_reuseFailAlloc_3872_, 4, v_r_3836_);
v___x_3868_ = v_reuseFailAlloc_3872_;
goto v_reusejp_3867_;
}
v_reusejp_3867_:
{
lean_object* v___x_3870_; 
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 4, v___x_3868_);
lean_ctor_set(v___x_3846_, 3, v___y_3863_);
lean_ctor_set(v___x_3846_, 2, v_v_3850_);
lean_ctor_set(v___x_3846_, 1, v_k_3849_);
lean_ctor_set(v___x_3846_, 0, v___x_3861_);
v___x_3870_ = v___x_3846_;
goto v_reusejp_3869_;
}
else
{
lean_object* v_reuseFailAlloc_3871_; 
v_reuseFailAlloc_3871_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3871_, 0, v___x_3861_);
lean_ctor_set(v_reuseFailAlloc_3871_, 1, v_k_3849_);
lean_ctor_set(v_reuseFailAlloc_3871_, 2, v_v_3850_);
lean_ctor_set(v_reuseFailAlloc_3871_, 3, v___y_3863_);
lean_ctor_set(v_reuseFailAlloc_3871_, 4, v___x_3868_);
v___x_3870_ = v_reuseFailAlloc_3871_;
goto v_reusejp_3869_;
}
v_reusejp_3869_:
{
return v___x_3870_;
}
}
}
v___jp_3873_:
{
lean_object* v___x_3875_; lean_object* v___x_3877_; 
v___x_3875_ = lean_nat_add(v___x_3860_, v___y_3874_);
lean_dec(v___y_3874_);
lean_dec(v___x_3860_);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_l_3851_);
lean_ctor_set(v___x_3686_, 0, v___x_3875_);
v___x_3877_ = v___x_3686_;
goto v_reusejp_3876_;
}
else
{
lean_object* v_reuseFailAlloc_3881_; 
v_reuseFailAlloc_3881_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3881_, 0, v___x_3875_);
lean_ctor_set(v_reuseFailAlloc_3881_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3881_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3881_, 3, v_l_3683_);
lean_ctor_set(v_reuseFailAlloc_3881_, 4, v_l_3851_);
v___x_3877_ = v_reuseFailAlloc_3881_;
goto v_reusejp_3876_;
}
v_reusejp_3876_:
{
lean_object* v___x_3878_; 
v___x_3878_ = lean_nat_add(v___x_3830_, v_size_3853_);
if (!lean_is_scalar(v_r_3852_))
{
lean_object* v_size_3879_; 
v_size_3879_ = lean_ctor_get(v_r_3852_, 0);
lean_inc(v_size_3879_);
v___y_3863_ = v___x_3877_;
v___y_3864_ = v___x_3878_;
v___y_3865_ = v_size_3879_;
goto v___jp_3862_;
}
else
{
lean_object* v___x_3880_; 
v___x_3880_ = lean_unsigned_to_nat(0u);
v___y_3863_ = v___x_3877_;
v___y_3864_ = v___x_3878_;
v___y_3865_ = v___x_3880_;
goto v___jp_3862_;
}
}
}
}
}
else
{
lean_object* v___x_3890_; lean_object* v___x_3891_; lean_object* v___x_3892_; lean_object* v___x_3894_; 
lean_del_object(v___x_3686_);
v___x_3890_ = lean_nat_add(v___x_3830_, v_size_3831_);
v___x_3891_ = lean_nat_add(v___x_3890_, v_size_3832_);
lean_dec(v_size_3832_);
v___x_3892_ = lean_nat_add(v___x_3890_, v_size_3848_);
lean_dec(v___x_3890_);
lean_inc_ref(v_l_3683_);
if (v_isShared_3847_ == 0)
{
lean_ctor_set(v___x_3846_, 4, v_l_3835_);
lean_ctor_set(v___x_3846_, 3, v_l_3683_);
lean_ctor_set(v___x_3846_, 2, v_v_3682_);
lean_ctor_set(v___x_3846_, 1, v_k_3681_);
lean_ctor_set(v___x_3846_, 0, v___x_3892_);
v___x_3894_ = v___x_3846_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3907_; 
v_reuseFailAlloc_3907_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3907_, 0, v___x_3892_);
lean_ctor_set(v_reuseFailAlloc_3907_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3907_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3907_, 3, v_l_3683_);
lean_ctor_set(v_reuseFailAlloc_3907_, 4, v_l_3835_);
v___x_3894_ = v_reuseFailAlloc_3907_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
lean_object* v___x_3896_; uint8_t v_isShared_3897_; uint8_t v_isSharedCheck_3901_; 
v_isSharedCheck_3901_ = !lean_is_exclusive(v_l_3683_);
if (v_isSharedCheck_3901_ == 0)
{
lean_object* v_unused_3902_; lean_object* v_unused_3903_; lean_object* v_unused_3904_; lean_object* v_unused_3905_; lean_object* v_unused_3906_; 
v_unused_3902_ = lean_ctor_get(v_l_3683_, 4);
lean_dec(v_unused_3902_);
v_unused_3903_ = lean_ctor_get(v_l_3683_, 3);
lean_dec(v_unused_3903_);
v_unused_3904_ = lean_ctor_get(v_l_3683_, 2);
lean_dec(v_unused_3904_);
v_unused_3905_ = lean_ctor_get(v_l_3683_, 1);
lean_dec(v_unused_3905_);
v_unused_3906_ = lean_ctor_get(v_l_3683_, 0);
lean_dec(v_unused_3906_);
v___x_3896_ = v_l_3683_;
v_isShared_3897_ = v_isSharedCheck_3901_;
goto v_resetjp_3895_;
}
else
{
lean_dec(v_l_3683_);
v___x_3896_ = lean_box(0);
v_isShared_3897_ = v_isSharedCheck_3901_;
goto v_resetjp_3895_;
}
v_resetjp_3895_:
{
lean_object* v___x_3899_; 
if (v_isShared_3897_ == 0)
{
lean_ctor_set(v___x_3896_, 4, v_r_3836_);
lean_ctor_set(v___x_3896_, 3, v___x_3894_);
lean_ctor_set(v___x_3896_, 2, v_v_3834_);
lean_ctor_set(v___x_3896_, 1, v_k_3833_);
lean_ctor_set(v___x_3896_, 0, v___x_3891_);
v___x_3899_ = v___x_3896_;
goto v_reusejp_3898_;
}
else
{
lean_object* v_reuseFailAlloc_3900_; 
v_reuseFailAlloc_3900_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3900_, 0, v___x_3891_);
lean_ctor_set(v_reuseFailAlloc_3900_, 1, v_k_3833_);
lean_ctor_set(v_reuseFailAlloc_3900_, 2, v_v_3834_);
lean_ctor_set(v_reuseFailAlloc_3900_, 3, v___x_3894_);
lean_ctor_set(v_reuseFailAlloc_3900_, 4, v_r_3836_);
v___x_3899_ = v_reuseFailAlloc_3900_;
goto v_reusejp_3898_;
}
v_reusejp_3898_:
{
return v___x_3899_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_3914_; 
v_l_3914_ = lean_ctor_get(v_impl_3829_, 3);
lean_inc(v_l_3914_);
if (!lean_is_scalar(v_l_3914_))
{
lean_object* v_r_3915_; lean_object* v_k_3916_; lean_object* v_v_3917_; lean_object* v___x_3919_; uint8_t v_isShared_3920_; uint8_t v_isSharedCheck_3940_; 
v_r_3915_ = lean_ctor_get(v_impl_3829_, 4);
v_k_3916_ = lean_ctor_get(v_impl_3829_, 1);
v_v_3917_ = lean_ctor_get(v_impl_3829_, 2);
v_isSharedCheck_3940_ = !lean_is_exclusive(v_impl_3829_);
if (v_isSharedCheck_3940_ == 0)
{
lean_object* v_unused_3941_; lean_object* v_unused_3942_; 
v_unused_3941_ = lean_ctor_get(v_impl_3829_, 3);
lean_dec(v_unused_3941_);
v_unused_3942_ = lean_ctor_get(v_impl_3829_, 0);
lean_dec(v_unused_3942_);
v___x_3919_ = v_impl_3829_;
v_isShared_3920_ = v_isSharedCheck_3940_;
goto v_resetjp_3918_;
}
else
{
lean_inc(v_r_3915_);
lean_inc(v_v_3917_);
lean_inc(v_k_3916_);
lean_dec(v_impl_3829_);
v___x_3919_ = lean_box(0);
v_isShared_3920_ = v_isSharedCheck_3940_;
goto v_resetjp_3918_;
}
v_resetjp_3918_:
{
lean_object* v_k_3921_; lean_object* v_v_3922_; lean_object* v___x_3924_; uint8_t v_isShared_3925_; uint8_t v_isSharedCheck_3936_; 
v_k_3921_ = lean_ctor_get(v_l_3914_, 1);
v_v_3922_ = lean_ctor_get(v_l_3914_, 2);
v_isSharedCheck_3936_ = !lean_is_exclusive(v_l_3914_);
if (v_isSharedCheck_3936_ == 0)
{
lean_object* v_unused_3937_; lean_object* v_unused_3938_; lean_object* v_unused_3939_; 
v_unused_3937_ = lean_ctor_get(v_l_3914_, 4);
lean_dec(v_unused_3937_);
v_unused_3938_ = lean_ctor_get(v_l_3914_, 3);
lean_dec(v_unused_3938_);
v_unused_3939_ = lean_ctor_get(v_l_3914_, 0);
lean_dec(v_unused_3939_);
v___x_3924_ = v_l_3914_;
v_isShared_3925_ = v_isSharedCheck_3936_;
goto v_resetjp_3923_;
}
else
{
lean_inc(v_v_3922_);
lean_inc(v_k_3921_);
lean_dec(v_l_3914_);
v___x_3924_ = lean_box(0);
v_isShared_3925_ = v_isSharedCheck_3936_;
goto v_resetjp_3923_;
}
v_resetjp_3923_:
{
lean_object* v___x_3926_; lean_object* v___x_3928_; 
v___x_3926_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_3915_, 2);
if (v_isShared_3925_ == 0)
{
lean_ctor_set(v___x_3924_, 4, v_r_3915_);
lean_ctor_set(v___x_3924_, 3, v_r_3915_);
lean_ctor_set(v___x_3924_, 2, v_v_3682_);
lean_ctor_set(v___x_3924_, 1, v_k_3681_);
lean_ctor_set(v___x_3924_, 0, v___x_3830_);
v___x_3928_ = v___x_3924_;
goto v_reusejp_3927_;
}
else
{
lean_object* v_reuseFailAlloc_3935_; 
v_reuseFailAlloc_3935_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3935_, 0, v___x_3830_);
lean_ctor_set(v_reuseFailAlloc_3935_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3935_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3935_, 3, v_r_3915_);
lean_ctor_set(v_reuseFailAlloc_3935_, 4, v_r_3915_);
v___x_3928_ = v_reuseFailAlloc_3935_;
goto v_reusejp_3927_;
}
v_reusejp_3927_:
{
lean_object* v___x_3930_; 
lean_inc(v_r_3915_);
if (v_isShared_3920_ == 0)
{
lean_ctor_set(v___x_3919_, 3, v_r_3915_);
lean_ctor_set(v___x_3919_, 0, v___x_3830_);
v___x_3930_ = v___x_3919_;
goto v_reusejp_3929_;
}
else
{
lean_object* v_reuseFailAlloc_3934_; 
v_reuseFailAlloc_3934_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3934_, 0, v___x_3830_);
lean_ctor_set(v_reuseFailAlloc_3934_, 1, v_k_3916_);
lean_ctor_set(v_reuseFailAlloc_3934_, 2, v_v_3917_);
lean_ctor_set(v_reuseFailAlloc_3934_, 3, v_r_3915_);
lean_ctor_set(v_reuseFailAlloc_3934_, 4, v_r_3915_);
v___x_3930_ = v_reuseFailAlloc_3934_;
goto v_reusejp_3929_;
}
v_reusejp_3929_:
{
lean_object* v___x_3932_; 
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v___x_3930_);
lean_ctor_set(v___x_3686_, 3, v___x_3928_);
lean_ctor_set(v___x_3686_, 2, v_v_3922_);
lean_ctor_set(v___x_3686_, 1, v_k_3921_);
lean_ctor_set(v___x_3686_, 0, v___x_3926_);
v___x_3932_ = v___x_3686_;
goto v_reusejp_3931_;
}
else
{
lean_object* v_reuseFailAlloc_3933_; 
v_reuseFailAlloc_3933_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3933_, 0, v___x_3926_);
lean_ctor_set(v_reuseFailAlloc_3933_, 1, v_k_3921_);
lean_ctor_set(v_reuseFailAlloc_3933_, 2, v_v_3922_);
lean_ctor_set(v_reuseFailAlloc_3933_, 3, v___x_3928_);
lean_ctor_set(v_reuseFailAlloc_3933_, 4, v___x_3930_);
v___x_3932_ = v_reuseFailAlloc_3933_;
goto v_reusejp_3931_;
}
v_reusejp_3931_:
{
return v___x_3932_;
}
}
}
}
}
}
else
{
lean_object* v_r_3943_; 
v_r_3943_ = lean_ctor_get(v_impl_3829_, 4);
lean_inc(v_r_3943_);
if (!lean_is_scalar(v_r_3943_))
{
lean_object* v_k_3944_; lean_object* v_v_3945_; lean_object* v___x_3947_; uint8_t v_isShared_3948_; uint8_t v_isSharedCheck_3956_; 
v_k_3944_ = lean_ctor_get(v_impl_3829_, 1);
v_v_3945_ = lean_ctor_get(v_impl_3829_, 2);
v_isSharedCheck_3956_ = !lean_is_exclusive(v_impl_3829_);
if (v_isSharedCheck_3956_ == 0)
{
lean_object* v_unused_3957_; lean_object* v_unused_3958_; lean_object* v_unused_3959_; 
v_unused_3957_ = lean_ctor_get(v_impl_3829_, 4);
lean_dec(v_unused_3957_);
v_unused_3958_ = lean_ctor_get(v_impl_3829_, 3);
lean_dec(v_unused_3958_);
v_unused_3959_ = lean_ctor_get(v_impl_3829_, 0);
lean_dec(v_unused_3959_);
v___x_3947_ = v_impl_3829_;
v_isShared_3948_ = v_isSharedCheck_3956_;
goto v_resetjp_3946_;
}
else
{
lean_inc(v_v_3945_);
lean_inc(v_k_3944_);
lean_dec(v_impl_3829_);
v___x_3947_ = lean_box(0);
v_isShared_3948_ = v_isSharedCheck_3956_;
goto v_resetjp_3946_;
}
v_resetjp_3946_:
{
lean_object* v___x_3949_; lean_object* v___x_3951_; 
v___x_3949_ = lean_unsigned_to_nat(3u);
if (v_isShared_3948_ == 0)
{
lean_ctor_set(v___x_3947_, 4, v_l_3914_);
lean_ctor_set(v___x_3947_, 2, v_v_3682_);
lean_ctor_set(v___x_3947_, 1, v_k_3681_);
lean_ctor_set(v___x_3947_, 0, v___x_3830_);
v___x_3951_ = v___x_3947_;
goto v_reusejp_3950_;
}
else
{
lean_object* v_reuseFailAlloc_3955_; 
v_reuseFailAlloc_3955_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3955_, 0, v___x_3830_);
lean_ctor_set(v_reuseFailAlloc_3955_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3955_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3955_, 3, v_l_3914_);
lean_ctor_set(v_reuseFailAlloc_3955_, 4, v_l_3914_);
v___x_3951_ = v_reuseFailAlloc_3955_;
goto v_reusejp_3950_;
}
v_reusejp_3950_:
{
lean_object* v___x_3953_; 
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_r_3943_);
lean_ctor_set(v___x_3686_, 3, v___x_3951_);
lean_ctor_set(v___x_3686_, 2, v_v_3945_);
lean_ctor_set(v___x_3686_, 1, v_k_3944_);
lean_ctor_set(v___x_3686_, 0, v___x_3949_);
v___x_3953_ = v___x_3686_;
goto v_reusejp_3952_;
}
else
{
lean_object* v_reuseFailAlloc_3954_; 
v_reuseFailAlloc_3954_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3954_, 0, v___x_3949_);
lean_ctor_set(v_reuseFailAlloc_3954_, 1, v_k_3944_);
lean_ctor_set(v_reuseFailAlloc_3954_, 2, v_v_3945_);
lean_ctor_set(v_reuseFailAlloc_3954_, 3, v___x_3951_);
lean_ctor_set(v_reuseFailAlloc_3954_, 4, v_r_3943_);
v___x_3953_ = v_reuseFailAlloc_3954_;
goto v_reusejp_3952_;
}
v_reusejp_3952_:
{
return v___x_3953_;
}
}
}
}
else
{
lean_object* v___x_3960_; lean_object* v___x_3962_; 
v___x_3960_ = lean_unsigned_to_nat(2u);
if (v_isShared_3687_ == 0)
{
lean_ctor_set(v___x_3686_, 4, v_impl_3829_);
lean_ctor_set(v___x_3686_, 3, v_r_3943_);
lean_ctor_set(v___x_3686_, 0, v___x_3960_);
v___x_3962_ = v___x_3686_;
goto v_reusejp_3961_;
}
else
{
lean_object* v_reuseFailAlloc_3963_; 
v_reuseFailAlloc_3963_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3963_, 0, v___x_3960_);
lean_ctor_set(v_reuseFailAlloc_3963_, 1, v_k_3681_);
lean_ctor_set(v_reuseFailAlloc_3963_, 2, v_v_3682_);
lean_ctor_set(v_reuseFailAlloc_3963_, 3, v_r_3943_);
lean_ctor_set(v_reuseFailAlloc_3963_, 4, v_impl_3829_);
v___x_3962_ = v_reuseFailAlloc_3963_;
goto v_reusejp_3961_;
}
v_reusejp_3961_:
{
return v___x_3962_;
}
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
}
else
{
lean_object* v___x_3965_; lean_object* v___x_3966_; 
v___x_3965_ = lean_unsigned_to_nat(1u);
v___x_3966_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_3966_, 0, v___x_3965_);
lean_ctor_set(v___x_3966_, 1, v_k_3677_);
lean_ctor_set(v___x_3966_, 2, v_v_3678_);
lean_ctor_set(v___x_3966_, 3, v_t_3679_);
lean_ctor_set(v___x_3966_, 4, v_t_3679_);
return v___x_3966_;
}
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; lean_object* v___x_3970_; 
v___x_3967_ = lean_box(1);
v___x_3968_ = l_Lake_LeanLib_defaultFacetConfig;
v___x_3969_ = l_Lake_LeanLib_defaultFacet;
v___x_3970_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3969_, v___x_3968_, v___x_3967_);
return v___x_3970_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__1(void){
_start:
{
lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; 
v___x_3971_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__0, &l_Lake_LeanLib_initFacetConfigs___closed__0_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__0);
v___x_3972_ = ((lean_object*)(l___private_Lake_Build_Library_0__Lake_LeanLib_modulesFacetConfig));
v___x_3973_ = l_Lake_LeanLib_modulesFacet;
v___x_3974_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3973_, v___x_3972_, v___x_3971_);
return v___x_3974_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__2(void){
_start:
{
lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; 
v___x_3975_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__1, &l_Lake_LeanLib_initFacetConfigs___closed__1_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__1);
v___x_3976_ = l_Lake_LeanLib_elabArtsFacetConfig;
v___x_3977_ = l_Lake_LeanLib_elabArtsFacet;
v___x_3978_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3977_, v___x_3976_, v___x_3975_);
return v___x_3978_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__3(void){
_start:
{
lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___x_3982_; 
v___x_3979_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__2, &l_Lake_LeanLib_initFacetConfigs___closed__2_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__2);
v___x_3980_ = l_Lake_LeanLib_irArtsFacetConfig;
v___x_3981_ = l_Lake_LeanLib_irArtsFacet;
v___x_3982_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3981_, v___x_3980_, v___x_3979_);
return v___x_3982_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__4(void){
_start:
{
lean_object* v___x_3983_; lean_object* v___x_3984_; lean_object* v___x_3985_; lean_object* v___x_3986_; 
v___x_3983_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__3, &l_Lake_LeanLib_initFacetConfigs___closed__3_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__3);
v___x_3984_ = l_Lake_LeanLib_leanArtsFacetConfig;
v___x_3985_ = l_Lake_LeanLib_leanArtsFacet;
v___x_3986_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3985_, v___x_3984_, v___x_3983_);
return v___x_3986_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__5(void){
_start:
{
lean_object* v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; 
v___x_3987_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__4, &l_Lake_LeanLib_initFacetConfigs___closed__4_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__4);
v___x_3988_ = l_Lake_LeanLib_staticFacetConfig;
v___x_3989_ = l_Lake_LeanLib_staticFacet;
v___x_3990_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3989_, v___x_3988_, v___x_3987_);
return v___x_3990_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__6(void){
_start:
{
lean_object* v___x_3991_; lean_object* v___x_3992_; lean_object* v___x_3993_; lean_object* v___x_3994_; 
v___x_3991_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__5, &l_Lake_LeanLib_initFacetConfigs___closed__5_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__5);
v___x_3992_ = l_Lake_LeanLib_staticExportFacetConfig;
v___x_3993_ = l_Lake_LeanLib_staticExportFacet;
v___x_3994_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3993_, v___x_3992_, v___x_3991_);
return v___x_3994_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__7(void){
_start:
{
lean_object* v___x_3995_; lean_object* v___x_3996_; lean_object* v___x_3997_; lean_object* v___x_3998_; 
v___x_3995_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__6, &l_Lake_LeanLib_initFacetConfigs___closed__6_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__6);
v___x_3996_ = l_Lake_LeanLib_sharedFacetConfig;
v___x_3997_ = l_Lake_LeanLib_sharedFacet;
v___x_3998_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_3997_, v___x_3996_, v___x_3995_);
return v___x_3998_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs___closed__8(void){
_start:
{
lean_object* v___x_3999_; lean_object* v___x_4000_; lean_object* v___x_4001_; lean_object* v___x_4002_; 
v___x_3999_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__7, &l_Lake_LeanLib_initFacetConfigs___closed__7_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__7);
v___x_4000_ = l_Lake_LeanLib_extraDepFacetConfig;
v___x_4001_ = l_Lake_LeanLib_extraDepFacet;
v___x_4002_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v___x_4001_, v___x_4000_, v___x_3999_);
return v___x_4002_;
}
}
static lean_object* _init_l_Lake_LeanLib_initFacetConfigs(void){
_start:
{
lean_object* v___x_4003_; 
v___x_4003_ = lean_obj_once(&l_Lake_LeanLib_initFacetConfigs___closed__8, &l_Lake_LeanLib_initFacetConfigs___closed__8_once, _init_l_Lake_LeanLib_initFacetConfigs___closed__8);
return v___x_4003_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0(lean_object* v_00_u03b2_4004_, lean_object* v_k_4005_, lean_object* v_v_4006_, lean_object* v_t_4007_, lean_object* v_hl_4008_){
_start:
{
lean_object* v___x_4009_; 
v___x_4009_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_LeanLib_initFacetConfigs_spec__0___redArg(v_k_4005_, v_v_4006_, v_t_4007_);
return v___x_4009_;
}
}
static lean_object* _init_l_Lake_initLibraryFacetConfigs(void){
_start:
{
lean_object* v___x_4010_; 
v___x_4010_ = l_Lake_LeanLib_initFacetConfigs;
return v___x_4010_;
}
}
lean_object* runtime_initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Common(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Targets(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Target_Fetch(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Proc(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Library(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Targets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Target_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_LeanLib_elabArtsFacetConfig = _init_l_Lake_LeanLib_elabArtsFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_elabArtsFacetConfig);
l_Lake_LeanLib_irArtsFacetConfig = _init_l_Lake_LeanLib_irArtsFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_irArtsFacetConfig);
l_Lake_LeanLib_leanArtsFacetConfig = _init_l_Lake_LeanLib_leanArtsFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_leanArtsFacetConfig);
l_Lake_LeanLib_staticFacetConfig = _init_l_Lake_LeanLib_staticFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_staticFacetConfig);
l_Lake_LeanLib_staticExportFacetConfig = _init_l_Lake_LeanLib_staticExportFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_staticExportFacetConfig);
l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5 = _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5();
lean_mark_persistent(l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5);
l_Lake_LeanLib_sharedFacetConfig = _init_l_Lake_LeanLib_sharedFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_sharedFacetConfig);
l_Lake_LeanLib_extraDepFacetConfig = _init_l_Lake_LeanLib_extraDepFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_extraDepFacetConfig);
l_Lake_LeanLib_defaultFacetConfig = _init_l_Lake_LeanLib_defaultFacetConfig();
lean_mark_persistent(l_Lake_LeanLib_defaultFacetConfig);
l_Lake_LeanLib_initFacetConfigs = _init_l_Lake_LeanLib_initFacetConfigs();
lean_mark_persistent(l_Lake_LeanLib_initFacetConfigs);
l_Lake_initLibraryFacetConfigs = _init_l_Lake_initLibraryFacetConfigs();
lean_mark_persistent(l_Lake_initLibraryFacetConfigs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Library(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* initialize_Lake_Build_Common(uint8_t builtin);
lean_object* initialize_Lake_Build_Targets(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* initialize_Lake_Build_Target_Fetch(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
lean_object* initialize_Lake_Util_Proc(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Library(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Common(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Targets(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Register(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Target_Fetch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Proc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Library(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Library(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Library(builtin);
}
#ifdef __cplusplus
}
#endif
