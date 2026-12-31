// Lean compiler output
// Module: Lake.Build.Package
// Imports: public import Lake.Config.FacetConfig public import Lake.Build.Job.Monad public import Lake.Build.Infos import Lake.Util.Git import Lake.Util.Url import Lake.Build.Common import Lake.Build.Targets import Lake.Build.Job.Register import Lake.Reservoir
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
lean_object* l_Lean_instToJsonBool___lam__0___boxed(lean_object*);
lean_object* l_instToStringBool___lam__0___boxed(lean_object*);
lean_object* l_Lake_formatQuery___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
extern lean_object* l_Lake_Package_optReservoirBarrelFacet;
lean_object* l_Lake_Name_eraseHead(lean_object*);
extern lean_object* l_Lake_Package_optArtifactCacheFacet;
extern lean_object* l_Lake_Package_optGitHubReleaseFacet;
extern lean_object* l_Lake_instDataKindUnit;
extern lean_object* l_Lake_Package_optBuildCacheFacet;
extern lean_object* l_Lake_Package_keyword;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_BuildTrace_nil(lean_object*);
lean_object* lean_task_pure(lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_System_FilePath_normalize(lean_object*);
lean_object* l_Lake_joinRelative(lean_object*, lean_object*);
uint8_t l_System_FilePath_pathExists(lean_object*);
lean_object* l_Lake_Job_mapM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Job_add___redArg(lean_object*, lean_object*);
lean_object* l_Lake_ensureJob___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lake_Job_toOpaque___redArg(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lake_Job_renew___redArg(lean_object*);
uint8_t l_Lake_JobAction_merge(uint8_t, uint8_t);
lean_object* l_Lake_GitRepo_resolveRevision_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Name_toString(lean_object*, uint8_t);
lean_object* l_Lake_Reservoir_pkgApiUrl(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_uriEncode(lean_object*, lean_object*);
extern lean_object* l_Lake_defaultLakeDir;
lean_object* l_Lake_untar(lean_object*, lean_object*, uint8_t, lean_object*);
extern uint64_t l_Lake_Hash_nil;
uint64_t lean_string_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* l_System_FilePath_addExtension(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Lake_readTraceFile(lean_object*, lean_object*);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_io_metadata(lean_object*);
uint8_t l_IO_FS_instOrdSystemTime_ord(lean_object*, lean_object*);
lean_object* l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lake_removeFileIfExists(lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lake_download(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lake_BuildMetadata_writeFile(lean_object*, lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* l_Lake_Job_async___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Json_compress(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
extern lean_object* l_Lake_Package_transDepsFacet;
lean_object* l_Lake_Job_await___redArg(lean_object*, lean_object*);
lean_object* l_String_Slice_Pos_prevn(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
extern lean_object* l_Lake_Package_depsFacet;
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lake_Package_findTargetDecl_x3f(lean_object*, lean_object*);
extern lean_object* l_Lake_LeanExe_keyword;
lean_object* l_Lake_LeanExeConfig_toLeanLibConfig___redArg(lean_object*);
extern lean_object* l_Lake_Module_transImportsFacet;
extern lean_object* l_Lake_Module_keyword;
lean_object* l_Lean_Name_mkStr1(lean_object*);
extern lean_object* l_Lake_LeanLib_modulesFacet;
extern lean_object* l_Lake_Package_defaultModulesFacet;
lean_object* l_Lake_Package_fetchTargetJob(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Job_mix___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_Package_extraDepFacet;
extern lean_object* l_Lake_instDataKindBool;
extern lean_object* l_Lake_Package_buildCacheFacet;
lean_object* l_Lake_Package_cacheScope(lean_object*);
struct lean_results_1 l_Lake_Cache_writeMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lake_Internal_packageHasChanges(lean_object*);
lean_object* l_Lake_GitRepo_getHeadRevisions(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lake_Internal_noOutputs(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lake_CacheService_downloadRevisionOutputs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
uint8_t l_Lake_GitRepo_hasNoDiff(lean_object*);
lean_object* l___private_Lake_Config_Package_0__Lake_Package_reservoirScope(lean_object*);
lean_object* l_Lake_Internal_packageNotReservoir(lean_object*);
extern lean_object* l_Lake_CacheToolchain_none;
extern lean_object* l_Lake_CachePlatform_system;
extern lean_object* l_Lake_CachePlatform_none;
lean_object* l_Lake_Internal_packageServiceRequiresScope(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
extern lean_object* l_Lake_Package_artifactCacheFacet;
extern lean_object* l_Lake_Reservoir_lakeHeaders;
lean_object* l_Lake_Job_bindM___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_Job_async___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_JobM_runSpawnM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_FetchM_runJobM___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_instQueryJsonUnit___lam__0(lean_object*);
lean_object* l_Lake_instQueryTextUnit___lam__0(lean_object*);
lean_object* l_Lake_GitRepo_findTag_x3f(lean_object*, lean_object*);
extern lean_object* l_Lake_Git_defaultRemote;
lean_object* l_Lake_GitRepo_getFilteredRemoteUrl_x3f(lean_object*, lean_object*);
extern lean_object* l_Lake_Package_reservoirBarrelFacet;
extern lean_object* l_Lake_Package_gitHubReleaseFacet;
static const lean_array_object l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "<nil>"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__2_value;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__4;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__1(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "\n"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Package_depsFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_depsFacetConfig___closed__0 = (const lean_object*)&l_Lake_Package_depsFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_Package_depsFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_depsFacetConfig___closed__1 = (const lean_object*)&l_Lake_Package_depsFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_Package_depsFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_depsFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_Package_depsFacetConfig;
static lean_once_cell_t l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__0;
static lean_once_cell_t l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__1;
static const lean_array_object l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__2 = (const lean_object*)&l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__2_value;
static lean_once_cell_t l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__3;
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2;
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "lean_lib"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__1_value),LEAN_SCALAR_PTR_LITERAL(99, 123, 8, 14, 20, 41, 164, 170)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__2_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed__const__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Package_defaultModulesFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_defaultModulesFacetConfig___closed__0 = (const lean_object*)&l_Lake_Package_defaultModulesFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_Package_defaultModulesFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_defaultModulesFacetConfig___closed__1 = (const lean_object*)&l_Lake_Package_defaultModulesFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_Package_defaultModulesFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_defaultModulesFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_Package_defaultModulesFacetConfig;
static const lean_closure_object l_Lake_Package_transDepsFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_transDepsFacetConfig___closed__0 = (const lean_object*)&l_Lake_Package_transDepsFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_Package_transDepsFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_transDepsFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_transDepsFacetConfig;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__0 = (const lean_object*)&l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__0_value;
static const lean_string_object l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__1 = (const lean_object*)&l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__1_value;
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0(uint8_t, uint8_t);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Package_optBuildCacheFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_optBuildCacheFacetConfig___closed__0 = (const lean_object*)&l_Lake_Package_optBuildCacheFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_Package_optBuildCacheFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_optBuildCacheFacetConfig___closed__1 = (const lean_object*)&l_Lake_Package_optBuildCacheFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_Package_optBuildCacheFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optBuildCacheFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_Package_optBuildCacheFacetConfig;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "leanprover"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "leanprover-community"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = " (run with '-v' for details)"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " (see '"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "' for details)"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "building from source; failed to fetch Reservoir build"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "building from source; failed to fetch artifact cache"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__1_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "building from source; failed to fetch GitHub release"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = ":extraDep"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "@"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig___lam__0___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lake_Package_extraDepFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_Package_extraDepFacetConfig___lam__0___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_extraDepFacetConfig___closed__0 = (const lean_object*)&l_Lake_Package_extraDepFacetConfig___closed__0_value;
static const lean_closure_object l_Lake_Package_extraDepFacetConfig___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___boxed, .m_arity = 8, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lake_Package_extraDepFacetConfig___closed__1 = (const lean_object*)&l_Lake_Package_extraDepFacetConfig___closed__1_value;
static lean_once_cell_t l_Lake_Package_extraDepFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_extraDepFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HEAD"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "/barrel\?rev="};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "&toolchain="};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__2_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 75, .m_capacity = 75, .m_length = 74, .m_data = "Lean toolchain not known; Reservoir only hosts builds for known toolchains"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__3_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__3_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__4 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__4_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "failed to resolve HEAD revision"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__5 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__5_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__6 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__6_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "package has no Reservoir scope"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__7 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__7_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__8 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__8_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_instToStringBool___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__0_value;
static const lean_closure_object l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_instToJsonBool___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__1_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__0_value),((lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__1_value)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__2_value;
static const lean_closure_object l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__2_value)} };
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 110, .m_capacity = 110, .m_length = 109, .m_data = "package has no associated cache service; if you are the maintainer, set `downloadCacheService` on the package"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__0_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__1_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 36, .m_capacity = 36, .m_length = 35, .m_data = "package's cache service not found `"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__2_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 64, .m_capacity = 64, .m_length = 63, .m_data = "`; check with the maintainer about how to configure the service"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__3 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__3_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__4 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__4_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_optArtifactCacheFacetConfig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optArtifactCacheFacetConfig___closed__0;
static lean_once_cell_t l_Lake_Package_optArtifactCacheFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optArtifactCacheFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "no release tag found for revision"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "/releases/download/"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__1_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__2_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = " '"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__3_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "'"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__4 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__4_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 76, .m_capacity = 76, .m_length = 75, .m_data = "release repository URL not known; the package may need to set 'releaseRepo'"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__5 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__5_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__5_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__6 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__6_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 46, .m_capacity = 46, .m_length = 45, .m_data = "target is out-of-date and needs to be rebuilt"};
static const lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__0 = (const lean_object*)&l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__0_value;
static const lean_ctor_object l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(3, 0, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__1 = (const lean_object*)&l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__1_value;
static const lean_string_object l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "nobuild"};
static const lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__2 = (const lean_object*)&l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__0_value;
static const lean_string_object l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "<hash>"};
static const lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__1_value;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2;
static lean_once_cell_t l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "failed to fetch "};
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instQueryTextUnit___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__0 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__0_value;
static const lean_closure_object l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_instQueryJsonUnit___lam__0, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__1 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__1_value;
static const lean_ctor_object l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__0_value),((lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__1_value)}};
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__2 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__2_value;
static const lean_closure_object l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*2, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lake_formatQuery___boxed, .m_arity = 4, .m_num_fixed = 2, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__2_value)} };
static const lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3 = (const lean_object*)&l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lake_Package_buildCacheFacetConfig___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 28, .m_capacity = 28, .m_length = 27, .m_data = "failed to fetch build cache"};
static const lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1___closed__0 = (const lean_object*)&l_Lake_Package_buildCacheFacetConfig___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_buildCacheFacetConfig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_buildCacheFacetConfig___closed__0;
static lean_once_cell_t l_Lake_Package_buildCacheFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_buildCacheFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig;
static const lean_string_object l_Lake_Package_artifactCacheFacetConfig___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "failed to fetch artifact cache"};
static const lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1___closed__0 = (const lean_object*)&l_Lake_Package_artifactCacheFacetConfig___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_artifactCacheFacetConfig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_artifactCacheFacetConfig___closed__0;
static lean_once_cell_t l_Lake_Package_artifactCacheFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_artifactCacheFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig;
static const lean_string_object l_Lake_Package_optBarrelFacetConfig___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "build.barrel"};
static const lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0___closed__0 = (const lean_object*)&l_Lake_Package_optBarrelFacetConfig___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_optBarrelFacetConfig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optBarrelFacetConfig___closed__0;
static lean_once_cell_t l_Lake_Package_optBarrelFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optBarrelFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig;
static const lean_string_object l_Lake_Package_barrelFacetConfig___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "failed to fetch Reservoir build"};
static const lean_object* l_Lake_Package_barrelFacetConfig___lam__1___closed__0 = (const lean_object*)&l_Lake_Package_barrelFacetConfig___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_barrelFacetConfig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_barrelFacetConfig___closed__0;
static lean_once_cell_t l_Lake_Package_barrelFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_barrelFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig;
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lake_Package_optGitHubReleaseFacetConfig___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___closed__0 = (const lean_object*)&l_Lake_Package_optGitHubReleaseFacetConfig___closed__0_value;
static lean_once_cell_t l_Lake_Package_optGitHubReleaseFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___closed__1;
static lean_once_cell_t l_Lake_Package_optGitHubReleaseFacetConfig___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___closed__2;
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig;
static const lean_string_object l_Lake_Package_gitHubReleaseFacetConfig___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "failed to fetch GitHub release"};
static const lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1___closed__0 = (const lean_object*)&l_Lake_Package_gitHubReleaseFacetConfig___lam__1___closed__0_value;
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_gitHubReleaseFacetConfig___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_gitHubReleaseFacetConfig___closed__0;
static lean_once_cell_t l_Lake_Package_gitHubReleaseFacetConfig___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_gitHubReleaseFacetConfig___closed__1;
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig;
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__0;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__1;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__2;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__3;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__4;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__5;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__6;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__7;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__8;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__9;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__10;
static lean_once_cell_t l_Lake_Package_initFacetConfigs___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lake_Package_initFacetConfigs___closed__11;
LEAN_EXPORT lean_object* l_Lake_Package_initFacetConfigs;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lake_initPackageFacetConfigs;
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; 
v___x_5_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__2));
v___x_6_ = l_Lake_BuildTrace_nil(v___x_5_);
return v___x_6_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__4(void){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; uint8_t v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_7_ = lean_unsigned_to_nat(0u);
v___x_8_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_9_ = 0;
v___x_10_ = 0;
v___x_11_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_12_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_12_, 0, v___x_11_);
lean_ctor_set(v___x_12_, 1, v___x_8_);
lean_ctor_set(v___x_12_, 2, v___x_7_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*3, v___x_10_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*3 + 1, v___x_9_);
lean_ctor_set_uint8(v___x_12_, sizeof(void*)*3 + 2, v___x_9_);
return v___x_12_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg(lean_object* v_self_13_, lean_object* v_a_14_){
_start:
{
lean_object* v_depPkgs_16_; lean_object* v___x_17_; lean_object* v___x_18_; uint8_t v___x_19_; lean_object* v___x_20_; lean_object* v___x_21_; lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v_depPkgs_16_ = lean_ctor_get(v_self_13_, 14);
v___x_17_ = lean_box(0);
v___x_18_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_19_ = 0;
v___x_20_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__4, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__4_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__4);
lean_inc_ref(v_depPkgs_16_);
v___x_21_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_21_, 0, v_depPkgs_16_);
lean_ctor_set(v___x_21_, 1, v___x_20_);
v___x_22_ = lean_task_pure(v___x_21_);
v___x_23_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_23_, 0, v___x_22_);
lean_ctor_set(v___x_23_, 1, v___x_17_);
lean_ctor_set(v___x_23_, 2, v___x_18_);
lean_ctor_set_uint8(v___x_23_, sizeof(void*)*3, v___x_19_);
v___x_24_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_24_, 0, v___x_23_);
lean_ctor_set(v___x_24_, 1, v_a_14_);
return v___x_24_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___boxed(lean_object* v_self_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
v_res_28_ = l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg(v_self_25_, v_a_26_);
lean_dec_ref(v_self_25_);
return v_res_28_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps(lean_object* v_self_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg(v_self_29_, v_a_35_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___boxed(lean_object* v_self_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_, lean_object* v_a_42_, lean_object* v_a_43_, lean_object* v_a_44_, lean_object* v_a_45_){
_start:
{
lean_object* v_res_46_; 
v_res_46_ = l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps(v_self_38_, v_a_39_, v_a_40_, v_a_41_, v_a_42_, v_a_43_, v_a_44_);
lean_dec_ref(v_a_43_);
lean_dec_ref(v_a_42_);
lean_dec(v_a_41_);
lean_dec(v_a_40_);
lean_dec_ref(v_a_39_);
lean_dec_ref(v_self_38_);
return v_res_46_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__1(size_t v_sz_47_, size_t v_i_48_, lean_object* v_bs_49_){
_start:
{
uint8_t v___x_50_; 
v___x_50_ = lean_usize_dec_lt(v_i_48_, v_sz_47_);
if (v___x_50_ == 0)
{
return v_bs_49_;
}
else
{
lean_object* v_v_51_; lean_object* v_keyName_52_; lean_object* v___x_53_; lean_object* v_bs_x27_54_; lean_object* v___x_55_; lean_object* v___x_56_; size_t v___x_57_; size_t v___x_58_; lean_object* v___x_59_; 
v_v_51_ = lean_array_uget_borrowed(v_bs_49_, v_i_48_);
v_keyName_52_ = lean_ctor_get(v_v_51_, 2);
lean_inc(v_keyName_52_);
v___x_53_ = lean_unsigned_to_nat(0u);
v_bs_x27_54_ = lean_array_uset(v_bs_49_, v_i_48_, v___x_53_);
v___x_55_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_keyName_52_, v___x_50_);
v___x_56_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
v___x_57_ = ((size_t)1ULL);
v___x_58_ = lean_usize_add(v_i_48_, v___x_57_);
v___x_59_ = lean_array_uset(v_bs_x27_54_, v_i_48_, v___x_56_);
v_i_48_ = v___x_58_;
v_bs_49_ = v___x_59_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__1___boxed(lean_object* v_sz_61_, lean_object* v_i_62_, lean_object* v_bs_63_){
_start:
{
size_t v_sz_boxed_64_; size_t v_i_boxed_65_; lean_object* v_res_66_; 
v_sz_boxed_64_ = lean_unbox_usize(v_sz_61_);
lean_dec(v_sz_61_);
v_i_boxed_65_ = lean_unbox_usize(v_i_62_);
lean_dec(v_i_62_);
v_res_66_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__1(v_sz_boxed_64_, v_i_boxed_65_, v_bs_63_);
return v_res_66_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0(lean_object* v_as_68_, size_t v_i_69_, size_t v_stop_70_, lean_object* v_b_71_){
_start:
{
uint8_t v___x_72_; 
v___x_72_ = lean_usize_dec_eq(v_i_69_, v_stop_70_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; lean_object* v_baseName_74_; lean_object* v___x_75_; lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; size_t v___x_79_; size_t v___x_80_; 
v___x_73_ = lean_array_uget_borrowed(v_as_68_, v_i_69_);
v_baseName_74_ = lean_ctor_get(v___x_73_, 1);
lean_inc(v_baseName_74_);
v___x_75_ = l_Lean_Name_toString(v_baseName_74_, v___x_72_);
v___x_76_ = lean_string_append(v_b_71_, v___x_75_);
lean_dec_ref(v___x_75_);
v___x_77_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___closed__0));
v___x_78_ = lean_string_append(v___x_76_, v___x_77_);
v___x_79_ = ((size_t)1ULL);
v___x_80_ = lean_usize_add(v_i_69_, v___x_79_);
v_i_69_ = v___x_80_;
v_b_71_ = v___x_78_;
goto _start;
}
else
{
return v_b_71_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___boxed(lean_object* v_as_82_, lean_object* v_i_83_, lean_object* v_stop_84_, lean_object* v_b_85_){
_start:
{
size_t v_i_boxed_86_; size_t v_stop_boxed_87_; lean_object* v_res_88_; 
v_i_boxed_86_ = lean_unbox_usize(v_i_83_);
lean_dec(v_i_83_);
v_stop_boxed_87_ = lean_unbox_usize(v_stop_84_);
lean_dec(v_stop_84_);
v_res_88_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0(v_as_82_, v_i_boxed_86_, v_stop_boxed_87_, v_b_85_);
lean_dec_ref(v_as_82_);
return v_res_88_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0(uint8_t v_fmt_89_, lean_object* v_a_90_){
_start:
{
lean_object* v___y_92_; 
if (v_fmt_89_ == 0)
{
lean_object* v___x_99_; lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; 
v___x_99_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_100_ = lean_unsigned_to_nat(0u);
v___x_101_ = lean_array_get_size(v_a_90_);
v___x_102_ = lean_nat_dec_lt(v___x_100_, v___x_101_);
if (v___x_102_ == 0)
{
lean_dec_ref(v_a_90_);
v___y_92_ = v___x_99_;
goto v___jp_91_;
}
else
{
size_t v___x_103_; size_t v___x_104_; lean_object* v___x_105_; 
v___x_103_ = ((size_t)0ULL);
v___x_104_ = lean_usize_of_nat(v___x_101_);
v___x_105_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0(v_a_90_, v___x_103_, v___x_104_, v___x_99_);
lean_dec_ref(v_a_90_);
v___y_92_ = v___x_105_;
goto v___jp_91_;
}
}
else
{
size_t v_sz_106_; size_t v___x_107_; lean_object* v___x_108_; lean_object* v___x_109_; lean_object* v___x_110_; 
v_sz_106_ = lean_array_size(v_a_90_);
v___x_107_ = ((size_t)0ULL);
v___x_108_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__1(v_sz_106_, v___x_107_, v_a_90_);
v___x_109_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_109_, 0, v___x_108_);
v___x_110_ = l_Lean_Json_compress(v___x_109_);
return v___x_110_;
}
v___jp_91_:
{
lean_object* v___x_93_; lean_object* v___x_94_; lean_object* v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; lean_object* v___x_98_; 
v___x_93_ = lean_unsigned_to_nat(1u);
v___x_94_ = lean_unsigned_to_nat(0u);
v___x_95_ = lean_string_utf8_byte_size(v___y_92_);
lean_inc_ref(v___y_92_);
v___x_96_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_96_, 0, v___y_92_);
lean_ctor_set(v___x_96_, 1, v___x_94_);
lean_ctor_set(v___x_96_, 2, v___x_95_);
v___x_97_ = l_String_Slice_Pos_prevn(v___x_96_, v___x_95_, v___x_93_);
lean_dec_ref_known(v___x_96_, 3);
v___x_98_ = lean_string_utf8_extract_fast(v___y_92_, v___x_94_, v___x_97_);
lean_dec(v___x_97_);
lean_dec_ref(v___y_92_);
return v___x_98_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0___boxed(lean_object* v_fmt_111_, lean_object* v_a_112_){
_start:
{
uint8_t v_fmt_boxed_113_; lean_object* v_res_114_; 
v_fmt_boxed_113_ = lean_unbox(v_fmt_111_);
v_res_114_ = l_Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0(v_fmt_boxed_113_, v_a_112_);
return v_res_114_;
}
}
static lean_object* _init_l_Lake_Package_depsFacetConfig___closed__2(void){
_start:
{
uint8_t v___x_117_; lean_object* v___f_118_; uint8_t v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; 
v___x_117_ = 1;
v___f_118_ = ((lean_object*)(l_Lake_Package_depsFacetConfig___closed__0));
v___x_119_ = 0;
v___x_120_ = lean_box(0);
v___x_121_ = ((lean_object*)(l_Lake_Package_depsFacetConfig___closed__1));
v___x_122_ = l_Lake_Package_keyword;
v___x_123_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___x_121_);
lean_ctor_set(v___x_123_, 2, v___x_120_);
lean_ctor_set(v___x_123_, 3, v___f_118_);
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*4, v___x_119_);
lean_ctor_set_uint8(v___x_123_, sizeof(void*)*4 + 1, v___x_117_);
return v___x_123_;
}
}
static lean_object* _init_l_Lake_Package_depsFacetConfig(void){
_start:
{
lean_object* v___x_124_; 
v___x_124_ = lean_obj_once(&l_Lake_Package_depsFacetConfig___closed__2, &l_Lake_Package_depsFacetConfig___closed__2_once, _init_l_Lake_Package_depsFacetConfig___closed__2);
return v___x_124_;
}
}
static lean_object* _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__0(void){
_start:
{
lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; 
v___x_125_ = lean_box(0);
v___x_126_ = lean_unsigned_to_nat(16u);
v___x_127_ = lean_mk_array(v___x_126_, v___x_125_);
return v___x_127_;
}
}
static lean_object* _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__1(void){
_start:
{
lean_object* v___x_128_; lean_object* v___x_129_; lean_object* v___x_130_; 
v___x_128_ = lean_obj_once(&l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__0, &l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__0_once, _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__0);
v___x_129_ = lean_unsigned_to_nat(0u);
v___x_130_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_130_, 0, v___x_129_);
lean_ctor_set(v___x_130_, 1, v___x_128_);
return v___x_130_;
}
}
static lean_object* _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__3(void){
_start:
{
lean_object* v___x_133_; lean_object* v___x_134_; lean_object* v___x_135_; 
v___x_133_ = ((lean_object*)(l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__2));
v___x_134_ = lean_obj_once(&l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__1, &l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__1_once, _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__1);
v___x_135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_135_, 0, v___x_134_);
lean_ctor_set(v___x_135_, 1, v___x_133_);
return v___x_135_;
}
}
static lean_object* _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2(void){
_start:
{
lean_object* v___x_136_; 
v___x_136_ = lean_obj_once(&l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__3, &l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__3_once, _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2___closed__3);
return v___x_136_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(lean_object* v_a_137_, lean_object* v_x_138_){
_start:
{
if (!lean_is_scalar(v_x_138_))
{
lean_object* v_key_140_; lean_object* v_tail_141_; lean_object* v_wsIdx_142_; lean_object* v_wsIdx_143_; uint8_t v___x_144_; 
v_key_140_ = lean_ctor_get(v_x_138_, 0);
v_tail_141_ = lean_ctor_get(v_x_138_, 2);
v_wsIdx_142_ = lean_ctor_get(v_key_140_, 0);
v_wsIdx_143_ = lean_ctor_get(v_a_137_, 0);
v___x_144_ = lean_nat_dec_eq(v_wsIdx_142_, v_wsIdx_143_);
if (v___x_144_ == 0)
{
v_x_138_ = v_tail_141_;
goto _start;
}
else
{
return v___x_144_;
}
}
else
{
uint8_t v___x_139_; 
v___x_139_ = 0;
return v___x_139_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_a_146_, lean_object* v_x_147_){
_start:
{
uint8_t v_res_148_; lean_object* v_r_149_; 
v_res_148_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(v_a_146_, v_x_147_);
lean_dec(v_x_147_);
lean_dec_ref(v_a_146_);
v_r_149_ = lean_box(v_res_148_);
return v_r_149_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(lean_object* v_m_150_, lean_object* v_a_151_){
_start:
{
lean_object* v_buckets_152_; lean_object* v_keyName_153_; lean_object* v___x_154_; uint64_t v___y_156_; 
v_buckets_152_ = lean_ctor_get(v_m_150_, 1);
v_keyName_153_ = lean_ctor_get(v_a_151_, 2);
v___x_154_ = lean_array_get_size(v_buckets_152_);
if (lean_obj_tag(v_keyName_153_) == 0)
{
uint64_t v___x_170_; 
v___x_170_ = 1723ULL;
v___y_156_ = v___x_170_;
goto v___jp_155_;
}
else
{
uint64_t v_hash_171_; 
v_hash_171_ = lean_ctor_get_uint64(v_keyName_153_, sizeof(void*)*2);
v___y_156_ = v_hash_171_;
goto v___jp_155_;
}
v___jp_155_:
{
uint64_t v___x_157_; uint64_t v___x_158_; uint64_t v_fold_159_; uint64_t v___x_160_; uint64_t v___x_161_; uint64_t v___x_162_; size_t v___x_163_; size_t v___x_164_; size_t v___x_165_; size_t v___x_166_; size_t v___x_167_; lean_object* v___x_168_; uint8_t v___x_169_; 
v___x_157_ = 32ULL;
v___x_158_ = lean_uint64_shift_right(v___y_156_, v___x_157_);
v_fold_159_ = lean_uint64_xor(v___y_156_, v___x_158_);
v___x_160_ = 16ULL;
v___x_161_ = lean_uint64_shift_right(v_fold_159_, v___x_160_);
v___x_162_ = lean_uint64_xor(v_fold_159_, v___x_161_);
v___x_163_ = lean_uint64_to_usize(v___x_162_);
v___x_164_ = lean_usize_of_nat(v___x_154_);
v___x_165_ = ((size_t)1ULL);
v___x_166_ = lean_usize_sub(v___x_164_, v___x_165_);
v___x_167_ = lean_usize_land(v___x_163_, v___x_166_);
v___x_168_ = lean_array_uget_borrowed(v_buckets_152_, v___x_167_);
v___x_169_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(v_a_151_, v___x_168_);
return v___x_169_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg___boxed(lean_object* v_m_172_, lean_object* v_a_173_){
_start:
{
uint8_t v_res_174_; lean_object* v_r_175_; 
v_res_174_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(v_m_172_, v_a_173_);
lean_dec_ref(v_a_173_);
lean_dec_ref(v_m_172_);
v_r_175_ = lean_box(v_res_174_);
return v_r_175_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8___redArg(lean_object* v_x_176_, lean_object* v_x_177_){
_start:
{
if (!lean_is_scalar(v_x_177_))
{
lean_object* v_key_178_; lean_object* v_value_179_; lean_object* v_tail_180_; lean_object* v___x_182_; uint8_t v_isShared_183_; uint8_t v_isSharedCheck_207_; 
v_key_178_ = lean_ctor_get(v_x_177_, 0);
v_value_179_ = lean_ctor_get(v_x_177_, 1);
v_tail_180_ = lean_ctor_get(v_x_177_, 2);
v_isSharedCheck_207_ = !lean_is_exclusive(v_x_177_);
if (v_isSharedCheck_207_ == 0)
{
v___x_182_ = v_x_177_;
v_isShared_183_ = v_isSharedCheck_207_;
goto v_resetjp_181_;
}
else
{
lean_inc(v_tail_180_);
lean_inc(v_value_179_);
lean_inc(v_key_178_);
lean_dec(v_x_177_);
v___x_182_ = lean_box(0);
v_isShared_183_ = v_isSharedCheck_207_;
goto v_resetjp_181_;
}
v_resetjp_181_:
{
lean_object* v_keyName_184_; lean_object* v___x_185_; uint64_t v___y_187_; 
v_keyName_184_ = lean_ctor_get(v_key_178_, 2);
v___x_185_ = lean_array_get_size(v_x_176_);
if (lean_obj_tag(v_keyName_184_) == 0)
{
uint64_t v___x_205_; 
v___x_205_ = 1723ULL;
v___y_187_ = v___x_205_;
goto v___jp_186_;
}
else
{
uint64_t v_hash_206_; 
v_hash_206_ = lean_ctor_get_uint64(v_keyName_184_, sizeof(void*)*2);
v___y_187_ = v_hash_206_;
goto v___jp_186_;
}
v___jp_186_:
{
uint64_t v___x_188_; uint64_t v___x_189_; uint64_t v_fold_190_; uint64_t v___x_191_; uint64_t v___x_192_; uint64_t v___x_193_; size_t v___x_194_; size_t v___x_195_; size_t v___x_196_; size_t v___x_197_; size_t v___x_198_; lean_object* v___x_199_; lean_object* v___x_201_; 
v___x_188_ = 32ULL;
v___x_189_ = lean_uint64_shift_right(v___y_187_, v___x_188_);
v_fold_190_ = lean_uint64_xor(v___y_187_, v___x_189_);
v___x_191_ = 16ULL;
v___x_192_ = lean_uint64_shift_right(v_fold_190_, v___x_191_);
v___x_193_ = lean_uint64_xor(v_fold_190_, v___x_192_);
v___x_194_ = lean_uint64_to_usize(v___x_193_);
v___x_195_ = lean_usize_of_nat(v___x_185_);
v___x_196_ = ((size_t)1ULL);
v___x_197_ = lean_usize_sub(v___x_195_, v___x_196_);
v___x_198_ = lean_usize_land(v___x_194_, v___x_197_);
v___x_199_ = lean_array_uget_borrowed(v_x_176_, v___x_198_);
lean_inc(v___x_199_);
if (v_isShared_183_ == 0)
{
lean_ctor_set(v___x_182_, 2, v___x_199_);
v___x_201_ = v___x_182_;
goto v_reusejp_200_;
}
else
{
lean_object* v_reuseFailAlloc_204_; 
v_reuseFailAlloc_204_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_204_, 0, v_key_178_);
lean_ctor_set(v_reuseFailAlloc_204_, 1, v_value_179_);
lean_ctor_set(v_reuseFailAlloc_204_, 2, v___x_199_);
v___x_201_ = v_reuseFailAlloc_204_;
goto v_reusejp_200_;
}
v_reusejp_200_:
{
lean_object* v___x_202_; 
v___x_202_ = lean_array_uset(v_x_176_, v___x_198_, v___x_201_);
v_x_176_ = v___x_202_;
v_x_177_ = v_tail_180_;
goto _start;
}
}
}
}
else
{
return v_x_176_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7___redArg(lean_object* v_i_208_, lean_object* v_source_209_, lean_object* v_target_210_){
_start:
{
lean_object* v___x_211_; uint8_t v___x_212_; 
v___x_211_ = lean_array_get_size(v_source_209_);
v___x_212_ = lean_nat_dec_lt(v_i_208_, v___x_211_);
if (v___x_212_ == 0)
{
lean_dec_ref(v_source_209_);
lean_dec(v_i_208_);
return v_target_210_;
}
else
{
lean_object* v_xs_213_; lean_object* v_es_214_; lean_object* v___x_215_; lean_object* v_source_216_; lean_object* v_target_217_; lean_object* v___x_218_; lean_object* v___x_219_; 
v_xs_213_ = lean_ensure_exclusive_array(v_source_209_);
v_es_214_ = lean_array_fget_borrowed(v_xs_213_, v_i_208_);
v___x_215_ = lean_box(0);
v_source_216_ = lean_array_fset_exclusive_no_dec(v_xs_213_, v_i_208_, v___x_215_);
v_target_217_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8___redArg(v_target_210_, v_es_214_);
v___x_218_ = lean_unsigned_to_nat(1u);
v___x_219_ = lean_nat_add(v_i_208_, v___x_218_);
lean_dec(v_i_208_);
v_i_208_ = v___x_219_;
v_source_209_ = v_source_216_;
v_target_210_ = v_target_217_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(lean_object* v_data_221_){
_start:
{
lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v_nbuckets_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; 
v___x_222_ = lean_array_get_size(v_data_221_);
v___x_223_ = lean_unsigned_to_nat(2u);
v_nbuckets_224_ = lean_nat_mul(v___x_222_, v___x_223_);
v___x_225_ = lean_unsigned_to_nat(0u);
v___x_226_ = lean_box(0);
v___x_227_ = lean_mk_array(v_nbuckets_224_, v___x_226_);
v___x_228_ = lean_array_propagate_mark(v_data_221_, v___x_227_);
v___x_229_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7___redArg(v___x_225_, v_data_221_, v___x_228_);
return v___x_229_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(lean_object* v_m_230_, lean_object* v_a_231_, lean_object* v_b_232_){
_start:
{
lean_object* v_size_233_; lean_object* v_buckets_234_; lean_object* v_keyName_235_; lean_object* v___x_236_; uint64_t v___y_238_; 
v_size_233_ = lean_ctor_get(v_m_230_, 0);
v_buckets_234_ = lean_ctor_get(v_m_230_, 1);
v_keyName_235_ = lean_ctor_get(v_a_231_, 2);
v___x_236_ = lean_array_get_size(v_buckets_234_);
if (lean_obj_tag(v_keyName_235_) == 0)
{
uint64_t v___x_275_; 
v___x_275_ = 1723ULL;
v___y_238_ = v___x_275_;
goto v___jp_237_;
}
else
{
uint64_t v_hash_276_; 
v_hash_276_ = lean_ctor_get_uint64(v_keyName_235_, sizeof(void*)*2);
v___y_238_ = v_hash_276_;
goto v___jp_237_;
}
v___jp_237_:
{
uint64_t v___x_239_; uint64_t v___x_240_; uint64_t v_fold_241_; uint64_t v___x_242_; uint64_t v___x_243_; uint64_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v___x_248_; size_t v___x_249_; lean_object* v_bkt_250_; uint8_t v___x_251_; 
v___x_239_ = 32ULL;
v___x_240_ = lean_uint64_shift_right(v___y_238_, v___x_239_);
v_fold_241_ = lean_uint64_xor(v___y_238_, v___x_240_);
v___x_242_ = 16ULL;
v___x_243_ = lean_uint64_shift_right(v_fold_241_, v___x_242_);
v___x_244_ = lean_uint64_xor(v_fold_241_, v___x_243_);
v___x_245_ = lean_uint64_to_usize(v___x_244_);
v___x_246_ = lean_usize_of_nat(v___x_236_);
v___x_247_ = ((size_t)1ULL);
v___x_248_ = lean_usize_sub(v___x_246_, v___x_247_);
v___x_249_ = lean_usize_land(v___x_245_, v___x_248_);
v_bkt_250_ = lean_array_uget_borrowed(v_buckets_234_, v___x_249_);
v___x_251_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(v_a_231_, v_bkt_250_);
if (v___x_251_ == 0)
{
lean_object* v___x_253_; uint8_t v_isShared_254_; uint8_t v_isSharedCheck_272_; 
lean_inc_ref(v_buckets_234_);
lean_inc(v_size_233_);
v_isSharedCheck_272_ = !lean_is_exclusive(v_m_230_);
if (v_isSharedCheck_272_ == 0)
{
lean_object* v_unused_273_; lean_object* v_unused_274_; 
v_unused_273_ = lean_ctor_get(v_m_230_, 1);
lean_dec(v_unused_273_);
v_unused_274_ = lean_ctor_get(v_m_230_, 0);
lean_dec(v_unused_274_);
v___x_253_ = v_m_230_;
v_isShared_254_ = v_isSharedCheck_272_;
goto v_resetjp_252_;
}
else
{
lean_dec(v_m_230_);
v___x_253_ = lean_box(0);
v_isShared_254_ = v_isSharedCheck_272_;
goto v_resetjp_252_;
}
v_resetjp_252_:
{
lean_object* v___x_255_; lean_object* v_size_x27_256_; lean_object* v___x_257_; lean_object* v_buckets_x27_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; uint8_t v___x_264_; 
v___x_255_ = lean_unsigned_to_nat(1u);
v_size_x27_256_ = lean_nat_add(v_size_233_, v___x_255_);
lean_dec(v_size_233_);
lean_inc(v_bkt_250_);
v___x_257_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_257_, 0, v_a_231_);
lean_ctor_set(v___x_257_, 1, v_b_232_);
lean_ctor_set(v___x_257_, 2, v_bkt_250_);
v_buckets_x27_258_ = lean_array_uset(v_buckets_234_, v___x_249_, v___x_257_);
v___x_259_ = lean_unsigned_to_nat(4u);
v___x_260_ = lean_nat_mul(v_size_x27_256_, v___x_259_);
v___x_261_ = lean_unsigned_to_nat(3u);
v___x_262_ = lean_nat_div(v___x_260_, v___x_261_);
lean_dec(v___x_260_);
v___x_263_ = lean_array_get_size(v_buckets_x27_258_);
v___x_264_ = lean_nat_dec_le(v___x_262_, v___x_263_);
lean_dec(v___x_262_);
if (v___x_264_ == 0)
{
lean_object* v_val_265_; lean_object* v___x_267_; 
v_val_265_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(v_buckets_x27_258_);
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 1, v_val_265_);
lean_ctor_set(v___x_253_, 0, v_size_x27_256_);
v___x_267_ = v___x_253_;
goto v_reusejp_266_;
}
else
{
lean_object* v_reuseFailAlloc_268_; 
v_reuseFailAlloc_268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_268_, 0, v_size_x27_256_);
lean_ctor_set(v_reuseFailAlloc_268_, 1, v_val_265_);
v___x_267_ = v_reuseFailAlloc_268_;
goto v_reusejp_266_;
}
v_reusejp_266_:
{
return v___x_267_;
}
}
else
{
lean_object* v___x_270_; 
if (v_isShared_254_ == 0)
{
lean_ctor_set(v___x_253_, 1, v_buckets_x27_258_);
lean_ctor_set(v___x_253_, 0, v_size_x27_256_);
v___x_270_ = v___x_253_;
goto v_reusejp_269_;
}
else
{
lean_object* v_reuseFailAlloc_271_; 
v_reuseFailAlloc_271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_271_, 0, v_size_x27_256_);
lean_ctor_set(v_reuseFailAlloc_271_, 1, v_buckets_x27_258_);
v___x_270_ = v_reuseFailAlloc_271_;
goto v_reusejp_269_;
}
v_reusejp_269_:
{
return v___x_270_;
}
}
}
}
else
{
lean_dec(v_b_232_);
lean_dec_ref(v_a_231_);
return v_m_230_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(lean_object* v_self_277_, lean_object* v_a_278_){
_start:
{
lean_object* v_toHashSet_279_; lean_object* v_toArray_280_; uint8_t v___x_281_; 
v_toHashSet_279_ = lean_ctor_get(v_self_277_, 0);
v_toArray_280_ = lean_ctor_get(v_self_277_, 1);
v___x_281_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(v_toHashSet_279_, v_a_278_);
if (v___x_281_ == 0)
{
lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_291_; 
lean_inc_ref(v_toArray_280_);
lean_inc_ref(v_toHashSet_279_);
v_isSharedCheck_291_ = !lean_is_exclusive(v_self_277_);
if (v_isSharedCheck_291_ == 0)
{
lean_object* v_unused_292_; lean_object* v_unused_293_; 
v_unused_292_ = lean_ctor_get(v_self_277_, 1);
lean_dec(v_unused_292_);
v_unused_293_ = lean_ctor_get(v_self_277_, 0);
lean_dec(v_unused_293_);
v___x_283_ = v_self_277_;
v_isShared_284_ = v_isSharedCheck_291_;
goto v_resetjp_282_;
}
else
{
lean_dec(v_self_277_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_291_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_289_; 
v___x_285_ = lean_box(0);
lean_inc_ref(v_a_278_);
v___x_286_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(v_toHashSet_279_, v_a_278_, v___x_285_);
v___x_287_ = lean_array_push(v_toArray_280_, v_a_278_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 1, v___x_287_);
lean_ctor_set(v___x_283_, 0, v___x_286_);
v___x_289_ = v___x_283_;
goto v_reusejp_288_;
}
else
{
lean_object* v_reuseFailAlloc_290_; 
v_reuseFailAlloc_290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_290_, 0, v___x_286_);
lean_ctor_set(v_reuseFailAlloc_290_, 1, v___x_287_);
v___x_289_ = v_reuseFailAlloc_290_;
goto v_reusejp_288_;
}
v_reusejp_288_:
{
return v___x_289_;
}
}
}
else
{
lean_dec_ref(v_a_278_);
return v_self_277_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(lean_object* v_as_294_, size_t v_i_295_, size_t v_stop_296_, lean_object* v_b_297_){
_start:
{
uint8_t v___x_298_; 
v___x_298_ = lean_usize_dec_eq(v_i_295_, v_stop_296_);
if (v___x_298_ == 0)
{
lean_object* v___x_299_; lean_object* v___x_300_; size_t v___x_301_; size_t v___x_302_; 
v___x_299_ = lean_array_uget_borrowed(v_as_294_, v_i_295_);
lean_inc(v___x_299_);
v___x_300_ = l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(v_b_297_, v___x_299_);
v___x_301_ = ((size_t)1ULL);
v___x_302_ = lean_usize_add(v_i_295_, v___x_301_);
v_i_295_ = v___x_302_;
v_b_297_ = v___x_300_;
goto _start;
}
else
{
return v_b_297_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1___boxed(lean_object* v_as_304_, lean_object* v_i_305_, lean_object* v_stop_306_, lean_object* v_b_307_){
_start:
{
size_t v_i_boxed_308_; size_t v_stop_boxed_309_; lean_object* v_res_310_; 
v_i_boxed_308_ = lean_unbox_usize(v_i_305_);
lean_dec(v_i_305_);
v_stop_boxed_309_ = lean_unbox_usize(v_stop_306_);
lean_dec(v_stop_306_);
v_res_310_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(v_as_304_, v_i_boxed_308_, v_stop_boxed_309_, v_b_307_);
lean_dec_ref(v_as_304_);
return v_res_310_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(lean_object* v_as_311_, size_t v_i_312_, size_t v_stop_313_, lean_object* v_b_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_, lean_object* v___y_320_){
_start:
{
uint8_t v___x_322_; 
v___x_322_ = lean_usize_dec_eq(v_i_312_, v_stop_313_);
if (v___x_322_ == 0)
{
lean_object* v___x_323_; lean_object* v_keyName_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; 
v___x_323_ = lean_array_uget_borrowed(v_as_311_, v_i_312_);
v_keyName_324_ = lean_ctor_get(v___x_323_, 2);
v___x_325_ = l_Lake_Package_transDepsFacet;
lean_inc(v_keyName_324_);
v___x_326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_326_, 0, v_keyName_324_);
v___x_327_ = l_Lake_Package_keyword;
lean_inc(v___x_323_);
v___x_328_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_328_, 0, v___x_326_);
lean_ctor_set(v___x_328_, 1, v___x_327_);
lean_ctor_set(v___x_328_, 2, v___x_323_);
lean_ctor_set(v___x_328_, 3, v___x_325_);
lean_inc_ref(v___y_315_);
lean_inc_ref(v___y_319_);
lean_inc_ref(v___y_318_);
lean_inc(v___y_317_);
lean_inc(v___y_316_);
v___x_329_ = lean_apply_7(v___y_315_, v___x_328_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, v___y_320_, lean_box(0));
if (lean_ptr_tag(v___x_329_) == 0)
{
lean_object* v_a_330_; lean_object* v_a_331_; lean_object* v___x_332_; 
v_a_330_ = lean_ctor_get(v___x_329_, 0);
lean_inc(v_a_330_);
v_a_331_ = lean_ctor_get(v___x_329_, 1);
lean_inc(v_a_331_);
lean_dec_ref_known(v___x_329_, 2);
v___x_332_ = l_Lake_Job_await___redArg(v_a_330_, v_a_331_);
if (lean_ptr_tag(v___x_332_) == 0)
{
lean_object* v_a_333_; lean_object* v_a_334_; lean_object* v___y_336_; lean_object* v___x_341_; lean_object* v___x_342_; uint8_t v___x_343_; 
v_a_333_ = lean_ctor_get(v___x_332_, 0);
lean_inc(v_a_333_);
v_a_334_ = lean_ctor_get(v___x_332_, 1);
lean_inc(v_a_334_);
lean_dec_ref_known(v___x_332_, 2);
v___x_341_ = lean_unsigned_to_nat(0u);
v___x_342_ = lean_array_get_size(v_a_333_);
v___x_343_ = lean_nat_dec_lt(v___x_341_, v___x_342_);
if (v___x_343_ == 0)
{
lean_dec(v_a_333_);
v___y_336_ = v_b_314_;
goto v___jp_335_;
}
else
{
size_t v___x_344_; size_t v___x_345_; lean_object* v___x_346_; 
v___x_344_ = ((size_t)0ULL);
v___x_345_ = lean_usize_of_nat(v___x_342_);
v___x_346_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(v_a_333_, v___x_344_, v___x_345_, v_b_314_);
lean_dec(v_a_333_);
v___y_336_ = v___x_346_;
goto v___jp_335_;
}
v___jp_335_:
{
lean_object* v___x_337_; size_t v___x_338_; size_t v___x_339_; 
lean_inc(v___x_323_);
v___x_337_ = l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(v___y_336_, v___x_323_);
v___x_338_ = ((size_t)1ULL);
v___x_339_ = lean_usize_add(v_i_312_, v___x_338_);
v_i_312_ = v___x_339_;
v_b_314_ = v___x_337_;
v___y_320_ = v_a_334_;
goto _start;
}
}
else
{
lean_object* v_a_347_; lean_object* v_a_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_355_; 
lean_dec_ref(v___y_315_);
lean_dec_ref(v_b_314_);
v_a_347_ = lean_ctor_get(v___x_332_, 0);
v_a_348_ = lean_ctor_get(v___x_332_, 1);
v_isSharedCheck_355_ = !lean_is_exclusive(v___x_332_);
if (v_isSharedCheck_355_ == 0)
{
v___x_350_ = v___x_332_;
v_isShared_351_ = v_isSharedCheck_355_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_a_348_);
lean_inc(v_a_347_);
lean_dec(v___x_332_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_355_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_353_; 
if (v_isShared_351_ == 0)
{
v___x_353_ = v___x_350_;
goto v_reusejp_352_;
}
else
{
lean_object* v_reuseFailAlloc_354_; 
v_reuseFailAlloc_354_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_354_, 0, v_a_347_);
lean_ctor_set(v_reuseFailAlloc_354_, 1, v_a_348_);
v___x_353_ = v_reuseFailAlloc_354_;
goto v_reusejp_352_;
}
v_reusejp_352_:
{
return v___x_353_;
}
}
}
}
else
{
lean_object* v_a_356_; lean_object* v_a_357_; lean_object* v___x_359_; uint8_t v_isShared_360_; uint8_t v_isSharedCheck_364_; 
lean_dec_ref(v___y_315_);
lean_dec_ref(v_b_314_);
v_a_356_ = lean_ctor_get(v___x_329_, 0);
v_a_357_ = lean_ctor_get(v___x_329_, 1);
v_isSharedCheck_364_ = !lean_is_exclusive(v___x_329_);
if (v_isSharedCheck_364_ == 0)
{
v___x_359_ = v___x_329_;
v_isShared_360_ = v_isSharedCheck_364_;
goto v_resetjp_358_;
}
else
{
lean_inc(v_a_357_);
lean_inc(v_a_356_);
lean_dec(v___x_329_);
v___x_359_ = lean_box(0);
v_isShared_360_ = v_isSharedCheck_364_;
goto v_resetjp_358_;
}
v_resetjp_358_:
{
lean_object* v___x_362_; 
if (v_isShared_360_ == 0)
{
v___x_362_ = v___x_359_;
goto v_reusejp_361_;
}
else
{
lean_object* v_reuseFailAlloc_363_; 
v_reuseFailAlloc_363_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_363_, 0, v_a_356_);
lean_ctor_set(v_reuseFailAlloc_363_, 1, v_a_357_);
v___x_362_ = v_reuseFailAlloc_363_;
goto v_reusejp_361_;
}
v_reusejp_361_:
{
return v___x_362_;
}
}
}
}
else
{
lean_object* v___x_365_; 
lean_dec_ref(v___y_315_);
v___x_365_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_365_, 0, v_b_314_);
lean_ctor_set(v___x_365_, 1, v___y_320_);
return v___x_365_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3___boxed(lean_object* v_as_366_, lean_object* v_i_367_, lean_object* v_stop_368_, lean_object* v_b_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_){
_start:
{
size_t v_i_boxed_377_; size_t v_stop_boxed_378_; lean_object* v_res_379_; 
v_i_boxed_377_ = lean_unbox_usize(v_i_367_);
lean_dec(v_i_367_);
v_stop_boxed_378_ = lean_unbox_usize(v_stop_368_);
lean_dec(v_stop_368_);
v_res_379_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(v_as_366_, v_i_boxed_377_, v_stop_boxed_378_, v_b_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_, v___y_375_);
lean_dec_ref(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v___y_372_);
lean_dec(v___y_371_);
lean_dec_ref(v_as_366_);
return v_res_379_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0(lean_object* v___x_380_, lean_object* v___x_381_, lean_object* v___x_382_, lean_object* v___x_383_, lean_object* v_depPkgs_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_){
_start:
{
lean_object* v_a_393_; lean_object* v_a_394_; uint8_t v___x_413_; 
v___x_413_ = lean_nat_dec_lt(v___x_380_, v___x_382_);
if (v___x_413_ == 0)
{
lean_dec_ref(v___y_385_);
v_a_393_ = v___x_383_;
v_a_394_ = v___y_390_;
goto v___jp_392_;
}
else
{
size_t v___x_414_; size_t v___x_415_; lean_object* v___x_416_; 
v___x_414_ = ((size_t)0ULL);
v___x_415_ = lean_usize_of_nat(v___x_382_);
v___x_416_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(v_depPkgs_384_, v___x_414_, v___x_415_, v___x_383_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
if (lean_ptr_tag(v___x_416_) == 0)
{
lean_object* v_a_417_; lean_object* v_a_418_; 
v_a_417_ = lean_ctor_get(v___x_416_, 0);
lean_inc(v_a_417_);
v_a_418_ = lean_ctor_get(v___x_416_, 1);
lean_inc(v_a_418_);
lean_dec_ref_known(v___x_416_, 2);
v_a_393_ = v_a_417_;
v_a_394_ = v_a_418_;
goto v___jp_392_;
}
else
{
lean_object* v_a_419_; lean_object* v_a_420_; lean_object* v___x_422_; uint8_t v_isShared_423_; uint8_t v_isSharedCheck_427_; 
lean_dec(v___x_381_);
lean_dec(v___x_380_);
v_a_419_ = lean_ctor_get(v___x_416_, 0);
v_a_420_ = lean_ctor_get(v___x_416_, 1);
v_isSharedCheck_427_ = !lean_is_exclusive(v___x_416_);
if (v_isSharedCheck_427_ == 0)
{
v___x_422_ = v___x_416_;
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
else
{
lean_inc(v_a_420_);
lean_inc(v_a_419_);
lean_dec(v___x_416_);
v___x_422_ = lean_box(0);
v_isShared_423_ = v_isSharedCheck_427_;
goto v_resetjp_421_;
}
v_resetjp_421_:
{
lean_object* v___x_425_; 
if (v_isShared_423_ == 0)
{
v___x_425_ = v___x_422_;
goto v_reusejp_424_;
}
else
{
lean_object* v_reuseFailAlloc_426_; 
v_reuseFailAlloc_426_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_426_, 0, v_a_419_);
lean_ctor_set(v_reuseFailAlloc_426_, 1, v_a_420_);
v___x_425_ = v_reuseFailAlloc_426_;
goto v_reusejp_424_;
}
v_reusejp_424_:
{
return v___x_425_;
}
}
}
}
v___jp_392_:
{
lean_object* v_toArray_395_; lean_object* v___x_397_; uint8_t v_isShared_398_; uint8_t v_isSharedCheck_411_; 
v_toArray_395_ = lean_ctor_get(v_a_393_, 1);
v_isSharedCheck_411_ = !lean_is_exclusive(v_a_393_);
if (v_isSharedCheck_411_ == 0)
{
lean_object* v_unused_412_; 
v_unused_412_ = lean_ctor_get(v_a_393_, 0);
lean_dec(v_unused_412_);
v___x_397_ = v_a_393_;
v_isShared_398_ = v_isSharedCheck_411_;
goto v_resetjp_396_;
}
else
{
lean_inc(v_toArray_395_);
lean_dec(v_a_393_);
v___x_397_ = lean_box(0);
v_isShared_398_ = v_isSharedCheck_411_;
goto v_resetjp_396_;
}
v_resetjp_396_:
{
lean_object* v___x_399_; lean_object* v___x_400_; uint8_t v___x_401_; uint8_t v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_399_ = lean_mk_empty_array_with_capacity(v___x_380_);
v___x_400_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_401_ = 0;
v___x_402_ = 0;
v___x_403_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_404_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_404_, 0, v___x_399_);
lean_ctor_set(v___x_404_, 1, v___x_403_);
lean_ctor_set(v___x_404_, 2, v___x_380_);
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*3, v___x_401_);
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*3 + 1, v___x_402_);
lean_ctor_set_uint8(v___x_404_, sizeof(void*)*3 + 2, v___x_402_);
if (v_isShared_398_ == 0)
{
lean_ctor_set(v___x_397_, 1, v___x_404_);
lean_ctor_set(v___x_397_, 0, v_toArray_395_);
v___x_406_ = v___x_397_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_410_; 
v_reuseFailAlloc_410_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_410_, 0, v_toArray_395_);
lean_ctor_set(v_reuseFailAlloc_410_, 1, v___x_404_);
v___x_406_ = v_reuseFailAlloc_410_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; 
v___x_407_ = lean_task_pure(v___x_406_);
v___x_408_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_408_, 0, v___x_407_);
lean_ctor_set(v___x_408_, 1, v___x_381_);
lean_ctor_set(v___x_408_, 2, v___x_400_);
lean_ctor_set_uint8(v___x_408_, sizeof(void*)*3, v___x_402_);
v___x_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_409_, 0, v___x_408_);
lean_ctor_set(v___x_409_, 1, v_a_394_);
return v___x_409_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0___boxed(lean_object* v___x_428_, lean_object* v___x_429_, lean_object* v___x_430_, lean_object* v___x_431_, lean_object* v_depPkgs_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_){
_start:
{
lean_object* v_res_440_; 
v_res_440_ = l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0(v___x_428_, v___x_429_, v___x_430_, v___x_431_, v_depPkgs_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_, v___y_438_);
lean_dec_ref(v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec(v___y_435_);
lean_dec(v___y_434_);
lean_dec_ref(v_depPkgs_432_);
lean_dec(v___x_430_);
return v_res_440_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps(lean_object* v_self_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_, lean_object* v_a_447_){
_start:
{
lean_object* v_depPkgs_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___f_454_; lean_object* v___x_455_; 
v_depPkgs_449_ = lean_ctor_get(v_self_441_, 14);
lean_inc_ref(v_depPkgs_449_);
lean_dec_ref(v_self_441_);
v___x_450_ = lean_box(0);
v___x_451_ = l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2;
v___x_452_ = lean_unsigned_to_nat(0u);
v___x_453_ = lean_array_get_size(v_depPkgs_449_);
v___f_454_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0___boxed), 12, 5);
lean_closure_set(v___f_454_, 0, v___x_452_);
lean_closure_set(v___f_454_, 1, v___x_450_);
lean_closure_set(v___f_454_, 2, v___x_453_);
lean_closure_set(v___f_454_, 3, v___x_451_);
lean_closure_set(v___f_454_, 4, v_depPkgs_449_);
v___x_455_ = l_Lake_ensureJob___redArg(v___x_450_, v___f_454_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_, v_a_447_);
return v___x_455_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___boxed(lean_object* v_self_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_){
_start:
{
lean_object* v_res_464_; 
v_res_464_ = l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps(v_self_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_);
lean_dec_ref(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec(v_a_458_);
return v_res_464_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0(lean_object* v_00_u03b2_465_, lean_object* v_m_466_, lean_object* v_a_467_){
_start:
{
uint8_t v___x_468_; 
v___x_468_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(v_m_466_, v_a_467_);
return v___x_468_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___boxed(lean_object* v_00_u03b2_469_, lean_object* v_m_470_, lean_object* v_a_471_){
_start:
{
uint8_t v_res_472_; lean_object* v_r_473_; 
v_res_472_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0(v_00_u03b2_469_, v_m_470_, v_a_471_);
lean_dec_ref(v_a_471_);
lean_dec_ref(v_m_470_);
v_r_473_ = lean_box(v_res_472_);
return v_r_473_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1(lean_object* v_00_u03b2_474_, lean_object* v_m_475_, lean_object* v_a_476_, lean_object* v_b_477_){
_start:
{
lean_object* v___x_478_; 
v___x_478_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(v_m_475_, v_a_476_, v_b_477_);
return v___x_478_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_479_, lean_object* v_a_480_, lean_object* v_x_481_){
_start:
{
uint8_t v___x_482_; 
v___x_482_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(v_a_480_, v_x_481_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_483_, lean_object* v_a_484_, lean_object* v_x_485_){
_start:
{
uint8_t v_res_486_; lean_object* v_r_487_; 
v_res_486_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2(v_00_u03b2_483_, v_a_484_, v_x_485_);
lean_dec(v_x_485_);
lean_dec_ref(v_a_484_);
v_r_487_ = lean_box(v_res_486_);
return v_r_487_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_488_, lean_object* v_data_489_){
_start:
{
lean_object* v___x_490_; 
v___x_490_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(v_data_489_);
return v___x_490_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7(lean_object* v_00_u03b2_491_, lean_object* v_i_492_, lean_object* v_source_493_, lean_object* v_target_494_){
_start:
{
lean_object* v___x_495_; 
v___x_495_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7___redArg(v_i_492_, v_source_493_, v_target_494_);
return v___x_495_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8(lean_object* v_00_u03b2_496_, lean_object* v_x_497_, lean_object* v_x_498_){
_start:
{
lean_object* v___x_499_; 
v___x_499_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8___redArg(v_x_497_, v_x_498_);
return v___x_499_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(lean_object* v_a_500_, lean_object* v_x_501_){
_start:
{
if (!lean_is_scalar(v_x_501_))
{
lean_object* v_key_503_; lean_object* v_tail_504_; lean_object* v_name_505_; lean_object* v_name_506_; uint8_t v___x_507_; 
v_key_503_ = lean_ctor_get(v_x_501_, 0);
v_tail_504_ = lean_ctor_get(v_x_501_, 2);
v_name_505_ = lean_ctor_get(v_key_503_, 1);
v_name_506_ = lean_ctor_get(v_a_500_, 1);
v___x_507_ = lean_name_eq(v_name_505_, v_name_506_);
if (v___x_507_ == 0)
{
v_x_501_ = v_tail_504_;
goto _start;
}
else
{
return v___x_507_;
}
}
else
{
uint8_t v___x_502_; 
v___x_502_ = 0;
return v___x_502_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg___boxed(lean_object* v_a_509_, lean_object* v_x_510_){
_start:
{
uint8_t v_res_511_; lean_object* v_r_512_; 
v_res_511_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_509_, v_x_510_);
lean_dec(v_x_510_);
lean_dec_ref(v_a_509_);
v_r_512_ = lean_box(v_res_511_);
return v_r_512_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(lean_object* v_m_513_, lean_object* v_a_514_){
_start:
{
lean_object* v_buckets_515_; lean_object* v_name_516_; lean_object* v___x_517_; uint64_t v___y_519_; 
v_buckets_515_ = lean_ctor_get(v_m_513_, 1);
v_name_516_ = lean_ctor_get(v_a_514_, 1);
v___x_517_ = lean_array_get_size(v_buckets_515_);
if (lean_obj_tag(v_name_516_) == 0)
{
uint64_t v___x_533_; 
v___x_533_ = 1723ULL;
v___y_519_ = v___x_533_;
goto v___jp_518_;
}
else
{
uint64_t v_hash_534_; 
v_hash_534_ = lean_ctor_get_uint64(v_name_516_, sizeof(void*)*2);
v___y_519_ = v_hash_534_;
goto v___jp_518_;
}
v___jp_518_:
{
uint64_t v___x_520_; uint64_t v___x_521_; uint64_t v_fold_522_; uint64_t v___x_523_; uint64_t v___x_524_; uint64_t v___x_525_; size_t v___x_526_; size_t v___x_527_; size_t v___x_528_; size_t v___x_529_; size_t v___x_530_; lean_object* v___x_531_; uint8_t v___x_532_; 
v___x_520_ = 32ULL;
v___x_521_ = lean_uint64_shift_right(v___y_519_, v___x_520_);
v_fold_522_ = lean_uint64_xor(v___y_519_, v___x_521_);
v___x_523_ = 16ULL;
v___x_524_ = lean_uint64_shift_right(v_fold_522_, v___x_523_);
v___x_525_ = lean_uint64_xor(v_fold_522_, v___x_524_);
v___x_526_ = lean_uint64_to_usize(v___x_525_);
v___x_527_ = lean_usize_of_nat(v___x_517_);
v___x_528_ = ((size_t)1ULL);
v___x_529_ = lean_usize_sub(v___x_527_, v___x_528_);
v___x_530_ = lean_usize_land(v___x_526_, v___x_529_);
v___x_531_ = lean_array_uget_borrowed(v_buckets_515_, v___x_530_);
v___x_532_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_514_, v___x_531_);
return v___x_532_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg___boxed(lean_object* v_m_535_, lean_object* v_a_536_){
_start:
{
uint8_t v_res_537_; lean_object* v_r_538_; 
v_res_537_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(v_m_535_, v_a_536_);
lean_dec_ref(v_a_536_);
lean_dec_ref(v_m_535_);
v_r_538_ = lean_box(v_res_537_);
return v_r_538_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_x_539_, lean_object* v_x_540_){
_start:
{
if (!lean_is_scalar(v_x_540_))
{
lean_object* v_key_541_; lean_object* v_value_542_; lean_object* v_tail_543_; lean_object* v___x_545_; uint8_t v_isShared_546_; uint8_t v_isSharedCheck_570_; 
v_key_541_ = lean_ctor_get(v_x_540_, 0);
v_value_542_ = lean_ctor_get(v_x_540_, 1);
v_tail_543_ = lean_ctor_get(v_x_540_, 2);
v_isSharedCheck_570_ = !lean_is_exclusive(v_x_540_);
if (v_isSharedCheck_570_ == 0)
{
v___x_545_ = v_x_540_;
v_isShared_546_ = v_isSharedCheck_570_;
goto v_resetjp_544_;
}
else
{
lean_inc(v_tail_543_);
lean_inc(v_value_542_);
lean_inc(v_key_541_);
lean_dec(v_x_540_);
v___x_545_ = lean_box(0);
v_isShared_546_ = v_isSharedCheck_570_;
goto v_resetjp_544_;
}
v_resetjp_544_:
{
lean_object* v_name_547_; lean_object* v___x_548_; uint64_t v___y_550_; 
v_name_547_ = lean_ctor_get(v_key_541_, 1);
v___x_548_ = lean_array_get_size(v_x_539_);
if (lean_obj_tag(v_name_547_) == 0)
{
uint64_t v___x_568_; 
v___x_568_ = 1723ULL;
v___y_550_ = v___x_568_;
goto v___jp_549_;
}
else
{
uint64_t v_hash_569_; 
v_hash_569_ = lean_ctor_get_uint64(v_name_547_, sizeof(void*)*2);
v___y_550_ = v_hash_569_;
goto v___jp_549_;
}
v___jp_549_:
{
uint64_t v___x_551_; uint64_t v___x_552_; uint64_t v_fold_553_; uint64_t v___x_554_; uint64_t v___x_555_; uint64_t v___x_556_; size_t v___x_557_; size_t v___x_558_; size_t v___x_559_; size_t v___x_560_; size_t v___x_561_; lean_object* v___x_562_; lean_object* v___x_564_; 
v___x_551_ = 32ULL;
v___x_552_ = lean_uint64_shift_right(v___y_550_, v___x_551_);
v_fold_553_ = lean_uint64_xor(v___y_550_, v___x_552_);
v___x_554_ = 16ULL;
v___x_555_ = lean_uint64_shift_right(v_fold_553_, v___x_554_);
v___x_556_ = lean_uint64_xor(v_fold_553_, v___x_555_);
v___x_557_ = lean_uint64_to_usize(v___x_556_);
v___x_558_ = lean_usize_of_nat(v___x_548_);
v___x_559_ = ((size_t)1ULL);
v___x_560_ = lean_usize_sub(v___x_558_, v___x_559_);
v___x_561_ = lean_usize_land(v___x_557_, v___x_560_);
v___x_562_ = lean_array_uget_borrowed(v_x_539_, v___x_561_);
lean_inc(v___x_562_);
if (v_isShared_546_ == 0)
{
lean_ctor_set(v___x_545_, 2, v___x_562_);
v___x_564_ = v___x_545_;
goto v_reusejp_563_;
}
else
{
lean_object* v_reuseFailAlloc_567_; 
v_reuseFailAlloc_567_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_567_, 0, v_key_541_);
lean_ctor_set(v_reuseFailAlloc_567_, 1, v_value_542_);
lean_ctor_set(v_reuseFailAlloc_567_, 2, v___x_562_);
v___x_564_ = v_reuseFailAlloc_567_;
goto v_reusejp_563_;
}
v_reusejp_563_:
{
lean_object* v___x_565_; 
v___x_565_ = lean_array_uset(v_x_539_, v___x_561_, v___x_564_);
v_x_539_ = v___x_565_;
v_x_540_ = v_tail_543_;
goto _start;
}
}
}
}
else
{
return v_x_539_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(lean_object* v_i_571_, lean_object* v_source_572_, lean_object* v_target_573_){
_start:
{
lean_object* v___x_574_; uint8_t v___x_575_; 
v___x_574_ = lean_array_get_size(v_source_572_);
v___x_575_ = lean_nat_dec_lt(v_i_571_, v___x_574_);
if (v___x_575_ == 0)
{
lean_dec_ref(v_source_572_);
lean_dec(v_i_571_);
return v_target_573_;
}
else
{
lean_object* v_xs_576_; lean_object* v_es_577_; lean_object* v___x_578_; lean_object* v_source_579_; lean_object* v_target_580_; lean_object* v___x_581_; lean_object* v___x_582_; 
v_xs_576_ = lean_ensure_exclusive_array(v_source_572_);
v_es_577_ = lean_array_fget_borrowed(v_xs_576_, v_i_571_);
v___x_578_ = lean_box(0);
v_source_579_ = lean_array_fset_exclusive_no_dec(v_xs_576_, v_i_571_, v___x_578_);
v_target_580_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(v_target_573_, v_es_577_);
v___x_581_ = lean_unsigned_to_nat(1u);
v___x_582_ = lean_nat_add(v_i_571_, v___x_581_);
lean_dec(v_i_571_);
v_i_571_ = v___x_582_;
v_source_572_ = v_source_579_;
v_target_573_ = v_target_580_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(lean_object* v_data_584_){
_start:
{
lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v_nbuckets_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
v___x_585_ = lean_array_get_size(v_data_584_);
v___x_586_ = lean_unsigned_to_nat(2u);
v_nbuckets_587_ = lean_nat_mul(v___x_585_, v___x_586_);
v___x_588_ = lean_unsigned_to_nat(0u);
v___x_589_ = lean_box(0);
v___x_590_ = lean_mk_array(v_nbuckets_587_, v___x_589_);
v___x_591_ = lean_array_propagate_mark(v_data_584_, v___x_590_);
v___x_592_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(v___x_588_, v_data_584_, v___x_591_);
return v___x_592_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(lean_object* v_m_593_, lean_object* v_a_594_, lean_object* v_b_595_){
_start:
{
lean_object* v_size_596_; lean_object* v_buckets_597_; lean_object* v_name_598_; lean_object* v___x_599_; uint64_t v___y_601_; 
v_size_596_ = lean_ctor_get(v_m_593_, 0);
v_buckets_597_ = lean_ctor_get(v_m_593_, 1);
v_name_598_ = lean_ctor_get(v_a_594_, 1);
v___x_599_ = lean_array_get_size(v_buckets_597_);
if (lean_obj_tag(v_name_598_) == 0)
{
uint64_t v___x_638_; 
v___x_638_ = 1723ULL;
v___y_601_ = v___x_638_;
goto v___jp_600_;
}
else
{
uint64_t v_hash_639_; 
v_hash_639_ = lean_ctor_get_uint64(v_name_598_, sizeof(void*)*2);
v___y_601_ = v_hash_639_;
goto v___jp_600_;
}
v___jp_600_:
{
uint64_t v___x_602_; uint64_t v___x_603_; uint64_t v_fold_604_; uint64_t v___x_605_; uint64_t v___x_606_; uint64_t v___x_607_; size_t v___x_608_; size_t v___x_609_; size_t v___x_610_; size_t v___x_611_; size_t v___x_612_; lean_object* v_bkt_613_; uint8_t v___x_614_; 
v___x_602_ = 32ULL;
v___x_603_ = lean_uint64_shift_right(v___y_601_, v___x_602_);
v_fold_604_ = lean_uint64_xor(v___y_601_, v___x_603_);
v___x_605_ = 16ULL;
v___x_606_ = lean_uint64_shift_right(v_fold_604_, v___x_605_);
v___x_607_ = lean_uint64_xor(v_fold_604_, v___x_606_);
v___x_608_ = lean_uint64_to_usize(v___x_607_);
v___x_609_ = lean_usize_of_nat(v___x_599_);
v___x_610_ = ((size_t)1ULL);
v___x_611_ = lean_usize_sub(v___x_609_, v___x_610_);
v___x_612_ = lean_usize_land(v___x_608_, v___x_611_);
v_bkt_613_ = lean_array_uget_borrowed(v_buckets_597_, v___x_612_);
v___x_614_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_594_, v_bkt_613_);
if (v___x_614_ == 0)
{
lean_object* v___x_616_; uint8_t v_isShared_617_; uint8_t v_isSharedCheck_635_; 
lean_inc_ref(v_buckets_597_);
lean_inc(v_size_596_);
v_isSharedCheck_635_ = !lean_is_exclusive(v_m_593_);
if (v_isSharedCheck_635_ == 0)
{
lean_object* v_unused_636_; lean_object* v_unused_637_; 
v_unused_636_ = lean_ctor_get(v_m_593_, 1);
lean_dec(v_unused_636_);
v_unused_637_ = lean_ctor_get(v_m_593_, 0);
lean_dec(v_unused_637_);
v___x_616_ = v_m_593_;
v_isShared_617_ = v_isSharedCheck_635_;
goto v_resetjp_615_;
}
else
{
lean_dec(v_m_593_);
v___x_616_ = lean_box(0);
v_isShared_617_ = v_isSharedCheck_635_;
goto v_resetjp_615_;
}
v_resetjp_615_:
{
lean_object* v___x_618_; lean_object* v_size_x27_619_; lean_object* v___x_620_; lean_object* v_buckets_x27_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v___x_627_; 
v___x_618_ = lean_unsigned_to_nat(1u);
v_size_x27_619_ = lean_nat_add(v_size_596_, v___x_618_);
lean_dec(v_size_596_);
lean_inc(v_bkt_613_);
v___x_620_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_620_, 0, v_a_594_);
lean_ctor_set(v___x_620_, 1, v_b_595_);
lean_ctor_set(v___x_620_, 2, v_bkt_613_);
v_buckets_x27_621_ = lean_array_uset(v_buckets_597_, v___x_612_, v___x_620_);
v___x_622_ = lean_unsigned_to_nat(4u);
v___x_623_ = lean_nat_mul(v_size_x27_619_, v___x_622_);
v___x_624_ = lean_unsigned_to_nat(3u);
v___x_625_ = lean_nat_div(v___x_623_, v___x_624_);
lean_dec(v___x_623_);
v___x_626_ = lean_array_get_size(v_buckets_x27_621_);
v___x_627_ = lean_nat_dec_le(v___x_625_, v___x_626_);
lean_dec(v___x_625_);
if (v___x_627_ == 0)
{
lean_object* v_val_628_; lean_object* v___x_630_; 
v_val_628_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(v_buckets_x27_621_);
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 1, v_val_628_);
lean_ctor_set(v___x_616_, 0, v_size_x27_619_);
v___x_630_ = v___x_616_;
goto v_reusejp_629_;
}
else
{
lean_object* v_reuseFailAlloc_631_; 
v_reuseFailAlloc_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_631_, 0, v_size_x27_619_);
lean_ctor_set(v_reuseFailAlloc_631_, 1, v_val_628_);
v___x_630_ = v_reuseFailAlloc_631_;
goto v_reusejp_629_;
}
v_reusejp_629_:
{
return v___x_630_;
}
}
else
{
lean_object* v___x_633_; 
if (v_isShared_617_ == 0)
{
lean_ctor_set(v___x_616_, 1, v_buckets_x27_621_);
lean_ctor_set(v___x_616_, 0, v_size_x27_619_);
v___x_633_ = v___x_616_;
goto v_reusejp_632_;
}
else
{
lean_object* v_reuseFailAlloc_634_; 
v_reuseFailAlloc_634_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_634_, 0, v_size_x27_619_);
lean_ctor_set(v_reuseFailAlloc_634_, 1, v_buckets_x27_621_);
v___x_633_ = v_reuseFailAlloc_634_;
goto v_reusejp_632_;
}
v_reusejp_632_:
{
return v___x_633_;
}
}
}
}
else
{
lean_dec(v_b_595_);
lean_dec_ref(v_a_594_);
return v_m_593_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(lean_object* v_as_640_, size_t v_sz_641_, size_t v_i_642_, lean_object* v_b_643_, lean_object* v___y_644_){
_start:
{
lean_object* v_a_647_; lean_object* v_a_648_; uint8_t v___x_652_; 
v___x_652_ = lean_usize_dec_lt(v_i_642_, v_sz_641_);
if (v___x_652_ == 0)
{
lean_object* v___x_653_; 
v___x_653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_653_, 0, v_b_643_);
lean_ctor_set(v___x_653_, 1, v___y_644_);
return v___x_653_;
}
else
{
lean_object* v_fst_654_; lean_object* v_snd_655_; lean_object* v___x_657_; uint8_t v_isShared_658_; uint8_t v_isSharedCheck_670_; 
v_fst_654_ = lean_ctor_get(v_b_643_, 0);
v_snd_655_ = lean_ctor_get(v_b_643_, 1);
v_isSharedCheck_670_ = !lean_is_exclusive(v_b_643_);
if (v_isSharedCheck_670_ == 0)
{
v___x_657_ = v_b_643_;
v_isShared_658_ = v_isSharedCheck_670_;
goto v_resetjp_656_;
}
else
{
lean_inc(v_snd_655_);
lean_inc(v_fst_654_);
lean_dec(v_b_643_);
v___x_657_ = lean_box(0);
v_isShared_658_ = v_isSharedCheck_670_;
goto v_resetjp_656_;
}
v_resetjp_656_:
{
lean_object* v_a_659_; uint8_t v___x_660_; 
v_a_659_ = lean_array_uget_borrowed(v_as_640_, v_i_642_);
v___x_660_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(v_snd_655_, v_a_659_);
if (v___x_660_ == 0)
{
lean_object* v___x_661_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_665_; 
v___x_661_ = lean_box(0);
lean_inc_n(v_a_659_, 2);
v___x_662_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(v_snd_655_, v_a_659_, v___x_661_);
v___x_663_ = lean_array_push(v_fst_654_, v_a_659_);
if (v_isShared_658_ == 0)
{
lean_ctor_set(v___x_657_, 1, v___x_662_);
lean_ctor_set(v___x_657_, 0, v___x_663_);
v___x_665_ = v___x_657_;
goto v_reusejp_664_;
}
else
{
lean_object* v_reuseFailAlloc_666_; 
v_reuseFailAlloc_666_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_666_, 0, v___x_663_);
lean_ctor_set(v_reuseFailAlloc_666_, 1, v___x_662_);
v___x_665_ = v_reuseFailAlloc_666_;
goto v_reusejp_664_;
}
v_reusejp_664_:
{
v_a_647_ = v___x_665_;
v_a_648_ = v___y_644_;
goto v___jp_646_;
}
}
else
{
lean_object* v___x_668_; 
if (v_isShared_658_ == 0)
{
v___x_668_ = v___x_657_;
goto v_reusejp_667_;
}
else
{
lean_object* v_reuseFailAlloc_669_; 
v_reuseFailAlloc_669_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_669_, 0, v_fst_654_);
lean_ctor_set(v_reuseFailAlloc_669_, 1, v_snd_655_);
v___x_668_ = v_reuseFailAlloc_669_;
goto v_reusejp_667_;
}
v_reusejp_667_:
{
v_a_647_ = v___x_668_;
v_a_648_ = v___y_644_;
goto v___jp_646_;
}
}
}
}
v___jp_646_:
{
size_t v___x_649_; size_t v___x_650_; 
v___x_649_ = ((size_t)1ULL);
v___x_650_ = lean_usize_add(v_i_642_, v___x_649_);
v_i_642_ = v___x_650_;
v_b_643_ = v_a_647_;
v___y_644_ = v_a_648_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg___boxed(lean_object* v_as_671_, lean_object* v_sz_672_, lean_object* v_i_673_, lean_object* v_b_674_, lean_object* v___y_675_, lean_object* v___y_676_){
_start:
{
size_t v_sz_boxed_677_; size_t v_i_boxed_678_; lean_object* v_res_679_; 
v_sz_boxed_677_ = lean_unbox_usize(v_sz_672_);
lean_dec(v_sz_672_);
v_i_boxed_678_ = lean_unbox_usize(v_i_673_);
lean_dec(v_i_673_);
v_res_679_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(v_as_671_, v_sz_boxed_677_, v_i_boxed_678_, v_b_674_, v___y_675_);
lean_dec_ref(v_as_671_);
return v_res_679_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(lean_object* v_self_685_, lean_object* v_as_686_, size_t v_sz_687_, size_t v_i_688_, lean_object* v_b_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_, lean_object* v___y_694_, lean_object* v___y_695_){
_start:
{
lean_object* v_a_698_; lean_object* v_a_699_; uint8_t v___x_701_; 
v___x_701_ = lean_usize_dec_lt(v_i_688_, v_sz_687_);
if (v___x_701_ == 0)
{
lean_object* v___x_702_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v_self_685_);
v___x_702_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_702_, 0, v_b_689_);
lean_ctor_set(v___x_702_, 1, v___y_695_);
return v___x_702_;
}
else
{
lean_object* v_fst_703_; lean_object* v_snd_704_; lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_804_; 
v_fst_703_ = lean_ctor_get(v_b_689_, 0);
v_snd_704_ = lean_ctor_get(v_b_689_, 1);
v_isSharedCheck_804_ = !lean_is_exclusive(v_b_689_);
if (v_isSharedCheck_804_ == 0)
{
v___x_706_ = v_b_689_;
v_isShared_707_ = v_isSharedCheck_804_;
goto v_resetjp_705_;
}
else
{
lean_inc(v_snd_704_);
lean_inc(v_fst_703_);
lean_dec(v_b_689_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_804_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v_targetMods_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v___y_714_; lean_object* v___y_715_; lean_object* v_mods_738_; lean_object* v_a_739_; lean_object* v___x_775_; 
v_mods_738_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0));
v_a_739_ = lean_array_uget_borrowed(v_as_686_, v_i_688_);
v___x_775_ = l_Lake_Package_findTargetDecl_x3f(v_a_739_, v_self_685_);
if (!lean_is_scalar(v___x_775_))
{
lean_object* v_val_776_; lean_object* v_name_777_; lean_object* v_kind_778_; lean_object* v_config_779_; lean_object* v___x_781_; uint8_t v_isShared_782_; uint8_t v_isSharedCheck_802_; 
v_val_776_ = lean_ctor_get(v___x_775_, 0);
lean_inc(v_val_776_);
lean_dec_ref_known(v___x_775_, 1);
v_name_777_ = lean_ctor_get(v_val_776_, 1);
v_kind_778_ = lean_ctor_get(v_val_776_, 2);
v_config_779_ = lean_ctor_get(v_val_776_, 3);
v_isSharedCheck_802_ = !lean_is_exclusive(v_val_776_);
if (v_isSharedCheck_802_ == 0)
{
lean_object* v_unused_803_; 
v_unused_803_ = lean_ctor_get(v_val_776_, 0);
lean_dec(v_unused_803_);
v___x_781_ = v_val_776_;
v_isShared_782_ = v_isSharedCheck_802_;
goto v_resetjp_780_;
}
else
{
lean_inc(v_config_779_);
lean_inc(v_kind_778_);
lean_inc(v_name_777_);
lean_dec(v_val_776_);
v___x_781_ = lean_box(0);
v_isShared_782_ = v_isSharedCheck_802_;
goto v_resetjp_780_;
}
v_resetjp_780_:
{
lean_object* v___x_783_; uint8_t v___x_784_; 
v___x_783_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__2));
v___x_784_ = lean_name_eq(v_kind_778_, v___x_783_);
lean_dec(v_kind_778_);
if (v___x_784_ == 0)
{
lean_del_object(v___x_781_);
lean_dec(v_config_779_);
lean_dec(v_name_777_);
goto v___jp_740_;
}
else
{
lean_object* v_keyName_785_; lean_object* v___x_786_; lean_object* v___x_787_; lean_object* v___x_788_; lean_object* v___x_790_; 
v_keyName_785_ = lean_ctor_get(v_self_685_, 2);
lean_inc(v_name_777_);
lean_inc_ref(v_self_685_);
v___x_786_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_786_, 0, v_self_685_);
lean_ctor_set(v___x_786_, 1, v_name_777_);
lean_ctor_set(v___x_786_, 2, v_config_779_);
v___x_787_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_keyName_785_);
v___x_788_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_788_, 0, v_keyName_785_);
lean_ctor_set(v___x_788_, 1, v_name_777_);
if (v_isShared_782_ == 0)
{
lean_ctor_set_tag(v___x_781_, 1);
lean_ctor_set(v___x_781_, 3, v___x_787_);
lean_ctor_set(v___x_781_, 2, v___x_786_);
lean_ctor_set(v___x_781_, 1, v___x_783_);
lean_ctor_set(v___x_781_, 0, v___x_788_);
v___x_790_ = v___x_781_;
goto v_reusejp_789_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v___x_788_);
lean_ctor_set(v_reuseFailAlloc_801_, 1, v___x_783_);
lean_ctor_set(v_reuseFailAlloc_801_, 2, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_801_, 3, v___x_787_);
v___x_790_ = v_reuseFailAlloc_801_;
goto v_reusejp_789_;
}
v_reusejp_789_:
{
lean_object* v___x_791_; 
lean_inc_ref(v___y_690_);
lean_inc_ref(v___y_694_);
lean_inc_ref(v___y_693_);
lean_inc(v___y_692_);
lean_inc(v___y_691_);
v___x_791_ = lean_apply_7(v___y_690_, v___x_790_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, lean_box(0));
if (lean_ptr_tag(v___x_791_) == 0)
{
lean_object* v_a_792_; lean_object* v_a_793_; lean_object* v___x_794_; 
v_a_792_ = lean_ctor_get(v___x_791_, 0);
lean_inc(v_a_792_);
v_a_793_ = lean_ctor_get(v___x_791_, 1);
lean_inc(v_a_793_);
lean_dec_ref_known(v___x_791_, 2);
v___x_794_ = l_Lake_Job_await___redArg(v_a_792_, v_a_793_);
if (lean_ptr_tag(v___x_794_) == 0)
{
lean_object* v_a_795_; lean_object* v_a_796_; 
v_a_795_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_795_);
v_a_796_ = lean_ctor_get(v___x_794_, 1);
lean_inc(v_a_796_);
lean_dec_ref_known(v___x_794_, 2);
lean_inc_ref(v___y_690_);
v_targetMods_709_ = v_a_795_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v___y_693_;
v___y_714_ = v___y_694_;
v___y_715_ = v_a_796_;
goto v___jp_708_;
}
else
{
lean_object* v_a_797_; lean_object* v_a_798_; 
lean_del_object(v___x_706_);
lean_dec(v_snd_704_);
lean_dec(v_fst_703_);
lean_dec_ref(v___y_690_);
lean_dec_ref(v_self_685_);
v_a_797_ = lean_ctor_get(v___x_794_, 0);
lean_inc(v_a_797_);
v_a_798_ = lean_ctor_get(v___x_794_, 1);
lean_inc(v_a_798_);
lean_dec_ref_known(v___x_794_, 2);
v_a_698_ = v_a_797_;
v_a_699_ = v_a_798_;
goto v___jp_697_;
}
}
else
{
lean_object* v_a_799_; lean_object* v_a_800_; 
lean_del_object(v___x_706_);
lean_dec(v_snd_704_);
lean_dec(v_fst_703_);
lean_dec_ref(v___y_690_);
lean_dec_ref(v_self_685_);
v_a_799_ = lean_ctor_get(v___x_791_, 0);
lean_inc(v_a_799_);
v_a_800_ = lean_ctor_get(v___x_791_, 1);
lean_inc(v_a_800_);
lean_dec_ref_known(v___x_791_, 2);
v_a_698_ = v_a_799_;
v_a_699_ = v_a_800_;
goto v___jp_697_;
}
}
}
}
}
else
{
goto v___jp_740_;
}
v___jp_708_:
{
lean_object* v___x_717_; 
lean_dec_ref(v___y_710_);
if (v_isShared_707_ == 0)
{
v___x_717_ = v___x_706_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_737_; 
v_reuseFailAlloc_737_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_737_, 0, v_fst_703_);
lean_ctor_set(v_reuseFailAlloc_737_, 1, v_snd_704_);
v___x_717_ = v_reuseFailAlloc_737_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
size_t v_sz_718_; size_t v___x_719_; lean_object* v___x_720_; 
v_sz_718_ = lean_array_size(v_targetMods_709_);
v___x_719_ = ((size_t)0ULL);
v___x_720_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(v_targetMods_709_, v_sz_718_, v___x_719_, v___x_717_, v___y_715_);
lean_dec_ref(v_targetMods_709_);
if (lean_ptr_tag(v___x_720_) == 0)
{
lean_object* v_a_721_; lean_object* v_a_722_; lean_object* v_fst_723_; lean_object* v_snd_724_; lean_object* v___x_726_; uint8_t v_isShared_727_; uint8_t v_isSharedCheck_734_; 
v_a_721_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_a_721_);
v_a_722_ = lean_ctor_get(v___x_720_, 1);
lean_inc(v_a_722_);
lean_dec_ref_known(v___x_720_, 2);
v_fst_723_ = lean_ctor_get(v_a_721_, 0);
v_snd_724_ = lean_ctor_get(v_a_721_, 1);
v_isSharedCheck_734_ = !lean_is_exclusive(v_a_721_);
if (v_isSharedCheck_734_ == 0)
{
v___x_726_ = v_a_721_;
v_isShared_727_ = v_isSharedCheck_734_;
goto v_resetjp_725_;
}
else
{
lean_inc(v_snd_724_);
lean_inc(v_fst_723_);
lean_dec(v_a_721_);
v___x_726_ = lean_box(0);
v_isShared_727_ = v_isSharedCheck_734_;
goto v_resetjp_725_;
}
v_resetjp_725_:
{
lean_object* v___x_729_; 
if (v_isShared_727_ == 0)
{
v___x_729_ = v___x_726_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_733_; 
v_reuseFailAlloc_733_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_733_, 0, v_fst_723_);
lean_ctor_set(v_reuseFailAlloc_733_, 1, v_snd_724_);
v___x_729_ = v_reuseFailAlloc_733_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
size_t v___x_730_; size_t v___x_731_; 
v___x_730_ = ((size_t)1ULL);
v___x_731_ = lean_usize_add(v_i_688_, v___x_730_);
v_i_688_ = v___x_731_;
v_b_689_ = v___x_729_;
v___y_695_ = v_a_722_;
goto _start;
}
}
}
else
{
lean_object* v_a_735_; lean_object* v_a_736_; 
lean_dec_ref(v___y_690_);
lean_dec_ref(v_self_685_);
v_a_735_ = lean_ctor_get(v___x_720_, 0);
lean_inc(v_a_735_);
v_a_736_ = lean_ctor_get(v___x_720_, 1);
lean_inc(v_a_736_);
lean_dec_ref_known(v___x_720_, 2);
v_a_698_ = v_a_735_;
v_a_699_ = v_a_736_;
goto v___jp_697_;
}
}
}
v___jp_740_:
{
lean_object* v___x_741_; 
v___x_741_ = l_Lake_Package_findTargetDecl_x3f(v_a_739_, v_self_685_);
if (!lean_is_scalar(v___x_741_))
{
lean_object* v_val_742_; lean_object* v_name_743_; lean_object* v_kind_744_; lean_object* v_config_745_; lean_object* v___x_747_; uint8_t v_isShared_748_; uint8_t v_isSharedCheck_773_; 
v_val_742_ = lean_ctor_get(v___x_741_, 0);
lean_inc(v_val_742_);
lean_dec_ref_known(v___x_741_, 1);
v_name_743_ = lean_ctor_get(v_val_742_, 1);
v_kind_744_ = lean_ctor_get(v_val_742_, 2);
v_config_745_ = lean_ctor_get(v_val_742_, 3);
v_isSharedCheck_773_ = !lean_is_exclusive(v_val_742_);
if (v_isSharedCheck_773_ == 0)
{
lean_object* v_unused_774_; 
v_unused_774_ = lean_ctor_get(v_val_742_, 0);
lean_dec(v_unused_774_);
v___x_747_ = v_val_742_;
v_isShared_748_ = v_isSharedCheck_773_;
goto v_resetjp_746_;
}
else
{
lean_inc(v_config_745_);
lean_inc(v_kind_744_);
lean_inc(v_name_743_);
lean_dec(v_val_742_);
v___x_747_ = lean_box(0);
v_isShared_748_ = v_isSharedCheck_773_;
goto v_resetjp_746_;
}
v_resetjp_746_:
{
lean_object* v___x_749_; uint8_t v___x_750_; 
v___x_749_ = l_Lake_LeanExe_keyword;
v___x_750_ = lean_name_eq(v_kind_744_, v___x_749_);
lean_dec(v_kind_744_);
if (v___x_750_ == 0)
{
lean_del_object(v___x_747_);
lean_dec(v_config_745_);
lean_dec(v_name_743_);
lean_inc_ref(v___y_690_);
v_targetMods_709_ = v_mods_738_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v___y_693_;
v___y_714_ = v___y_694_;
v___y_715_ = v___y_695_;
goto v___jp_708_;
}
else
{
lean_object* v_root_751_; lean_object* v_keyName_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___x_760_; 
v_root_751_ = lean_ctor_get(v_config_745_, 2);
lean_inc_n(v_root_751_, 2);
v_keyName_752_ = lean_ctor_get(v_self_685_, 2);
v___x_753_ = l_Lake_LeanExeConfig_toLeanLibConfig___redArg(v_config_745_);
lean_dec(v_config_745_);
lean_inc_ref(v_self_685_);
v___x_754_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_754_, 0, v_self_685_);
lean_ctor_set(v___x_754_, 1, v_name_743_);
lean_ctor_set(v___x_754_, 2, v___x_753_);
v___x_755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
lean_ctor_set(v___x_755_, 1, v_root_751_);
v___x_756_ = l_Lake_Module_transImportsFacet;
lean_inc(v_keyName_752_);
v___x_757_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_757_, 0, v_keyName_752_);
lean_ctor_set(v___x_757_, 1, v_root_751_);
v___x_758_ = l_Lake_Module_keyword;
lean_inc_ref(v___x_755_);
if (v_isShared_748_ == 0)
{
lean_ctor_set_tag(v___x_747_, 1);
lean_ctor_set(v___x_747_, 3, v___x_756_);
lean_ctor_set(v___x_747_, 2, v___x_755_);
lean_ctor_set(v___x_747_, 1, v___x_758_);
lean_ctor_set(v___x_747_, 0, v___x_757_);
v___x_760_ = v___x_747_;
goto v_reusejp_759_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v___x_757_);
lean_ctor_set(v_reuseFailAlloc_772_, 1, v___x_758_);
lean_ctor_set(v_reuseFailAlloc_772_, 2, v___x_755_);
lean_ctor_set(v_reuseFailAlloc_772_, 3, v___x_756_);
v___x_760_ = v_reuseFailAlloc_772_;
goto v_reusejp_759_;
}
v_reusejp_759_:
{
lean_object* v___x_761_; 
lean_inc_ref(v___y_690_);
lean_inc_ref(v___y_694_);
lean_inc_ref(v___y_693_);
lean_inc(v___y_692_);
lean_inc(v___y_691_);
v___x_761_ = lean_apply_7(v___y_690_, v___x_760_, v___y_691_, v___y_692_, v___y_693_, v___y_694_, v___y_695_, lean_box(0));
if (lean_ptr_tag(v___x_761_) == 0)
{
lean_object* v_a_762_; lean_object* v_a_763_; lean_object* v___x_764_; 
v_a_762_ = lean_ctor_get(v___x_761_, 0);
lean_inc(v_a_762_);
v_a_763_ = lean_ctor_get(v___x_761_, 1);
lean_inc(v_a_763_);
lean_dec_ref_known(v___x_761_, 2);
v___x_764_ = l_Lake_Job_await___redArg(v_a_762_, v_a_763_);
if (lean_ptr_tag(v___x_764_) == 0)
{
lean_object* v_a_765_; lean_object* v_a_766_; lean_object* v___x_767_; 
v_a_765_ = lean_ctor_get(v___x_764_, 0);
lean_inc(v_a_765_);
v_a_766_ = lean_ctor_get(v___x_764_, 1);
lean_inc(v_a_766_);
lean_dec_ref_known(v___x_764_, 2);
v___x_767_ = lean_array_push(v_a_765_, v___x_755_);
lean_inc_ref(v___y_690_);
v_targetMods_709_ = v___x_767_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v___y_693_;
v___y_714_ = v___y_694_;
v___y_715_ = v_a_766_;
goto v___jp_708_;
}
else
{
lean_object* v_a_768_; lean_object* v_a_769_; 
lean_dec_ref_known(v___x_755_, 2);
lean_del_object(v___x_706_);
lean_dec(v_snd_704_);
lean_dec(v_fst_703_);
lean_dec_ref(v___y_690_);
lean_dec_ref(v_self_685_);
v_a_768_ = lean_ctor_get(v___x_764_, 0);
lean_inc(v_a_768_);
v_a_769_ = lean_ctor_get(v___x_764_, 1);
lean_inc(v_a_769_);
lean_dec_ref_known(v___x_764_, 2);
v_a_698_ = v_a_768_;
v_a_699_ = v_a_769_;
goto v___jp_697_;
}
}
else
{
lean_object* v_a_770_; lean_object* v_a_771_; 
lean_dec_ref_known(v___x_755_, 2);
lean_del_object(v___x_706_);
lean_dec(v_snd_704_);
lean_dec(v_fst_703_);
lean_dec_ref(v___y_690_);
lean_dec_ref(v_self_685_);
v_a_770_ = lean_ctor_get(v___x_761_, 0);
lean_inc(v_a_770_);
v_a_771_ = lean_ctor_get(v___x_761_, 1);
lean_inc(v_a_771_);
lean_dec_ref_known(v___x_761_, 2);
v_a_698_ = v_a_770_;
v_a_699_ = v_a_771_;
goto v___jp_697_;
}
}
}
}
}
else
{
lean_inc_ref(v___y_690_);
v_targetMods_709_ = v_mods_738_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v___y_693_;
v___y_714_ = v___y_694_;
v___y_715_ = v___y_695_;
goto v___jp_708_;
}
}
}
}
v___jp_697_:
{
lean_object* v___x_700_; 
v___x_700_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_700_, 0, v_a_698_);
lean_ctor_set(v___x_700_, 1, v_a_699_);
return v___x_700_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___boxed(lean_object* v_self_805_, lean_object* v_as_806_, lean_object* v_sz_807_, lean_object* v_i_808_, lean_object* v_b_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_, lean_object* v___y_815_, lean_object* v___y_816_){
_start:
{
size_t v_sz_boxed_817_; size_t v_i_boxed_818_; lean_object* v_res_819_; 
v_sz_boxed_817_ = lean_unbox_usize(v_sz_807_);
lean_dec(v_sz_807_);
v_i_boxed_818_ = lean_unbox_usize(v_i_808_);
lean_dec(v_i_808_);
v_res_819_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(v_self_805_, v_as_806_, v_sz_boxed_817_, v_i_boxed_818_, v_b_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_);
lean_dec_ref(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v_as_806_);
return v_res_819_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0(lean_object* v_self_820_, lean_object* v_defaultTargets_821_, size_t v_sz_822_, size_t v___x_823_, lean_object* v___x_824_, lean_object* v___x_825_, lean_object* v___x_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_, lean_object* v___y_831_, lean_object* v___y_832_){
_start:
{
lean_object* v___x_834_; 
v___x_834_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(v_self_820_, v_defaultTargets_821_, v_sz_822_, v___x_823_, v___x_824_, v___y_827_, v___y_828_, v___y_829_, v___y_830_, v___y_831_, v___y_832_);
if (lean_ptr_tag(v___x_834_) == 0)
{
lean_object* v_a_835_; lean_object* v_a_836_; lean_object* v___x_838_; uint8_t v_isShared_839_; uint8_t v_isSharedCheck_860_; 
v_a_835_ = lean_ctor_get(v___x_834_, 0);
v_a_836_ = lean_ctor_get(v___x_834_, 1);
v_isSharedCheck_860_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_860_ == 0)
{
v___x_838_ = v___x_834_;
v_isShared_839_ = v_isSharedCheck_860_;
goto v_resetjp_837_;
}
else
{
lean_inc(v_a_836_);
lean_inc(v_a_835_);
lean_dec(v___x_834_);
v___x_838_ = lean_box(0);
v_isShared_839_ = v_isSharedCheck_860_;
goto v_resetjp_837_;
}
v_resetjp_837_:
{
lean_object* v_fst_840_; lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_858_; 
v_fst_840_ = lean_ctor_get(v_a_835_, 0);
v_isSharedCheck_858_ = !lean_is_exclusive(v_a_835_);
if (v_isSharedCheck_858_ == 0)
{
lean_object* v_unused_859_; 
v_unused_859_ = lean_ctor_get(v_a_835_, 1);
lean_dec(v_unused_859_);
v___x_842_ = v_a_835_;
v_isShared_843_ = v_isSharedCheck_858_;
goto v_resetjp_841_;
}
else
{
lean_inc(v_fst_840_);
lean_dec(v_a_835_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_858_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_844_; lean_object* v___x_845_; uint8_t v___x_846_; uint8_t v___x_847_; lean_object* v___x_848_; lean_object* v___x_849_; lean_object* v___x_851_; 
v___x_844_ = lean_mk_empty_array_with_capacity(v___x_825_);
v___x_845_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_846_ = 0;
v___x_847_ = 0;
v___x_848_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_849_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_849_, 0, v___x_844_);
lean_ctor_set(v___x_849_, 1, v___x_848_);
lean_ctor_set(v___x_849_, 2, v___x_825_);
lean_ctor_set_uint8(v___x_849_, sizeof(void*)*3, v___x_846_);
lean_ctor_set_uint8(v___x_849_, sizeof(void*)*3 + 1, v___x_847_);
lean_ctor_set_uint8(v___x_849_, sizeof(void*)*3 + 2, v___x_847_);
if (v_isShared_839_ == 0)
{
lean_ctor_set(v___x_838_, 1, v___x_849_);
lean_ctor_set(v___x_838_, 0, v_fst_840_);
v___x_851_ = v___x_838_;
goto v_reusejp_850_;
}
else
{
lean_object* v_reuseFailAlloc_857_; 
v_reuseFailAlloc_857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_857_, 0, v_fst_840_);
lean_ctor_set(v_reuseFailAlloc_857_, 1, v___x_849_);
v___x_851_ = v_reuseFailAlloc_857_;
goto v_reusejp_850_;
}
v_reusejp_850_:
{
lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_855_; 
v___x_852_ = lean_task_pure(v___x_851_);
v___x_853_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_853_, 0, v___x_852_);
lean_ctor_set(v___x_853_, 1, v___x_826_);
lean_ctor_set(v___x_853_, 2, v___x_845_);
lean_ctor_set_uint8(v___x_853_, sizeof(void*)*3, v___x_847_);
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 1, v_a_836_);
lean_ctor_set(v___x_842_, 0, v___x_853_);
v___x_855_ = v___x_842_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v___x_853_);
lean_ctor_set(v_reuseFailAlloc_856_, 1, v_a_836_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
}
else
{
lean_object* v_a_861_; lean_object* v_a_862_; lean_object* v___x_864_; uint8_t v_isShared_865_; uint8_t v_isSharedCheck_869_; 
lean_dec(v___x_826_);
lean_dec(v___x_825_);
v_a_861_ = lean_ctor_get(v___x_834_, 0);
v_a_862_ = lean_ctor_get(v___x_834_, 1);
v_isSharedCheck_869_ = !lean_is_exclusive(v___x_834_);
if (v_isSharedCheck_869_ == 0)
{
v___x_864_ = v___x_834_;
v_isShared_865_ = v_isSharedCheck_869_;
goto v_resetjp_863_;
}
else
{
lean_inc(v_a_862_);
lean_inc(v_a_861_);
lean_dec(v___x_834_);
v___x_864_ = lean_box(0);
v_isShared_865_ = v_isSharedCheck_869_;
goto v_resetjp_863_;
}
v_resetjp_863_:
{
lean_object* v___x_867_; 
if (v_isShared_865_ == 0)
{
v___x_867_ = v___x_864_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_a_861_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v_a_862_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0___boxed(lean_object* v_self_870_, lean_object* v_defaultTargets_871_, lean_object* v_sz_872_, lean_object* v___x_873_, lean_object* v___x_874_, lean_object* v___x_875_, lean_object* v___x_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_){
_start:
{
size_t v_sz_boxed_884_; size_t v___x_11174__boxed_885_; lean_object* v_res_886_; 
v_sz_boxed_884_ = lean_unbox_usize(v_sz_872_);
lean_dec(v_sz_872_);
v___x_11174__boxed_885_ = lean_unbox_usize(v___x_873_);
lean_dec(v___x_873_);
v_res_886_ = l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0(v_self_870_, v_defaultTargets_871_, v_sz_boxed_884_, v___x_11174__boxed_885_, v___x_874_, v___x_875_, v___x_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec_ref(v___y_880_);
lean_dec(v___y_879_);
lean_dec(v___y_878_);
lean_dec_ref(v_defaultTargets_871_);
return v_res_886_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0(void){
_start:
{
lean_object* v___x_887_; lean_object* v___x_888_; lean_object* v___x_889_; 
v___x_887_ = lean_box(0);
v___x_888_ = lean_unsigned_to_nat(16u);
v___x_889_ = lean_mk_array(v___x_888_, v___x_887_);
return v___x_889_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1(void){
_start:
{
lean_object* v___x_890_; lean_object* v___x_891_; lean_object* v_seen_892_; 
v___x_890_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0, &l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0);
v___x_891_ = lean_unsigned_to_nat(0u);
v_seen_892_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_seen_892_, 0, v___x_891_);
lean_ctor_set(v_seen_892_, 1, v___x_890_);
return v_seen_892_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2(void){
_start:
{
lean_object* v_seen_893_; lean_object* v_mods_894_; lean_object* v___x_895_; 
v_seen_893_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1, &l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1);
v_mods_894_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0));
v___x_895_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_895_, 0, v_mods_894_);
lean_ctor_set(v___x_895_, 1, v_seen_893_);
return v___x_895_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules(lean_object* v_self_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_){
_start:
{
lean_object* v_defaultTargets_906_; lean_object* v___x_907_; lean_object* v___x_908_; lean_object* v___x_909_; size_t v_sz_910_; lean_object* v___x_911_; lean_object* v___x_912_; lean_object* v___f_913_; lean_object* v___x_914_; 
v_defaultTargets_906_ = lean_ctor_get(v_self_898_, 17);
lean_inc_ref(v_defaultTargets_906_);
v___x_907_ = lean_unsigned_to_nat(0u);
v___x_908_ = lean_box(0);
v___x_909_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2, &l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2);
v_sz_910_ = lean_array_size(v_defaultTargets_906_);
v___x_911_ = lean_box_usize(v_sz_910_);
v___x_912_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed__const__1));
v___f_913_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0___boxed), 14, 7);
lean_closure_set(v___f_913_, 0, v_self_898_);
lean_closure_set(v___f_913_, 1, v_defaultTargets_906_);
lean_closure_set(v___f_913_, 2, v___x_911_);
lean_closure_set(v___f_913_, 3, v___x_912_);
lean_closure_set(v___f_913_, 4, v___x_909_);
lean_closure_set(v___f_913_, 5, v___x_907_);
lean_closure_set(v___f_913_, 6, v___x_908_);
v___x_914_ = l_Lake_ensureJob___redArg(v___x_908_, v___f_913_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
return v___x_914_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed(lean_object* v_self_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_, lean_object* v_a_921_, lean_object* v_a_922_){
_start:
{
lean_object* v_res_923_; 
v_res_923_ = l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules(v_self_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_, v_a_920_, v_a_921_);
lean_dec_ref(v_a_920_);
lean_dec_ref(v_a_919_);
lean_dec(v_a_918_);
lean_dec(v_a_917_);
return v_res_923_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0(lean_object* v_00_u03b2_924_, lean_object* v_m_925_, lean_object* v_a_926_){
_start:
{
uint8_t v___x_927_; 
v___x_927_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(v_m_925_, v_a_926_);
return v___x_927_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___boxed(lean_object* v_00_u03b2_928_, lean_object* v_m_929_, lean_object* v_a_930_){
_start:
{
uint8_t v_res_931_; lean_object* v_r_932_; 
v_res_931_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0(v_00_u03b2_928_, v_m_929_, v_a_930_);
lean_dec_ref(v_a_930_);
lean_dec_ref(v_m_929_);
v_r_932_ = lean_box(v_res_931_);
return v_r_932_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1(lean_object* v_00_u03b2_933_, lean_object* v_m_934_, lean_object* v_a_935_, lean_object* v_b_936_){
_start:
{
lean_object* v___x_937_; 
v___x_937_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(v_m_934_, v_a_935_, v_b_936_);
return v___x_937_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2(lean_object* v_as_938_, size_t v_sz_939_, size_t v_i_940_, lean_object* v_b_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v___x_949_; 
v___x_949_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(v_as_938_, v_sz_939_, v_i_940_, v_b_941_, v___y_947_);
return v___x_949_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___boxed(lean_object* v_as_950_, lean_object* v_sz_951_, lean_object* v_i_952_, lean_object* v_b_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_, lean_object* v___y_959_, lean_object* v___y_960_){
_start:
{
size_t v_sz_boxed_961_; size_t v_i_boxed_962_; lean_object* v_res_963_; 
v_sz_boxed_961_ = lean_unbox_usize(v_sz_951_);
lean_dec(v_sz_951_);
v_i_boxed_962_ = lean_unbox_usize(v_i_952_);
lean_dec(v_i_952_);
v_res_963_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2(v_as_950_, v_sz_boxed_961_, v_i_boxed_962_, v_b_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_, v___y_958_, v___y_959_);
lean_dec_ref(v___y_958_);
lean_dec_ref(v___y_957_);
lean_dec(v___y_956_);
lean_dec(v___y_955_);
lean_dec_ref(v___y_954_);
lean_dec_ref(v_as_950_);
return v_res_963_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0(lean_object* v_00_u03b2_964_, lean_object* v_a_965_, lean_object* v_x_966_){
_start:
{
uint8_t v___x_967_; 
v___x_967_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_965_, v_x_966_);
return v___x_967_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___boxed(lean_object* v_00_u03b2_968_, lean_object* v_a_969_, lean_object* v_x_970_){
_start:
{
uint8_t v_res_971_; lean_object* v_r_972_; 
v_res_971_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0(v_00_u03b2_968_, v_a_969_, v_x_970_);
lean_dec(v_x_970_);
lean_dec_ref(v_a_969_);
v_r_972_ = lean_box(v_res_971_);
return v_r_972_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2(lean_object* v_00_u03b2_973_, lean_object* v_data_974_){
_start:
{
lean_object* v___x_975_; 
v___x_975_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(v_data_974_);
return v___x_975_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_976_, lean_object* v_i_977_, lean_object* v_source_978_, lean_object* v_target_979_){
_start:
{
lean_object* v___x_980_; 
v___x_980_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(v_i_977_, v_source_978_, v_target_979_);
return v___x_980_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_981_, lean_object* v_x_982_, lean_object* v_x_983_){
_start:
{
lean_object* v___x_984_; 
v___x_984_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(v_x_982_, v_x_983_);
return v___x_984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(lean_object* v_as_985_, size_t v_i_986_, size_t v_stop_987_, lean_object* v_b_988_){
_start:
{
uint8_t v___x_989_; 
v___x_989_ = lean_usize_dec_eq(v_i_986_, v_stop_987_);
if (v___x_989_ == 0)
{
lean_object* v___x_990_; lean_object* v_name_991_; uint8_t v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; size_t v___x_997_; size_t v___x_998_; 
v___x_990_ = lean_array_uget_borrowed(v_as_985_, v_i_986_);
v_name_991_ = lean_ctor_get(v___x_990_, 1);
v___x_992_ = 1;
lean_inc(v_name_991_);
v___x_993_ = l_Lean_Name_toString(v_name_991_, v___x_992_);
v___x_994_ = lean_string_append(v_b_988_, v___x_993_);
lean_dec_ref(v___x_993_);
v___x_995_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___closed__0));
v___x_996_ = lean_string_append(v___x_994_, v___x_995_);
v___x_997_ = ((size_t)1ULL);
v___x_998_ = lean_usize_add(v_i_986_, v___x_997_);
v_i_986_ = v___x_998_;
v_b_988_ = v___x_996_;
goto _start;
}
else
{
return v_b_988_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0___boxed(lean_object* v_as_1000_, lean_object* v_i_1001_, lean_object* v_stop_1002_, lean_object* v_b_1003_){
_start:
{
size_t v_i_boxed_1004_; size_t v_stop_boxed_1005_; lean_object* v_res_1006_; 
v_i_boxed_1004_ = lean_unbox_usize(v_i_1001_);
lean_dec(v_i_1001_);
v_stop_boxed_1005_ = lean_unbox_usize(v_stop_1002_);
lean_dec(v_stop_1002_);
v_res_1006_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(v_as_1000_, v_i_boxed_1004_, v_stop_boxed_1005_, v_b_1003_);
lean_dec_ref(v_as_1000_);
return v_res_1006_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(size_t v_sz_1007_, size_t v_i_1008_, lean_object* v_bs_1009_){
_start:
{
uint8_t v___x_1010_; 
v___x_1010_ = lean_usize_dec_lt(v_i_1008_, v_sz_1007_);
if (v___x_1010_ == 0)
{
return v_bs_1009_;
}
else
{
lean_object* v_v_1011_; lean_object* v_name_1012_; lean_object* v___x_1013_; lean_object* v_bs_x27_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; size_t v___x_1017_; size_t v___x_1018_; lean_object* v___x_1019_; 
v_v_1011_ = lean_array_uget_borrowed(v_bs_1009_, v_i_1008_);
v_name_1012_ = lean_ctor_get(v_v_1011_, 1);
lean_inc(v_name_1012_);
v___x_1013_ = lean_unsigned_to_nat(0u);
v_bs_x27_1014_ = lean_array_uset(v_bs_1009_, v_i_1008_, v___x_1013_);
v___x_1015_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1012_, v___x_1010_);
v___x_1016_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1015_);
v___x_1017_ = ((size_t)1ULL);
v___x_1018_ = lean_usize_add(v_i_1008_, v___x_1017_);
v___x_1019_ = lean_array_uset(v_bs_x27_1014_, v_i_1008_, v___x_1016_);
v_i_1008_ = v___x_1018_;
v_bs_1009_ = v___x_1019_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object* v_sz_1021_, lean_object* v_i_1022_, lean_object* v_bs_1023_){
_start:
{
size_t v_sz_boxed_1024_; size_t v_i_boxed_1025_; lean_object* v_res_1026_; 
v_sz_boxed_1024_ = lean_unbox_usize(v_sz_1021_);
lean_dec(v_sz_1021_);
v_i_boxed_1025_ = lean_unbox_usize(v_i_1022_);
lean_dec(v_i_1022_);
v_res_1026_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(v_sz_boxed_1024_, v_i_boxed_1025_, v_bs_1023_);
return v_res_1026_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1(lean_object* v_a_1027_){
_start:
{
size_t v_sz_1028_; size_t v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; 
v_sz_1028_ = lean_array_size(v_a_1027_);
v___x_1029_ = ((size_t)0ULL);
v___x_1030_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(v_sz_1028_, v___x_1029_, v_a_1027_);
v___x_1031_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1031_, 0, v___x_1030_);
return v___x_1031_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0(uint8_t v_fmt_1032_, lean_object* v_a_1033_){
_start:
{
lean_object* v___y_1035_; 
if (v_fmt_1032_ == 0)
{
lean_object* v___x_1042_; lean_object* v___x_1043_; lean_object* v___x_1044_; uint8_t v___x_1045_; 
v___x_1042_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_1043_ = lean_unsigned_to_nat(0u);
v___x_1044_ = lean_array_get_size(v_a_1033_);
v___x_1045_ = lean_nat_dec_lt(v___x_1043_, v___x_1044_);
if (v___x_1045_ == 0)
{
lean_dec_ref(v_a_1033_);
v___y_1035_ = v___x_1042_;
goto v___jp_1034_;
}
else
{
size_t v___x_1046_; size_t v___x_1047_; lean_object* v___x_1048_; 
v___x_1046_ = ((size_t)0ULL);
v___x_1047_ = lean_usize_of_nat(v___x_1044_);
v___x_1048_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(v_a_1033_, v___x_1046_, v___x_1047_, v___x_1042_);
lean_dec_ref(v_a_1033_);
v___y_1035_ = v___x_1048_;
goto v___jp_1034_;
}
}
else
{
lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1049_ = l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1(v_a_1033_);
v___x_1050_ = l_Lean_Json_compress(v___x_1049_);
return v___x_1050_;
}
v___jp_1034_:
{
lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; 
v___x_1036_ = lean_unsigned_to_nat(1u);
v___x_1037_ = lean_unsigned_to_nat(0u);
v___x_1038_ = lean_string_utf8_byte_size(v___y_1035_);
lean_inc_ref(v___y_1035_);
v___x_1039_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1039_, 0, v___y_1035_);
lean_ctor_set(v___x_1039_, 1, v___x_1037_);
lean_ctor_set(v___x_1039_, 2, v___x_1038_);
v___x_1040_ = l_String_Slice_Pos_prevn(v___x_1039_, v___x_1038_, v___x_1036_);
lean_dec_ref_known(v___x_1039_, 3);
v___x_1041_ = lean_string_utf8_extract_fast(v___y_1035_, v___x_1037_, v___x_1040_);
lean_dec(v___x_1040_);
lean_dec_ref(v___y_1035_);
return v___x_1041_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0___boxed(lean_object* v_fmt_1051_, lean_object* v_a_1052_){
_start:
{
uint8_t v_fmt_boxed_1053_; lean_object* v_res_1054_; 
v_fmt_boxed_1053_ = lean_unbox(v_fmt_1051_);
v_res_1054_ = l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0(v_fmt_boxed_1053_, v_a_1052_);
return v_res_1054_;
}
}
static lean_object* _init_l_Lake_Package_defaultModulesFacetConfig___closed__2(void){
_start:
{
uint8_t v___x_1057_; lean_object* v___f_1058_; uint8_t v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; lean_object* v___x_1062_; lean_object* v___x_1063_; 
v___x_1057_ = 1;
v___f_1058_ = ((lean_object*)(l_Lake_Package_defaultModulesFacetConfig___closed__0));
v___x_1059_ = 0;
v___x_1060_ = lean_box(0);
v___x_1061_ = ((lean_object*)(l_Lake_Package_defaultModulesFacetConfig___closed__1));
v___x_1062_ = l_Lake_Package_keyword;
v___x_1063_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
lean_ctor_set(v___x_1063_, 1, v___x_1061_);
lean_ctor_set(v___x_1063_, 2, v___x_1060_);
lean_ctor_set(v___x_1063_, 3, v___f_1058_);
lean_ctor_set_uint8(v___x_1063_, sizeof(void*)*4, v___x_1059_);
lean_ctor_set_uint8(v___x_1063_, sizeof(void*)*4 + 1, v___x_1057_);
return v___x_1063_;
}
}
static lean_object* _init_l_Lake_Package_defaultModulesFacetConfig(void){
_start:
{
lean_object* v___x_1064_; 
v___x_1064_ = lean_obj_once(&l_Lake_Package_defaultModulesFacetConfig___closed__2, &l_Lake_Package_defaultModulesFacetConfig___closed__2_once, _init_l_Lake_Package_defaultModulesFacetConfig___closed__2);
return v___x_1064_;
}
}
static lean_object* _init_l_Lake_Package_transDepsFacetConfig___closed__1(void){
_start:
{
uint8_t v___x_1066_; lean_object* v___f_1067_; uint8_t v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v___x_1066_ = 1;
v___f_1067_ = ((lean_object*)(l_Lake_Package_depsFacetConfig___closed__0));
v___x_1068_ = 0;
v___x_1069_ = lean_box(0);
v___x_1070_ = ((lean_object*)(l_Lake_Package_transDepsFacetConfig___closed__0));
v___x_1071_ = l_Lake_Package_keyword;
v___x_1072_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1072_, 0, v___x_1071_);
lean_ctor_set(v___x_1072_, 1, v___x_1070_);
lean_ctor_set(v___x_1072_, 2, v___x_1069_);
lean_ctor_set(v___x_1072_, 3, v___f_1067_);
lean_ctor_set_uint8(v___x_1072_, sizeof(void*)*4, v___x_1068_);
lean_ctor_set_uint8(v___x_1072_, sizeof(void*)*4 + 1, v___x_1066_);
return v___x_1072_;
}
}
static lean_object* _init_l_Lake_Package_transDepsFacetConfig(void){
_start:
{
lean_object* v___x_1073_; 
v___x_1073_ = lean_obj_once(&l_Lake_Package_transDepsFacetConfig___closed__1, &l_Lake_Package_transDepsFacetConfig___closed__1_once, _init_l_Lake_Package_transDepsFacetConfig___closed__1);
return v___x_1073_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore(lean_object* v_self_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_, lean_object* v_a_1079_, lean_object* v_a_1080_){
_start:
{
lean_object* v_config_1082_; uint8_t v_preferReleaseBuild_1083_; 
v_config_1082_ = lean_ctor_get(v_self_1074_, 6);
v_preferReleaseBuild_1083_ = lean_ctor_get_uint8(v_config_1082_, sizeof(void*)*29 + 2);
if (v_preferReleaseBuild_1083_ == 0)
{
lean_object* v_downloadCacheService_x3f_1084_; 
v_downloadCacheService_x3f_1084_ = lean_ctor_get(v_config_1082_, 12);
lean_inc(v_downloadCacheService_x3f_1084_);
if (!lean_is_scalar(v_downloadCacheService_x3f_1084_))
{
lean_object* v_keyName_1091_; lean_object* v___x_1093_; uint8_t v_isShared_1094_; uint8_t v_isSharedCheck_1102_; 
v_keyName_1091_ = lean_ctor_get(v_self_1074_, 2);
v_isSharedCheck_1102_ = !lean_is_exclusive(v_downloadCacheService_x3f_1084_);
if (v_isSharedCheck_1102_ == 0)
{
lean_object* v_unused_1103_; 
v_unused_1103_ = lean_ctor_get(v_downloadCacheService_x3f_1084_, 0);
lean_dec(v_unused_1103_);
v___x_1093_ = v_downloadCacheService_x3f_1084_;
v_isShared_1094_ = v_isSharedCheck_1102_;
goto v_resetjp_1092_;
}
else
{
lean_dec(v_downloadCacheService_x3f_1084_);
v___x_1093_ = lean_box(0);
v_isShared_1094_ = v_isSharedCheck_1102_;
goto v_resetjp_1092_;
}
v_resetjp_1092_:
{
lean_object* v___x_1095_; lean_object* v___x_1097_; 
v___x_1095_ = l_Lake_Package_optArtifactCacheFacet;
lean_inc(v_keyName_1091_);
if (v_isShared_1094_ == 0)
{
lean_ctor_set(v___x_1093_, 0, v_keyName_1091_);
v___x_1097_ = v___x_1093_;
goto v_reusejp_1096_;
}
else
{
lean_object* v_reuseFailAlloc_1101_; 
v_reuseFailAlloc_1101_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1101_, 0, v_keyName_1091_);
v___x_1097_ = v_reuseFailAlloc_1101_;
goto v_reusejp_1096_;
}
v_reusejp_1096_:
{
lean_object* v___x_1098_; lean_object* v___x_1099_; lean_object* v___x_1100_; 
v___x_1098_ = l_Lake_Package_keyword;
v___x_1099_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1099_, 0, v___x_1097_);
lean_ctor_set(v___x_1099_, 1, v___x_1098_);
lean_ctor_set(v___x_1099_, 2, v_self_1074_);
lean_ctor_set(v___x_1099_, 3, v___x_1095_);
lean_inc_ref(v_a_1079_);
lean_inc_ref(v_a_1078_);
lean_inc(v_a_1077_);
lean_inc(v_a_1076_);
v___x_1100_ = lean_apply_7(v_a_1075_, v___x_1099_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, lean_box(0));
return v___x_1100_;
}
}
}
else
{
lean_object* v_keyName_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1090_; 
v_keyName_1085_ = lean_ctor_get(v_self_1074_, 2);
v___x_1086_ = l_Lake_Package_optReservoirBarrelFacet;
lean_inc(v_keyName_1085_);
v___x_1087_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1087_, 0, v_keyName_1085_);
v___x_1088_ = l_Lake_Package_keyword;
v___x_1089_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1087_);
lean_ctor_set(v___x_1089_, 1, v___x_1088_);
lean_ctor_set(v___x_1089_, 2, v_self_1074_);
lean_ctor_set(v___x_1089_, 3, v___x_1086_);
lean_inc_ref(v_a_1079_);
lean_inc_ref(v_a_1078_);
lean_inc(v_a_1077_);
lean_inc(v_a_1076_);
v___x_1090_ = lean_apply_7(v_a_1075_, v___x_1089_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, lean_box(0));
return v___x_1090_;
}
}
else
{
lean_object* v_keyName_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1108_; lean_object* v___x_1109_; 
v_keyName_1104_ = lean_ctor_get(v_self_1074_, 2);
v___x_1105_ = l_Lake_Package_optGitHubReleaseFacet;
lean_inc(v_keyName_1104_);
v___x_1106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1106_, 0, v_keyName_1104_);
v___x_1107_ = l_Lake_Package_keyword;
v___x_1108_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1108_, 0, v___x_1106_);
lean_ctor_set(v___x_1108_, 1, v___x_1107_);
lean_ctor_set(v___x_1108_, 2, v_self_1074_);
lean_ctor_set(v___x_1108_, 3, v___x_1105_);
lean_inc_ref(v_a_1079_);
lean_inc_ref(v_a_1078_);
lean_inc(v_a_1077_);
lean_inc(v_a_1076_);
v___x_1109_ = lean_apply_7(v_a_1075_, v___x_1108_, v_a_1076_, v_a_1077_, v_a_1078_, v_a_1079_, v_a_1080_, lean_box(0));
return v___x_1109_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore___boxed(lean_object* v_self_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_, lean_object* v_a_1116_, lean_object* v_a_1117_){
_start:
{
lean_object* v_res_1118_; 
v_res_1118_ = l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore(v_self_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_, v_a_1115_, v_a_1116_);
lean_dec_ref(v_a_1115_);
lean_dec_ref(v_a_1114_);
lean_dec(v_a_1113_);
lean_dec(v_a_1112_);
return v_res_1118_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0(uint8_t v_fmt_1121_, uint8_t v_a_1122_){
_start:
{
if (v_fmt_1121_ == 0)
{
if (v_a_1122_ == 0)
{
lean_object* v___x_1123_; 
v___x_1123_ = ((lean_object*)(l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__0));
return v___x_1123_;
}
else
{
lean_object* v___x_1124_; 
v___x_1124_ = ((lean_object*)(l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__1));
return v___x_1124_;
}
}
else
{
lean_object* v___x_1125_; lean_object* v___x_1126_; 
v___x_1125_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1125_, 0, v_a_1122_);
v___x_1126_ = l_Lean_Json_compress(v___x_1125_);
return v___x_1126_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___boxed(lean_object* v_fmt_1127_, lean_object* v_a_1128_){
_start:
{
uint8_t v_fmt_boxed_1129_; uint8_t v_a_boxed_1130_; lean_object* v_res_1131_; 
v_fmt_boxed_1129_ = lean_unbox(v_fmt_1127_);
v_a_boxed_1130_ = lean_unbox(v_a_1128_);
v_res_1131_ = l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0(v_fmt_boxed_1129_, v_a_boxed_1130_);
return v_res_1131_;
}
}
static lean_object* _init_l_Lake_Package_optBuildCacheFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_1134_; uint8_t v___x_1135_; lean_object* v___x_1136_; lean_object* v___f_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; 
v___f_1134_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_1135_ = 1;
v___x_1136_ = l_Lake_instDataKindBool;
v___f_1137_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__0));
v___x_1138_ = l_Lake_Package_keyword;
v___x_1139_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1139_, 0, v___x_1138_);
lean_ctor_set(v___x_1139_, 1, v___f_1137_);
lean_ctor_set(v___x_1139_, 2, v___x_1136_);
lean_ctor_set(v___x_1139_, 3, v___f_1134_);
lean_ctor_set_uint8(v___x_1139_, sizeof(void*)*4, v___x_1135_);
lean_ctor_set_uint8(v___x_1139_, sizeof(void*)*4 + 1, v___x_1135_);
return v___x_1139_;
}
}
static lean_object* _init_l_Lake_Package_optBuildCacheFacetConfig(void){
_start:
{
lean_object* v___x_1140_; 
v___x_1140_ = lean_obj_once(&l_Lake_Package_optBuildCacheFacetConfig___closed__2, &l_Lake_Package_optBuildCacheFacetConfig___closed__2_once, _init_l_Lake_Package_optBuildCacheFacetConfig___closed__2);
return v___x_1140_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(lean_object* v_self_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_){
_start:
{
lean_object* v___y_1152_; lean_object* v___y_1153_; lean_object* v___y_1160_; uint8_t v___y_1161_; lean_object* v___y_1176_; lean_object* v___y_1177_; uint8_t v___y_1178_; lean_object* v___y_1179_; lean_object* v___y_1184_; lean_object* v___y_1185_; lean_object* v___y_1186_; uint8_t v___y_1187_; lean_object* v___y_1188_; lean_object* v_toContext_1193_; lean_object* v_lakeEnv_1194_; lean_object* v_packages_1195_; uint8_t v_noCache_1196_; lean_object* v_enableArtifactCache_x3f_1197_; lean_object* v_toolchain_1198_; lean_object* v___y_1200_; uint8_t v___y_1201_; lean_object* v___y_1202_; uint8_t v___y_1203_; uint8_t v___y_1204_; lean_object* v___y_1205_; uint8_t v_a_1206_; lean_object* v_a_1207_; uint8_t v_a_1210_; lean_object* v_a_1211_; 
v_toContext_1193_ = lean_ctor_get(v_a_1148_, 1);
v_lakeEnv_1194_ = lean_ctor_get(v_toContext_1193_, 0);
v_packages_1195_ = lean_ctor_get(v_toContext_1193_, 4);
v_noCache_1196_ = lean_ctor_get_uint8(v_lakeEnv_1194_, sizeof(void*)*21);
v_enableArtifactCache_x3f_1197_ = lean_ctor_get(v_lakeEnv_1194_, 6);
v_toolchain_1198_ = lean_ctor_get(v_lakeEnv_1194_, 20);
if (v_noCache_1196_ == 0)
{
uint8_t v___x_1234_; 
v___x_1234_ = 1;
v_a_1210_ = v___x_1234_;
v_a_1211_ = v_a_1149_;
goto v___jp_1209_;
}
else
{
uint8_t v___x_1235_; 
v___x_1235_ = 0;
v_a_1210_ = v___x_1235_;
v_a_1211_ = v_a_1149_;
goto v___jp_1209_;
}
v___jp_1151_:
{
lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; 
v___x_1154_ = l_Lake_Package_optBuildCacheFacet;
v___x_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1155_, 0, v___y_1153_);
v___x_1156_ = l_Lake_Package_keyword;
v___x_1157_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1157_, 0, v___x_1155_);
lean_ctor_set(v___x_1157_, 1, v___x_1156_);
lean_ctor_set(v___x_1157_, 2, v_self_1143_);
lean_ctor_set(v___x_1157_, 3, v___x_1154_);
lean_inc_ref(v_a_1148_);
lean_inc_ref(v_a_1147_);
lean_inc(v_a_1146_);
lean_inc(v_a_1145_);
v___x_1158_ = lean_apply_7(v_a_1144_, v___x_1157_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v___y_1152_, lean_box(0));
return v___x_1158_;
}
v___jp_1159_:
{
uint8_t v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; uint8_t v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; 
v___x_1162_ = 1;
v___x_1163_ = lean_box(0);
v___x_1164_ = lean_unsigned_to_nat(0u);
v___x_1165_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_1166_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_1167_ = 0;
v___x_1168_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_1169_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_1169_, 0, v___x_1165_);
lean_ctor_set(v___x_1169_, 1, v___x_1168_);
lean_ctor_set(v___x_1169_, 2, v___x_1164_);
lean_ctor_set_uint8(v___x_1169_, sizeof(void*)*3, v___x_1167_);
lean_ctor_set_uint8(v___x_1169_, sizeof(void*)*3 + 1, v___y_1161_);
lean_ctor_set_uint8(v___x_1169_, sizeof(void*)*3 + 2, v___y_1161_);
v___x_1170_ = lean_box(v___x_1162_);
v___x_1171_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___x_1169_);
v___x_1172_ = lean_task_pure(v___x_1171_);
v___x_1173_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1173_, 0, v___x_1172_);
lean_ctor_set(v___x_1173_, 1, v___x_1163_);
lean_ctor_set(v___x_1173_, 2, v___x_1166_);
lean_ctor_set_uint8(v___x_1173_, sizeof(void*)*3, v___y_1161_);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v___x_1173_);
lean_ctor_set(v___x_1174_, 1, v___y_1160_);
return v___x_1174_;
}
v___jp_1175_:
{
lean_object* v___x_1180_; lean_object* v___x_1181_; uint8_t v___x_1182_; 
v___x_1180_ = lean_string_utf8_byte_size(v___y_1176_);
v___x_1181_ = lean_unsigned_to_nat(0u);
v___x_1182_ = lean_nat_dec_eq(v___x_1180_, v___x_1181_);
if (v___x_1182_ == 0)
{
v___y_1152_ = v___y_1177_;
v___y_1153_ = v___y_1179_;
goto v___jp_1151_;
}
else
{
lean_dec(v___y_1179_);
lean_dec_ref(v_a_1144_);
lean_dec_ref(v_self_1143_);
v___y_1160_ = v___y_1177_;
v___y_1161_ = v___y_1178_;
goto v___jp_1159_;
}
}
v___jp_1183_:
{
if (v___y_1187_ == 0)
{
lean_object* v___x_1189_; uint8_t v___x_1190_; 
v___x_1189_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__0));
v___x_1190_ = lean_string_dec_eq(v___y_1185_, v___x_1189_);
if (v___x_1190_ == 0)
{
lean_object* v___x_1191_; uint8_t v___x_1192_; 
v___x_1191_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__1));
v___x_1192_ = lean_string_dec_eq(v___y_1185_, v___x_1191_);
lean_dec_ref(v___y_1185_);
if (v___x_1192_ == 0)
{
lean_dec(v___y_1188_);
lean_dec_ref(v_a_1144_);
lean_dec_ref(v_self_1143_);
v___y_1160_ = v___y_1186_;
v___y_1161_ = v___x_1192_;
goto v___jp_1159_;
}
else
{
v___y_1176_ = v___y_1184_;
v___y_1177_ = v___y_1186_;
v___y_1178_ = v___y_1187_;
v___y_1179_ = v___y_1188_;
goto v___jp_1175_;
}
}
else
{
lean_dec_ref(v___y_1185_);
v___y_1176_ = v___y_1184_;
v___y_1177_ = v___y_1186_;
v___y_1178_ = v___y_1187_;
v___y_1179_ = v___y_1188_;
goto v___jp_1175_;
}
}
else
{
lean_dec_ref(v___y_1185_);
v___y_1152_ = v___y_1186_;
v___y_1153_ = v___y_1188_;
goto v___jp_1151_;
}
}
v___jp_1199_:
{
if (v___y_1201_ == 0)
{
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1200_);
lean_dec_ref(v_a_1144_);
lean_dec_ref(v_self_1143_);
v___y_1160_ = v_a_1207_;
v___y_1161_ = v___y_1201_;
goto v___jp_1159_;
}
else
{
if (v___y_1203_ == 0)
{
if (!lean_is_scalar(v___y_1200_))
{
lean_dec_ref_known(v___y_1200_, 1);
if (v_a_1206_ == 0)
{
v___y_1184_ = v_toolchain_1198_;
v___y_1185_ = v___y_1202_;
v___y_1186_ = v_a_1207_;
v___y_1187_ = v___y_1204_;
v___y_1188_ = v___y_1205_;
goto v___jp_1183_;
}
else
{
lean_dec_ref(v___y_1202_);
v___y_1152_ = v_a_1207_;
v___y_1153_ = v___y_1205_;
goto v___jp_1151_;
}
}
else
{
v___y_1184_ = v_toolchain_1198_;
v___y_1185_ = v___y_1202_;
v___y_1186_ = v_a_1207_;
v___y_1187_ = v___y_1204_;
v___y_1188_ = v___y_1205_;
goto v___jp_1183_;
}
}
else
{
uint8_t v___x_1208_; 
lean_dec(v___y_1205_);
lean_dec_ref(v___y_1202_);
lean_dec(v___y_1200_);
lean_dec_ref(v_a_1144_);
lean_dec_ref(v_self_1143_);
v___x_1208_ = 0;
v___y_1160_ = v_a_1207_;
v___y_1161_ = v___x_1208_;
goto v___jp_1159_;
}
}
}
v___jp_1209_:
{
lean_object* v_config_1212_; lean_object* v_keyName_1213_; lean_object* v_dir_1214_; lean_object* v_scope_1215_; lean_object* v_buildDir_1216_; uint8_t v_preferReleaseBuild_1217_; lean_object* v_downloadCacheService_x3f_1218_; lean_object* v_enableArtifactCache_x3f_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; uint8_t v___x_1222_; 
v_config_1212_ = lean_ctor_get(v_self_1143_, 6);
v_keyName_1213_ = lean_ctor_get(v_self_1143_, 2);
v_dir_1214_ = lean_ctor_get(v_self_1143_, 4);
v_scope_1215_ = lean_ctor_get(v_self_1143_, 10);
v_buildDir_1216_ = lean_ctor_get(v_config_1212_, 5);
v_preferReleaseBuild_1217_ = lean_ctor_get_uint8(v_config_1212_, sizeof(void*)*29 + 2);
v_downloadCacheService_x3f_1218_ = lean_ctor_get(v_config_1212_, 12);
v_enableArtifactCache_x3f_1219_ = lean_ctor_get(v_config_1212_, 25);
lean_inc_ref(v_buildDir_1216_);
v___x_1220_ = l_System_FilePath_normalize(v_buildDir_1216_);
lean_inc_ref(v_dir_1214_);
v___x_1221_ = l_Lake_joinRelative(v_dir_1214_, v___x_1220_);
v___x_1222_ = l_System_FilePath_pathExists(v___x_1221_);
lean_dec_ref(v___x_1221_);
if (!lean_is_scalar(v_enableArtifactCache_x3f_1219_))
{
lean_object* v_val_1232_; uint8_t v___x_1233_; 
v_val_1232_ = lean_ctor_get(v_enableArtifactCache_x3f_1219_, 0);
v___x_1233_ = lean_unbox(v_val_1232_);
lean_inc(v_keyName_1213_);
lean_inc_ref(v_scope_1215_);
lean_inc(v_downloadCacheService_x3f_1218_);
v___y_1200_ = v_downloadCacheService_x3f_1218_;
v___y_1201_ = v_a_1210_;
v___y_1202_ = v_scope_1215_;
v___y_1203_ = v___x_1222_;
v___y_1204_ = v_preferReleaseBuild_1217_;
v___y_1205_ = v_keyName_1213_;
v_a_1206_ = v___x_1233_;
v_a_1207_ = v_a_1211_;
goto v___jp_1199_;
}
else
{
if (!lean_is_scalar(v_enableArtifactCache_x3f_1197_))
{
lean_object* v_val_1230_; uint8_t v___x_1231_; 
v_val_1230_ = lean_ctor_get(v_enableArtifactCache_x3f_1197_, 0);
v___x_1231_ = lean_unbox(v_val_1230_);
lean_inc(v_keyName_1213_);
lean_inc_ref(v_scope_1215_);
lean_inc(v_downloadCacheService_x3f_1218_);
v___y_1200_ = v_downloadCacheService_x3f_1218_;
v___y_1201_ = v_a_1210_;
v___y_1202_ = v_scope_1215_;
v___y_1203_ = v___x_1222_;
v___y_1204_ = v_preferReleaseBuild_1217_;
v___y_1205_ = v_keyName_1213_;
v_a_1206_ = v___x_1231_;
v_a_1207_ = v_a_1211_;
goto v___jp_1199_;
}
else
{
lean_object* v___x_1223_; lean_object* v___x_1224_; lean_object* v_config_1225_; lean_object* v_enableArtifactCache_x3f_1226_; 
v___x_1223_ = lean_unsigned_to_nat(0u);
v___x_1224_ = lean_array_fget_borrowed(v_packages_1195_, v___x_1223_);
v_config_1225_ = lean_ctor_get(v___x_1224_, 6);
v_enableArtifactCache_x3f_1226_ = lean_ctor_get(v_config_1225_, 25);
if (!lean_is_scalar(v_enableArtifactCache_x3f_1226_))
{
lean_object* v_val_1228_; uint8_t v___x_1229_; 
v_val_1228_ = lean_ctor_get(v_enableArtifactCache_x3f_1226_, 0);
v___x_1229_ = lean_unbox(v_val_1228_);
lean_inc(v_keyName_1213_);
lean_inc_ref(v_scope_1215_);
lean_inc(v_downloadCacheService_x3f_1218_);
v___y_1200_ = v_downloadCacheService_x3f_1218_;
v___y_1201_ = v_a_1210_;
v___y_1202_ = v_scope_1215_;
v___y_1203_ = v___x_1222_;
v___y_1204_ = v_preferReleaseBuild_1217_;
v___y_1205_ = v_keyName_1213_;
v_a_1206_ = v___x_1229_;
v_a_1207_ = v_a_1211_;
goto v___jp_1199_;
}
else
{
uint8_t v___x_1227_; 
v___x_1227_ = 0;
lean_inc(v_keyName_1213_);
lean_inc_ref(v_scope_1215_);
lean_inc(v_downloadCacheService_x3f_1218_);
v___y_1200_ = v_downloadCacheService_x3f_1218_;
v___y_1201_ = v_a_1210_;
v___y_1202_ = v_scope_1215_;
v___y_1203_ = v___x_1222_;
v___y_1204_ = v_preferReleaseBuild_1217_;
v___y_1205_ = v_keyName_1213_;
v_a_1206_ = v___x_1227_;
v_a_1207_ = v_a_1211_;
goto v___jp_1199_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___boxed(lean_object* v_self_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_, lean_object* v_a_1242_, lean_object* v_a_1243_){
_start:
{
lean_object* v_res_1244_; 
v_res_1244_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_, v_a_1241_, v_a_1242_);
lean_dec_ref(v_a_1241_);
lean_dec_ref(v_a_1240_);
lean_dec(v_a_1239_);
lean_dec(v_a_1238_);
return v_res_1244_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg(lean_object* v_self_1249_, lean_object* v_facet_1250_, lean_object* v_a_1251_, lean_object* v_a_1252_){
_start:
{
lean_object* v_toBuildConfig_1254_; uint8_t v_verbosity_1255_; lean_object* v___x_1256_; lean_object* v___x_1257_; lean_object* v___x_1258_; uint8_t v___x_1259_; 
v_toBuildConfig_1254_ = lean_ctor_get(v_a_1251_, 0);
v_verbosity_1255_ = lean_ctor_get_uint8(v_toBuildConfig_1254_, sizeof(void*)*6 + 4);
v___x_1256_ = lean_box(v_verbosity_1255_);
v___x_1257_ = lean_obj_tag_nat(v___x_1256_);
lean_dec(v___x_1256_);
v___x_1258_ = lean_unsigned_to_nat(2u);
v___x_1259_ = lean_nat_dec_eq(v___x_1257_, v___x_1258_);
if (v___x_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1261_; 
lean_dec(v_facet_1250_);
lean_dec_ref(v_self_1249_);
v___x_1260_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1260_);
lean_ctor_set(v___x_1261_, 1, v_a_1252_);
return v___x_1261_;
}
else
{
lean_object* v_baseName_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; 
v_baseName_1262_ = lean_ctor_get(v_self_1249_, 1);
lean_inc(v_baseName_1262_);
lean_dec_ref(v_self_1249_);
v___x_1263_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1264_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1262_, v___x_1259_);
v___x_1265_ = lean_string_append(v___x_1263_, v___x_1264_);
lean_dec_ref(v___x_1264_);
v___x_1266_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1267_ = lean_string_append(v___x_1265_, v___x_1266_);
v___x_1268_ = l_Lake_Name_eraseHead(v_facet_1250_);
v___x_1269_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1268_, v___x_1259_);
v___x_1270_ = lean_string_append(v___x_1267_, v___x_1269_);
lean_dec_ref(v___x_1269_);
v___x_1271_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1272_ = lean_string_append(v___x_1270_, v___x_1271_);
v___x_1273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1273_, 0, v___x_1272_);
lean_ctor_set(v___x_1273_, 1, v_a_1252_);
return v___x_1273_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___boxed(lean_object* v_self_1274_, lean_object* v_facet_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_, lean_object* v_a_1278_){
_start:
{
lean_object* v_res_1279_; 
v_res_1279_ = l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg(v_self_1274_, v_facet_1275_, v_a_1276_, v_a_1277_);
lean_dec_ref(v_a_1276_);
return v_res_1279_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails(lean_object* v_self_1280_, lean_object* v_facet_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_, lean_object* v_a_1286_, lean_object* v_a_1287_){
_start:
{
lean_object* v_toBuildConfig_1289_; uint8_t v_verbosity_1290_; lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; uint8_t v___x_1294_; 
v_toBuildConfig_1289_ = lean_ctor_get(v_a_1286_, 0);
v_verbosity_1290_ = lean_ctor_get_uint8(v_toBuildConfig_1289_, sizeof(void*)*6 + 4);
v___x_1291_ = lean_box(v_verbosity_1290_);
v___x_1292_ = lean_obj_tag_nat(v___x_1291_);
lean_dec(v___x_1291_);
v___x_1293_ = lean_unsigned_to_nat(2u);
v___x_1294_ = lean_nat_dec_eq(v___x_1292_, v___x_1293_);
if (v___x_1294_ == 0)
{
lean_object* v___x_1295_; lean_object* v___x_1296_; 
lean_dec(v_facet_1281_);
lean_dec_ref(v_self_1280_);
v___x_1295_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v___x_1296_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1296_, 0, v___x_1295_);
lean_ctor_set(v___x_1296_, 1, v_a_1287_);
return v___x_1296_;
}
else
{
lean_object* v_baseName_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; lean_object* v___x_1307_; lean_object* v___x_1308_; 
v_baseName_1297_ = lean_ctor_get(v_self_1280_, 1);
lean_inc(v_baseName_1297_);
lean_dec_ref(v_self_1280_);
v___x_1298_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1299_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1297_, v___x_1294_);
v___x_1300_ = lean_string_append(v___x_1298_, v___x_1299_);
lean_dec_ref(v___x_1299_);
v___x_1301_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1302_ = lean_string_append(v___x_1300_, v___x_1301_);
v___x_1303_ = l_Lake_Name_eraseHead(v_facet_1281_);
v___x_1304_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1303_, v___x_1294_);
v___x_1305_ = lean_string_append(v___x_1302_, v___x_1304_);
lean_dec_ref(v___x_1304_);
v___x_1306_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1307_ = lean_string_append(v___x_1305_, v___x_1306_);
v___x_1308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1308_, 0, v___x_1307_);
lean_ctor_set(v___x_1308_, 1, v_a_1287_);
return v___x_1308_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___boxed(lean_object* v_self_1309_, lean_object* v_facet_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_, lean_object* v_a_1316_, lean_object* v_a_1317_){
_start:
{
lean_object* v_res_1318_; 
v_res_1318_ = l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails(v_self_1309_, v_facet_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_, v_a_1315_, v_a_1316_);
lean_dec_ref(v_a_1315_);
lean_dec_ref(v_a_1314_);
lean_dec(v_a_1313_);
lean_dec(v_a_1312_);
lean_dec_ref(v_a_1311_);
return v_res_1318_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1322_ = l_Lake_Package_optReservoirBarrelFacet;
v___x_1323_ = l_Lake_Name_eraseHead(v___x_1322_);
return v___x_1323_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = l_Lake_Package_optArtifactCacheFacet;
v___x_1325_ = l_Lake_Name_eraseHead(v___x_1324_);
return v___x_1325_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1326_; lean_object* v___x_1327_; 
v___x_1326_ = l_Lake_Package_optGitHubReleaseFacet;
v___x_1327_ = l_Lake_Name_eraseHead(v___x_1326_);
return v___x_1327_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0(lean_object* v_self_1328_, uint8_t v_success_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_){
_start:
{
lean_object* v_a_1338_; lean_object* v_a_1339_; lean_object* v_a_1361_; lean_object* v_a_1362_; lean_object* v_a_1384_; lean_object* v_a_1385_; 
if (v_success_1329_ == 0)
{
lean_object* v_config_1406_; uint8_t v_preferReleaseBuild_1407_; 
v_config_1406_ = lean_ctor_get(v_self_1328_, 6);
v_preferReleaseBuild_1407_ = lean_ctor_get_uint8(v_config_1406_, sizeof(void*)*29 + 2);
if (v_preferReleaseBuild_1407_ == 0)
{
lean_object* v_downloadCacheService_x3f_1408_; 
v_downloadCacheService_x3f_1408_ = lean_ctor_get(v_config_1406_, 12);
if (!lean_is_scalar(v_downloadCacheService_x3f_1408_))
{
lean_object* v_toBuildConfig_1427_; lean_object* v_baseName_1428_; uint8_t v_verbosity_1429_; lean_object* v___x_1430_; lean_object* v___x_1431_; lean_object* v___x_1432_; uint8_t v___x_1433_; 
v_toBuildConfig_1427_ = lean_ctor_get(v___y_1334_, 0);
v_baseName_1428_ = lean_ctor_get(v_self_1328_, 1);
lean_inc(v_baseName_1428_);
lean_dec_ref(v_self_1328_);
v_verbosity_1429_ = lean_ctor_get_uint8(v_toBuildConfig_1427_, sizeof(void*)*6 + 4);
v___x_1430_ = lean_box(v_verbosity_1429_);
v___x_1431_ = lean_obj_tag_nat(v___x_1430_);
lean_dec(v___x_1430_);
v___x_1432_ = lean_unsigned_to_nat(2u);
v___x_1433_ = lean_nat_dec_eq(v___x_1431_, v___x_1432_);
if (v___x_1433_ == 0)
{
lean_object* v___x_1434_; 
lean_dec(v_baseName_1428_);
v___x_1434_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_1361_ = v___x_1434_;
v_a_1362_ = v___y_1335_;
goto v___jp_1360_;
}
else
{
lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v___x_1435_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1436_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1428_, v___x_1433_);
v___x_1437_ = lean_string_append(v___x_1435_, v___x_1436_);
lean_dec_ref(v___x_1436_);
v___x_1438_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1439_ = lean_string_append(v___x_1437_, v___x_1438_);
v___x_1440_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4, &l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4_once, _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4);
v___x_1441_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1440_, v___x_1433_);
v___x_1442_ = lean_string_append(v___x_1439_, v___x_1441_);
lean_dec_ref(v___x_1441_);
v___x_1443_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1444_ = lean_string_append(v___x_1442_, v___x_1443_);
v_a_1361_ = v___x_1444_;
v_a_1362_ = v___y_1335_;
goto v___jp_1360_;
}
}
else
{
lean_object* v_toBuildConfig_1409_; lean_object* v_baseName_1410_; uint8_t v_verbosity_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; uint8_t v___x_1415_; 
v_toBuildConfig_1409_ = lean_ctor_get(v___y_1334_, 0);
v_baseName_1410_ = lean_ctor_get(v_self_1328_, 1);
lean_inc(v_baseName_1410_);
lean_dec_ref(v_self_1328_);
v_verbosity_1411_ = lean_ctor_get_uint8(v_toBuildConfig_1409_, sizeof(void*)*6 + 4);
v___x_1412_ = lean_box(v_verbosity_1411_);
v___x_1413_ = lean_obj_tag_nat(v___x_1412_);
lean_dec(v___x_1412_);
v___x_1414_ = lean_unsigned_to_nat(2u);
v___x_1415_ = lean_nat_dec_eq(v___x_1413_, v___x_1414_);
if (v___x_1415_ == 0)
{
lean_object* v___x_1416_; 
lean_dec(v_baseName_1410_);
v___x_1416_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_1338_ = v___x_1416_;
v_a_1339_ = v___y_1335_;
goto v___jp_1337_;
}
else
{
lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; 
v___x_1417_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1418_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1410_, v___x_1415_);
v___x_1419_ = lean_string_append(v___x_1417_, v___x_1418_);
lean_dec_ref(v___x_1418_);
v___x_1420_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1421_ = lean_string_append(v___x_1419_, v___x_1420_);
v___x_1422_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3);
v___x_1423_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1422_, v___x_1415_);
v___x_1424_ = lean_string_append(v___x_1421_, v___x_1423_);
lean_dec_ref(v___x_1423_);
v___x_1425_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1426_ = lean_string_append(v___x_1424_, v___x_1425_);
v_a_1338_ = v___x_1426_;
v_a_1339_ = v___y_1335_;
goto v___jp_1337_;
}
}
}
else
{
lean_object* v_toBuildConfig_1445_; lean_object* v_baseName_1446_; uint8_t v_verbosity_1447_; lean_object* v___x_1448_; lean_object* v___x_1449_; lean_object* v___x_1450_; uint8_t v___x_1451_; 
v_toBuildConfig_1445_ = lean_ctor_get(v___y_1334_, 0);
v_baseName_1446_ = lean_ctor_get(v_self_1328_, 1);
lean_inc(v_baseName_1446_);
lean_dec_ref(v_self_1328_);
v_verbosity_1447_ = lean_ctor_get_uint8(v_toBuildConfig_1445_, sizeof(void*)*6 + 4);
v___x_1448_ = lean_box(v_verbosity_1447_);
v___x_1449_ = lean_obj_tag_nat(v___x_1448_);
lean_dec(v___x_1448_);
v___x_1450_ = lean_unsigned_to_nat(2u);
v___x_1451_ = lean_nat_dec_eq(v___x_1449_, v___x_1450_);
if (v___x_1451_ == 0)
{
lean_object* v___x_1452_; 
lean_dec(v_baseName_1446_);
v___x_1452_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_1384_ = v___x_1452_;
v_a_1385_ = v___y_1335_;
goto v___jp_1383_;
}
else
{
lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; lean_object* v___x_1461_; lean_object* v___x_1462_; 
v___x_1453_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1454_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1446_, v___x_1451_);
v___x_1455_ = lean_string_append(v___x_1453_, v___x_1454_);
lean_dec_ref(v___x_1454_);
v___x_1456_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1457_ = lean_string_append(v___x_1455_, v___x_1456_);
v___x_1458_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5, &l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5_once, _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5);
v___x_1459_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1458_, v___x_1451_);
v___x_1460_ = lean_string_append(v___x_1457_, v___x_1459_);
lean_dec_ref(v___x_1459_);
v___x_1461_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1462_ = lean_string_append(v___x_1460_, v___x_1461_);
v_a_1384_ = v___x_1462_;
v_a_1385_ = v___y_1335_;
goto v___jp_1383_;
}
}
}
else
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
lean_dec_ref(v_self_1328_);
v___x_1463_ = lean_box(0);
v___x_1464_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1464_, 0, v___x_1463_);
lean_ctor_set(v___x_1464_, 1, v___y_1335_);
return v___x_1464_;
}
v___jp_1337_:
{
lean_object* v_log_1340_; uint8_t v_action_1341_; uint8_t v_wantsRebuild_1342_; uint8_t v_canceled_1343_; lean_object* v_trace_1344_; lean_object* v_buildTime_1345_; lean_object* v___x_1347_; uint8_t v_isShared_1348_; uint8_t v_isSharedCheck_1359_; 
v_log_1340_ = lean_ctor_get(v_a_1339_, 0);
v_action_1341_ = lean_ctor_get_uint8(v_a_1339_, sizeof(void*)*3);
v_wantsRebuild_1342_ = lean_ctor_get_uint8(v_a_1339_, sizeof(void*)*3 + 1);
v_canceled_1343_ = lean_ctor_get_uint8(v_a_1339_, sizeof(void*)*3 + 2);
v_trace_1344_ = lean_ctor_get(v_a_1339_, 1);
v_buildTime_1345_ = lean_ctor_get(v_a_1339_, 2);
v_isSharedCheck_1359_ = !lean_is_exclusive(v_a_1339_);
if (v_isSharedCheck_1359_ == 0)
{
v___x_1347_ = v_a_1339_;
v_isShared_1348_ = v_isSharedCheck_1359_;
goto v_resetjp_1346_;
}
else
{
lean_inc(v_buildTime_1345_);
lean_inc(v_trace_1344_);
lean_inc(v_log_1340_);
lean_dec(v_a_1339_);
v___x_1347_ = lean_box(0);
v_isShared_1348_ = v_isSharedCheck_1359_;
goto v_resetjp_1346_;
}
v_resetjp_1346_:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; uint8_t v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1356_; 
v___x_1349_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__0));
v___x_1350_ = lean_string_append(v___x_1349_, v_a_1338_);
lean_dec_ref(v_a_1338_);
v___x_1351_ = 0;
v___x_1352_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1352_, 0, v___x_1350_);
lean_ctor_set_uint8(v___x_1352_, sizeof(void*)*1, v___x_1351_);
v___x_1353_ = lean_box(0);
v___x_1354_ = lean_array_push(v_log_1340_, v___x_1352_);
if (v_isShared_1348_ == 0)
{
lean_ctor_set(v___x_1347_, 0, v___x_1354_);
v___x_1356_ = v___x_1347_;
goto v_reusejp_1355_;
}
else
{
lean_object* v_reuseFailAlloc_1358_; 
v_reuseFailAlloc_1358_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1358_, 0, v___x_1354_);
lean_ctor_set(v_reuseFailAlloc_1358_, 1, v_trace_1344_);
lean_ctor_set(v_reuseFailAlloc_1358_, 2, v_buildTime_1345_);
lean_ctor_set_uint8(v_reuseFailAlloc_1358_, sizeof(void*)*3, v_action_1341_);
lean_ctor_set_uint8(v_reuseFailAlloc_1358_, sizeof(void*)*3 + 1, v_wantsRebuild_1342_);
lean_ctor_set_uint8(v_reuseFailAlloc_1358_, sizeof(void*)*3 + 2, v_canceled_1343_);
v___x_1356_ = v_reuseFailAlloc_1358_;
goto v_reusejp_1355_;
}
v_reusejp_1355_:
{
lean_object* v___x_1357_; 
v___x_1357_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1357_, 0, v___x_1353_);
lean_ctor_set(v___x_1357_, 1, v___x_1356_);
return v___x_1357_;
}
}
}
v___jp_1360_:
{
lean_object* v_log_1363_; uint8_t v_action_1364_; uint8_t v_wantsRebuild_1365_; uint8_t v_canceled_1366_; lean_object* v_trace_1367_; lean_object* v_buildTime_1368_; lean_object* v___x_1370_; uint8_t v_isShared_1371_; uint8_t v_isSharedCheck_1382_; 
v_log_1363_ = lean_ctor_get(v_a_1362_, 0);
v_action_1364_ = lean_ctor_get_uint8(v_a_1362_, sizeof(void*)*3);
v_wantsRebuild_1365_ = lean_ctor_get_uint8(v_a_1362_, sizeof(void*)*3 + 1);
v_canceled_1366_ = lean_ctor_get_uint8(v_a_1362_, sizeof(void*)*3 + 2);
v_trace_1367_ = lean_ctor_get(v_a_1362_, 1);
v_buildTime_1368_ = lean_ctor_get(v_a_1362_, 2);
v_isSharedCheck_1382_ = !lean_is_exclusive(v_a_1362_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1370_ = v_a_1362_;
v_isShared_1371_ = v_isSharedCheck_1382_;
goto v_resetjp_1369_;
}
else
{
lean_inc(v_buildTime_1368_);
lean_inc(v_trace_1367_);
lean_inc(v_log_1363_);
lean_dec(v_a_1362_);
v___x_1370_ = lean_box(0);
v_isShared_1371_ = v_isSharedCheck_1382_;
goto v_resetjp_1369_;
}
v_resetjp_1369_:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; uint8_t v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1379_; 
v___x_1372_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__1));
v___x_1373_ = lean_string_append(v___x_1372_, v_a_1361_);
lean_dec_ref(v_a_1361_);
v___x_1374_ = 0;
v___x_1375_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1375_, 0, v___x_1373_);
lean_ctor_set_uint8(v___x_1375_, sizeof(void*)*1, v___x_1374_);
v___x_1376_ = lean_box(0);
v___x_1377_ = lean_array_push(v_log_1363_, v___x_1375_);
if (v_isShared_1371_ == 0)
{
lean_ctor_set(v___x_1370_, 0, v___x_1377_);
v___x_1379_ = v___x_1370_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v___x_1377_);
lean_ctor_set(v_reuseFailAlloc_1381_, 1, v_trace_1367_);
lean_ctor_set(v_reuseFailAlloc_1381_, 2, v_buildTime_1368_);
lean_ctor_set_uint8(v_reuseFailAlloc_1381_, sizeof(void*)*3, v_action_1364_);
lean_ctor_set_uint8(v_reuseFailAlloc_1381_, sizeof(void*)*3 + 1, v_wantsRebuild_1365_);
lean_ctor_set_uint8(v_reuseFailAlloc_1381_, sizeof(void*)*3 + 2, v_canceled_1366_);
v___x_1379_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1380_; 
v___x_1380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1380_, 0, v___x_1376_);
lean_ctor_set(v___x_1380_, 1, v___x_1379_);
return v___x_1380_;
}
}
}
v___jp_1383_:
{
lean_object* v_log_1386_; uint8_t v_action_1387_; uint8_t v_wantsRebuild_1388_; uint8_t v_canceled_1389_; lean_object* v_trace_1390_; lean_object* v_buildTime_1391_; lean_object* v___x_1393_; uint8_t v_isShared_1394_; uint8_t v_isSharedCheck_1405_; 
v_log_1386_ = lean_ctor_get(v_a_1385_, 0);
v_action_1387_ = lean_ctor_get_uint8(v_a_1385_, sizeof(void*)*3);
v_wantsRebuild_1388_ = lean_ctor_get_uint8(v_a_1385_, sizeof(void*)*3 + 1);
v_canceled_1389_ = lean_ctor_get_uint8(v_a_1385_, sizeof(void*)*3 + 2);
v_trace_1390_ = lean_ctor_get(v_a_1385_, 1);
v_buildTime_1391_ = lean_ctor_get(v_a_1385_, 2);
v_isSharedCheck_1405_ = !lean_is_exclusive(v_a_1385_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1393_ = v_a_1385_;
v_isShared_1394_ = v_isSharedCheck_1405_;
goto v_resetjp_1392_;
}
else
{
lean_inc(v_buildTime_1391_);
lean_inc(v_trace_1390_);
lean_inc(v_log_1386_);
lean_dec(v_a_1385_);
v___x_1393_ = lean_box(0);
v_isShared_1394_ = v_isSharedCheck_1405_;
goto v_resetjp_1392_;
}
v_resetjp_1392_:
{
lean_object* v___x_1395_; lean_object* v___x_1396_; uint8_t v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1399_; lean_object* v___x_1400_; lean_object* v___x_1402_; 
v___x_1395_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__2));
v___x_1396_ = lean_string_append(v___x_1395_, v_a_1384_);
lean_dec_ref(v_a_1384_);
v___x_1397_ = 2;
v___x_1398_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1398_, 0, v___x_1396_);
lean_ctor_set_uint8(v___x_1398_, sizeof(void*)*1, v___x_1397_);
v___x_1399_ = lean_box(0);
v___x_1400_ = lean_array_push(v_log_1386_, v___x_1398_);
if (v_isShared_1394_ == 0)
{
lean_ctor_set(v___x_1393_, 0, v___x_1400_);
v___x_1402_ = v___x_1393_;
goto v_reusejp_1401_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1400_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v_trace_1390_);
lean_ctor_set(v_reuseFailAlloc_1404_, 2, v_buildTime_1391_);
lean_ctor_set_uint8(v_reuseFailAlloc_1404_, sizeof(void*)*3, v_action_1387_);
lean_ctor_set_uint8(v_reuseFailAlloc_1404_, sizeof(void*)*3 + 1, v_wantsRebuild_1388_);
lean_ctor_set_uint8(v_reuseFailAlloc_1404_, sizeof(void*)*3 + 2, v_canceled_1389_);
v___x_1402_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1401_;
}
v_reusejp_1401_:
{
lean_object* v___x_1403_; 
v___x_1403_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1403_, 0, v___x_1399_);
lean_ctor_set(v___x_1403_, 1, v___x_1402_);
return v___x_1403_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___boxed(lean_object* v_self_1465_, lean_object* v_success_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_){
_start:
{
uint8_t v_success_boxed_1474_; lean_object* v_res_1475_; 
v_success_boxed_1474_ = lean_unbox(v_success_1466_);
v_res_1475_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0(v_self_1465_, v_success_boxed_1474_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_);
lean_dec_ref(v___y_1471_);
lean_dec_ref(v___y_1470_);
lean_dec(v___y_1469_);
lean_dec(v___y_1468_);
lean_dec_ref(v___y_1467_);
return v_res_1475_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(lean_object* v_self_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_, lean_object* v_a_1481_, lean_object* v_a_1482_){
_start:
{
lean_object* v___f_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; 
lean_inc_ref(v_self_1476_);
v___f_1484_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___boxed), 9, 1);
lean_closure_set(v___f_1484_, 0, v_self_1476_);
v___x_1485_ = l_Lake_instDataKindUnit;
lean_inc_ref(v_a_1477_);
v___x_1486_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v_a_1482_);
if (lean_ptr_tag(v___x_1486_) == 0)
{
lean_object* v_a_1487_; lean_object* v_a_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1499_; 
v_a_1487_ = lean_ctor_get(v___x_1486_, 0);
v_a_1488_ = lean_ctor_get(v___x_1486_, 1);
v_isSharedCheck_1499_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1499_ == 0)
{
v___x_1490_ = v___x_1486_;
v_isShared_1491_ = v_isSharedCheck_1499_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_a_1488_);
lean_inc(v_a_1487_);
lean_dec(v___x_1486_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1499_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1492_; uint8_t v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1497_; 
v___x_1492_ = lean_unsigned_to_nat(0u);
v___x_1493_ = 0;
v___x_1494_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_1495_ = l_Lake_Job_mapM___redArg(v___x_1485_, v_a_1487_, v___f_1484_, v___x_1492_, v___x_1493_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_, v_a_1481_, v___x_1494_);
if (v_isShared_1491_ == 0)
{
lean_ctor_set(v___x_1490_, 0, v___x_1495_);
v___x_1497_ = v___x_1490_;
goto v_reusejp_1496_;
}
else
{
lean_object* v_reuseFailAlloc_1498_; 
v_reuseFailAlloc_1498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1498_, 0, v___x_1495_);
lean_ctor_set(v_reuseFailAlloc_1498_, 1, v_a_1488_);
v___x_1497_ = v_reuseFailAlloc_1498_;
goto v_reusejp_1496_;
}
v_reusejp_1496_:
{
return v___x_1497_;
}
}
}
else
{
lean_object* v_a_1500_; lean_object* v_a_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1508_; 
lean_dec_ref(v___f_1484_);
lean_dec_ref(v_a_1477_);
v_a_1500_ = lean_ctor_get(v___x_1486_, 0);
v_a_1501_ = lean_ctor_get(v___x_1486_, 1);
v_isSharedCheck_1508_ = !lean_is_exclusive(v___x_1486_);
if (v_isSharedCheck_1508_ == 0)
{
v___x_1503_ = v___x_1486_;
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_a_1501_);
lean_inc(v_a_1500_);
lean_dec(v___x_1486_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1508_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1506_; 
if (v_isShared_1504_ == 0)
{
v___x_1506_ = v___x_1503_;
goto v_reusejp_1505_;
}
else
{
lean_object* v_reuseFailAlloc_1507_; 
v_reuseFailAlloc_1507_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1507_, 0, v_a_1500_);
lean_ctor_set(v_reuseFailAlloc_1507_, 1, v_a_1501_);
v___x_1506_ = v_reuseFailAlloc_1507_;
goto v_reusejp_1505_;
}
v_reusejp_1505_:
{
return v___x_1506_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___boxed(lean_object* v_self_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_, lean_object* v_a_1515_, lean_object* v_a_1516_){
_start:
{
lean_object* v_res_1517_; 
v_res_1517_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(v_self_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_, v_a_1514_, v_a_1515_);
lean_dec_ref(v_a_1514_);
lean_dec_ref(v_a_1513_);
lean_dec(v_a_1512_);
lean_dec(v_a_1511_);
return v_res_1517_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(lean_object* v_self_1518_, lean_object* v_as_1519_, size_t v_sz_1520_, size_t v_i_1521_, lean_object* v_b_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_){
_start:
{
uint8_t v___x_1530_; 
v___x_1530_ = lean_usize_dec_lt(v_i_1521_, v_sz_1520_);
if (v___x_1530_ == 0)
{
lean_object* v___x_1531_; 
lean_dec_ref(v___y_1523_);
lean_dec_ref(v_self_1518_);
v___x_1531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1531_, 0, v_b_1522_);
lean_ctor_set(v___x_1531_, 1, v___y_1528_);
return v___x_1531_;
}
else
{
lean_object* v_a_1532_; lean_object* v___x_1533_; 
v_a_1532_ = lean_array_uget_borrowed(v_as_1519_, v_i_1521_);
lean_inc_ref(v___y_1523_);
lean_inc(v_a_1532_);
lean_inc_ref(v_self_1518_);
v___x_1533_ = l_Lake_Package_fetchTargetJob(v_self_1518_, v_a_1532_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_, v___y_1527_, v___y_1528_);
if (lean_ptr_tag(v___x_1533_) == 0)
{
lean_object* v_a_1534_; lean_object* v_a_1535_; lean_object* v___x_1536_; size_t v___x_1537_; size_t v___x_1538_; 
v_a_1534_ = lean_ctor_get(v___x_1533_, 0);
lean_inc(v_a_1534_);
v_a_1535_ = lean_ctor_get(v___x_1533_, 1);
lean_inc(v_a_1535_);
lean_dec_ref_known(v___x_1533_, 2);
v___x_1536_ = l_Lake_Job_mix___redArg(v_b_1522_, v_a_1534_);
v___x_1537_ = ((size_t)1ULL);
v___x_1538_ = lean_usize_add(v_i_1521_, v___x_1537_);
v_i_1521_ = v___x_1538_;
v_b_1522_ = v___x_1536_;
v___y_1528_ = v_a_1535_;
goto _start;
}
else
{
lean_object* v_a_1540_; lean_object* v_a_1541_; lean_object* v___x_1543_; uint8_t v_isShared_1544_; uint8_t v_isSharedCheck_1548_; 
lean_dec_ref(v___y_1523_);
lean_dec_ref(v_b_1522_);
lean_dec_ref(v_self_1518_);
v_a_1540_ = lean_ctor_get(v___x_1533_, 0);
v_a_1541_ = lean_ctor_get(v___x_1533_, 1);
v_isSharedCheck_1548_ = !lean_is_exclusive(v___x_1533_);
if (v_isSharedCheck_1548_ == 0)
{
v___x_1543_ = v___x_1533_;
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
else
{
lean_inc(v_a_1541_);
lean_inc(v_a_1540_);
lean_dec(v___x_1533_);
v___x_1543_ = lean_box(0);
v_isShared_1544_ = v_isSharedCheck_1548_;
goto v_resetjp_1542_;
}
v_resetjp_1542_:
{
lean_object* v___x_1546_; 
if (v_isShared_1544_ == 0)
{
v___x_1546_ = v___x_1543_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1547_; 
v_reuseFailAlloc_1547_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1547_, 0, v_a_1540_);
lean_ctor_set(v_reuseFailAlloc_1547_, 1, v_a_1541_);
v___x_1546_ = v_reuseFailAlloc_1547_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
return v___x_1546_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0___boxed(lean_object* v_self_1549_, lean_object* v_as_1550_, lean_object* v_sz_1551_, lean_object* v_i_1552_, lean_object* v_b_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
size_t v_sz_boxed_1561_; size_t v_i_boxed_1562_; lean_object* v_res_1563_; 
v_sz_boxed_1561_ = lean_unbox_usize(v_sz_1551_);
lean_dec(v_sz_1551_);
v_i_boxed_1562_ = lean_unbox_usize(v_i_1552_);
lean_dec(v_i_1552_);
v_res_1563_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(v_self_1549_, v_as_1550_, v_sz_boxed_1561_, v_i_boxed_1562_, v_b_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_, v___y_1558_, v___y_1559_);
lean_dec_ref(v___y_1558_);
lean_dec_ref(v___y_1557_);
lean_dec(v___y_1556_);
lean_dec(v___y_1555_);
lean_dec_ref(v_as_1550_);
return v_res_1563_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0(lean_object* v_config_1564_, lean_object* v_self_1565_, lean_object* v_____r_1566_, lean_object* v_job_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_){
_start:
{
lean_object* v_extraDepTargets_1575_; size_t v_sz_1576_; size_t v___x_1577_; lean_object* v___x_1578_; 
v_extraDepTargets_1575_ = lean_ctor_get(v_config_1564_, 2);
v_sz_1576_ = lean_array_size(v_extraDepTargets_1575_);
v___x_1577_ = ((size_t)0ULL);
v___x_1578_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(v_self_1565_, v_extraDepTargets_1575_, v_sz_1576_, v___x_1577_, v_job_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_);
return v___x_1578_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0___boxed(lean_object* v_config_1579_, lean_object* v_self_1580_, lean_object* v_____r_1581_, lean_object* v_job_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_){
_start:
{
lean_object* v_res_1590_; 
v_res_1590_ = l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0(v_config_1579_, v_self_1580_, v_____r_1581_, v_job_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_);
lean_dec_ref(v___y_1587_);
lean_dec_ref(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec_ref(v_config_1579_);
return v_res_1590_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1(uint8_t v___x_1591_, lean_object* v_self_1592_, lean_object* v_job_1593_, lean_object* v___f_1594_, lean_object* v___x_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
if (v___x_1591_ == 0)
{
lean_object* v___x_1603_; 
lean_inc_ref(v___y_1596_);
v___x_1603_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(v_self_1592_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
if (lean_ptr_tag(v___x_1603_) == 0)
{
lean_object* v_a_1604_; lean_object* v_a_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; 
v_a_1604_ = lean_ctor_get(v___x_1603_, 0);
lean_inc(v_a_1604_);
v_a_1605_ = lean_ctor_get(v___x_1603_, 1);
lean_inc(v_a_1605_);
lean_dec_ref_known(v___x_1603_, 2);
v___x_1606_ = l_Lake_Job_add___redArg(v_job_1593_, v_a_1604_);
lean_inc_ref(v___y_1600_);
lean_inc_ref(v___y_1599_);
lean_inc(v___y_1598_);
lean_inc(v___y_1597_);
v___x_1607_ = lean_apply_9(v___f_1594_, v___x_1595_, v___x_1606_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v_a_1605_, lean_box(0));
return v___x_1607_;
}
else
{
lean_dec_ref(v___y_1596_);
lean_dec_ref(v___f_1594_);
lean_dec_ref(v_job_1593_);
return v___x_1603_;
}
}
else
{
lean_object* v___x_1608_; 
lean_dec_ref(v_self_1592_);
lean_inc_ref(v___y_1600_);
lean_inc_ref(v___y_1599_);
lean_inc(v___y_1598_);
lean_inc(v___y_1597_);
v___x_1608_ = lean_apply_9(v___f_1594_, v___x_1595_, v_job_1593_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, lean_box(0));
return v___x_1608_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1___boxed(lean_object* v___x_1609_, lean_object* v_self_1610_, lean_object* v_job_1611_, lean_object* v___f_1612_, lean_object* v___x_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_){
_start:
{
uint8_t v___x_2453__boxed_1621_; lean_object* v_res_1622_; 
v___x_2453__boxed_1621_ = lean_unbox(v___x_1609_);
v_res_1622_ = l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1(v___x_2453__boxed_1621_, v_self_1610_, v_job_1611_, v___f_1612_, v___x_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_);
lean_dec_ref(v___y_1618_);
lean_dec_ref(v___y_1617_);
lean_dec(v___y_1616_);
lean_dec(v___y_1615_);
return v_res_1622_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets(lean_object* v_self_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_, lean_object* v_a_1630_, lean_object* v_a_1631_){
_start:
{
lean_object* v_wsIdx_1633_; lean_object* v_baseName_1634_; lean_object* v_config_1635_; lean_object* v___f_1636_; lean_object* v___x_1637_; uint8_t v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; uint8_t v___x_1649_; uint8_t v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v_job_1656_; uint8_t v___x_1657_; lean_object* v___x_1658_; lean_object* v___y_1659_; lean_object* v___x_1660_; 
v_wsIdx_1633_ = lean_ctor_get(v_self_1625_, 0);
v_baseName_1634_ = lean_ctor_get(v_self_1625_, 1);
v_config_1635_ = lean_ctor_get(v_self_1625_, 6);
lean_inc_ref(v_self_1625_);
lean_inc_ref(v_config_1635_);
v___f_1636_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0___boxed), 11, 2);
lean_closure_set(v___f_1636_, 0, v_config_1635_);
lean_closure_set(v___f_1636_, 1, v_self_1625_);
v___x_1637_ = l_Lake_instDataKindUnit;
v___x_1638_ = 1;
lean_inc(v_baseName_1634_);
v___x_1639_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1634_, v___x_1638_);
v___x_1640_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__0));
lean_inc_ref(v___x_1639_);
v___x_1641_ = lean_string_append(v___x_1639_, v___x_1640_);
v___x_1642_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__1));
v___x_1643_ = lean_string_append(v___x_1642_, v___x_1639_);
lean_dec_ref(v___x_1639_);
v___x_1644_ = lean_string_append(v___x_1643_, v___x_1640_);
v___x_1645_ = lean_box(0);
v___x_1646_ = lean_box(0);
v___x_1647_ = lean_unsigned_to_nat(0u);
v___x_1648_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_1649_ = 0;
v___x_1650_ = 0;
v___x_1651_ = l_Lake_BuildTrace_nil(v___x_1644_);
v___x_1652_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_1652_, 0, v___x_1648_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
lean_ctor_set(v___x_1652_, 2, v___x_1647_);
lean_ctor_set_uint8(v___x_1652_, sizeof(void*)*3, v___x_1649_);
lean_ctor_set_uint8(v___x_1652_, sizeof(void*)*3 + 1, v___x_1650_);
lean_ctor_set_uint8(v___x_1652_, sizeof(void*)*3 + 2, v___x_1650_);
v___x_1653_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1653_, 0, v___x_1645_);
lean_ctor_set(v___x_1653_, 1, v___x_1652_);
v___x_1654_ = lean_task_pure(v___x_1653_);
v___x_1655_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v_job_1656_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_job_1656_, 0, v___x_1654_);
lean_ctor_set(v_job_1656_, 1, v___x_1646_);
lean_ctor_set(v_job_1656_, 2, v___x_1655_);
lean_ctor_set_uint8(v_job_1656_, sizeof(void*)*3, v___x_1650_);
v___x_1657_ = lean_nat_dec_eq(v_wsIdx_1633_, v___x_1647_);
v___x_1658_ = lean_box(v___x_1657_);
v___y_1659_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1___boxed), 12, 5);
lean_closure_set(v___y_1659_, 0, v___x_1658_);
lean_closure_set(v___y_1659_, 1, v_self_1625_);
lean_closure_set(v___y_1659_, 2, v_job_1656_);
lean_closure_set(v___y_1659_, 3, v___f_1636_);
lean_closure_set(v___y_1659_, 4, v___x_1645_);
v___x_1660_ = l_Lake_ensureJob___redArg(v___x_1637_, v___y_1659_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_, v_a_1630_, v_a_1631_);
if (lean_ptr_tag(v___x_1660_) == 0)
{
lean_object* v_a_1661_; lean_object* v_a_1662_; lean_object* v___x_1664_; uint8_t v_isShared_1665_; uint8_t v_isSharedCheck_1685_; 
v_a_1661_ = lean_ctor_get(v___x_1660_, 0);
v_a_1662_ = lean_ctor_get(v___x_1660_, 1);
v_isSharedCheck_1685_ = !lean_is_exclusive(v___x_1660_);
if (v_isSharedCheck_1685_ == 0)
{
v___x_1664_ = v___x_1660_;
v_isShared_1665_ = v_isSharedCheck_1685_;
goto v_resetjp_1663_;
}
else
{
lean_inc(v_a_1662_);
lean_inc(v_a_1661_);
lean_dec(v___x_1660_);
v___x_1664_ = lean_box(0);
v_isShared_1665_ = v_isSharedCheck_1685_;
goto v_resetjp_1663_;
}
v_resetjp_1663_:
{
lean_object* v_task_1666_; lean_object* v_kind_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1683_; 
v_task_1666_ = lean_ctor_get(v_a_1661_, 0);
v_kind_1667_ = lean_ctor_get(v_a_1661_, 1);
v_isSharedCheck_1683_ = !lean_is_exclusive(v_a_1661_);
if (v_isSharedCheck_1683_ == 0)
{
lean_object* v_unused_1684_; 
v_unused_1684_ = lean_ctor_get(v_a_1661_, 2);
lean_dec(v_unused_1684_);
v___x_1669_ = v_a_1661_;
v_isShared_1670_ = v_isSharedCheck_1683_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_kind_1667_);
lean_inc(v_task_1666_);
lean_dec(v_a_1661_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1683_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v_registeredJobs_1671_; lean_object* v_job_1673_; 
v_registeredJobs_1671_ = lean_ctor_get(v_a_1630_, 4);
if (v_isShared_1670_ == 0)
{
lean_ctor_set(v___x_1669_, 2, v___x_1641_);
v_job_1673_ = v___x_1669_;
goto v_reusejp_1672_;
}
else
{
lean_object* v_reuseFailAlloc_1682_; 
v_reuseFailAlloc_1682_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1682_, 0, v_task_1666_);
lean_ctor_set(v_reuseFailAlloc_1682_, 1, v_kind_1667_);
lean_ctor_set(v_reuseFailAlloc_1682_, 2, v___x_1641_);
v_job_1673_ = v_reuseFailAlloc_1682_;
goto v_reusejp_1672_;
}
v_reusejp_1672_:
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1677_; lean_object* v___x_1678_; lean_object* v___x_1680_; 
lean_ctor_set_uint8(v_job_1673_, sizeof(void*)*3, v___x_1650_);
v___x_1674_ = lean_st_ref_take(v_registeredJobs_1671_);
lean_inc_ref(v_job_1673_);
v___x_1675_ = l_Lake_Job_toOpaque___redArg(v_job_1673_);
v___x_1676_ = lean_array_push(v___x_1674_, v___x_1675_);
v___x_1677_ = lean_st_ref_put(v_registeredJobs_1671_, v___x_1676_);
v___x_1678_ = l_Lake_Job_renew___redArg(v_job_1673_);
if (v_isShared_1665_ == 0)
{
lean_ctor_set(v___x_1664_, 0, v___x_1678_);
v___x_1680_ = v___x_1664_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v___x_1678_);
lean_ctor_set(v_reuseFailAlloc_1681_, 1, v_a_1662_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1641_);
return v___x_1660_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___boxed(lean_object* v_self_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_, lean_object* v_a_1692_, lean_object* v_a_1693_){
_start:
{
lean_object* v_res_1694_; 
v_res_1694_ = l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets(v_self_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_, v_a_1691_, v_a_1692_);
lean_dec_ref(v_a_1691_);
lean_dec_ref(v_a_1690_);
lean_dec(v_a_1689_);
lean_dec(v_a_1688_);
return v_res_1694_;
}
}
static lean_object* _init_l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1695_; lean_object* v___x_1696_; 
v___x_1695_ = lean_box(0);
v___x_1696_ = l_Lean_Json_compress(v___x_1695_);
return v___x_1696_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(uint8_t v_fmt_1697_){
_start:
{
if (v_fmt_1697_ == 0)
{
lean_object* v___x_1698_; 
v___x_1698_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
return v___x_1698_;
}
else
{
lean_object* v___x_1699_; 
v___x_1699_ = lean_obj_once(&l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0, &l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0_once, _init_l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0);
return v___x_1699_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___boxed(lean_object* v_fmt_1700_){
_start:
{
uint8_t v_fmt_boxed_1701_; lean_object* v_res_1702_; 
v_fmt_boxed_1701_ = lean_unbox(v_fmt_1700_);
v_res_1702_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(v_fmt_boxed_1701_);
return v_res_1702_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0(uint8_t v_fmt_1703_, lean_object* v_a_1704_){
_start:
{
lean_object* v___x_1705_; 
v___x_1705_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(v_fmt_1703_);
return v___x_1705_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___boxed(lean_object* v_fmt_1706_, lean_object* v_a_1707_){
_start:
{
uint8_t v_fmt_boxed_1708_; lean_object* v_res_1709_; 
v_fmt_boxed_1708_ = lean_unbox(v_fmt_1706_);
v_res_1709_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0(v_fmt_boxed_1708_, v_a_1707_);
return v_res_1709_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig___lam__0(uint8_t v___y_1710_, lean_object* v___y_1711_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(v___y_1710_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig___lam__0___boxed(lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
uint8_t v___y_67__boxed_1715_; lean_object* v_res_1716_; 
v___y_67__boxed_1715_ = lean_unbox(v___y_1713_);
v_res_1716_ = l_Lake_Package_extraDepFacetConfig___lam__0(v___y_67__boxed_1715_, v___y_1714_);
return v_res_1716_;
}
}
static lean_object* _init_l_Lake_Package_extraDepFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_1719_; uint8_t v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___f_1719_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_1720_ = 1;
v___x_1721_ = l_Lake_instDataKindUnit;
v___x_1722_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__1));
v___x_1723_ = l_Lake_Package_keyword;
v___x_1724_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1724_, 0, v___x_1723_);
lean_ctor_set(v___x_1724_, 1, v___x_1722_);
lean_ctor_set(v___x_1724_, 2, v___x_1721_);
lean_ctor_set(v___x_1724_, 3, v___f_1719_);
lean_ctor_set_uint8(v___x_1724_, sizeof(void*)*4, v___x_1720_);
lean_ctor_set_uint8(v___x_1724_, sizeof(void*)*4 + 1, v___x_1720_);
return v___x_1724_;
}
}
static lean_object* _init_l_Lake_Package_extraDepFacetConfig(void){
_start:
{
lean_object* v___x_1725_; 
v___x_1725_ = lean_obj_once(&l_Lake_Package_extraDepFacetConfig___closed__2, &l_Lake_Package_extraDepFacetConfig___closed__2_once, _init_l_Lake_Package_extraDepFacetConfig___closed__2);
return v___x_1725_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(lean_object* v_self_1741_, lean_object* v_a_1742_, lean_object* v_a_1743_){
_start:
{
lean_object* v_origName_1745_; lean_object* v_dir_1746_; lean_object* v_scope_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; uint8_t v___x_1750_; 
v_origName_1745_ = lean_ctor_get(v_self_1741_, 3);
lean_inc(v_origName_1745_);
v_dir_1746_ = lean_ctor_get(v_self_1741_, 4);
lean_inc_ref(v_dir_1746_);
v_scope_1747_ = lean_ctor_get(v_self_1741_, 10);
lean_inc_ref(v_scope_1747_);
lean_dec_ref(v_self_1741_);
v___x_1748_ = lean_string_utf8_byte_size(v_scope_1747_);
v___x_1749_ = lean_unsigned_to_nat(0u);
v___x_1750_ = lean_nat_dec_eq(v___x_1748_, v___x_1749_);
if (v___x_1750_ == 0)
{
lean_object* v_log_1751_; uint8_t v_action_1752_; uint8_t v_wantsRebuild_1753_; uint8_t v_canceled_1754_; lean_object* v_trace_1755_; lean_object* v_buildTime_1756_; lean_object* v___x_1757_; lean_object* v___x_1758_; 
v_log_1751_ = lean_ctor_get(v_a_1743_, 0);
v_action_1752_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*3);
v_wantsRebuild_1753_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*3 + 1);
v_canceled_1754_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*3 + 2);
v_trace_1755_ = lean_ctor_get(v_a_1743_, 1);
v_buildTime_1756_ = lean_ctor_get(v_a_1743_, 2);
v___x_1757_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0));
v___x_1758_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_1757_, v_dir_1746_);
if (lean_obj_tag(v___x_1758_) == 1)
{
lean_object* v_toContext_1759_; lean_object* v_lakeEnv_1760_; lean_object* v_val_1761_; lean_object* v_toolchain_1762_; lean_object* v___x_1763_; uint8_t v___x_1764_; 
v_toContext_1759_ = lean_ctor_get(v_a_1742_, 1);
v_lakeEnv_1760_ = lean_ctor_get(v_toContext_1759_, 0);
v_val_1761_ = lean_ctor_get(v___x_1758_, 0);
lean_inc(v_val_1761_);
lean_dec_ref_known(v___x_1758_, 1);
v_toolchain_1762_ = lean_ctor_get(v_lakeEnv_1760_, 20);
v___x_1763_ = lean_string_utf8_byte_size(v_toolchain_1762_);
v___x_1764_ = lean_nat_dec_eq(v___x_1763_, v___x_1749_);
if (v___x_1764_ == 0)
{
lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v___x_1765_ = l_Lean_Name_toString(v_origName_1745_, v___x_1750_);
lean_inc_ref(v_lakeEnv_1760_);
v___x_1766_ = l_Lake_Reservoir_pkgApiUrl(v_lakeEnv_1760_, v_scope_1747_, v___x_1765_);
lean_dec_ref(v___x_1765_);
lean_dec_ref(v_scope_1747_);
v___x_1767_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__1));
v___x_1768_ = lean_string_append(v___x_1766_, v___x_1767_);
v___x_1769_ = lean_string_append(v___x_1768_, v_val_1761_);
lean_dec(v_val_1761_);
v___x_1770_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__2));
v___x_1771_ = lean_string_append(v___x_1769_, v___x_1770_);
v___x_1772_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_1773_ = l_Lake_uriEncode(v_toolchain_1762_, v___x_1772_);
v___x_1774_ = lean_string_append(v___x_1771_, v___x_1773_);
lean_dec_ref(v___x_1773_);
v___x_1775_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1775_, 0, v___x_1774_);
lean_ctor_set(v___x_1775_, 1, v_a_1743_);
return v___x_1775_;
}
else
{
lean_object* v___x_1777_; uint8_t v_isShared_1778_; uint8_t v_isSharedCheck_1786_; 
lean_inc(v_buildTime_1756_);
lean_inc_ref(v_trace_1755_);
lean_inc_ref(v_log_1751_);
lean_dec(v_val_1761_);
lean_dec_ref(v_scope_1747_);
lean_dec(v_origName_1745_);
v_isSharedCheck_1786_ = !lean_is_exclusive(v_a_1743_);
if (v_isSharedCheck_1786_ == 0)
{
lean_object* v_unused_1787_; lean_object* v_unused_1788_; lean_object* v_unused_1789_; 
v_unused_1787_ = lean_ctor_get(v_a_1743_, 2);
lean_dec(v_unused_1787_);
v_unused_1788_ = lean_ctor_get(v_a_1743_, 1);
lean_dec(v_unused_1788_);
v_unused_1789_ = lean_ctor_get(v_a_1743_, 0);
lean_dec(v_unused_1789_);
v___x_1777_ = v_a_1743_;
v_isShared_1778_ = v_isSharedCheck_1786_;
goto v_resetjp_1776_;
}
else
{
lean_dec(v_a_1743_);
v___x_1777_ = lean_box(0);
v_isShared_1778_ = v_isSharedCheck_1786_;
goto v_resetjp_1776_;
}
v_resetjp_1776_:
{
lean_object* v___x_1779_; lean_object* v___x_1780_; lean_object* v___x_1781_; lean_object* v___x_1783_; 
v___x_1779_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__4));
v___x_1780_ = lean_array_get_size(v_log_1751_);
v___x_1781_ = lean_array_push(v_log_1751_, v___x_1779_);
if (v_isShared_1778_ == 0)
{
lean_ctor_set(v___x_1777_, 0, v___x_1781_);
v___x_1783_ = v___x_1777_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1785_; 
v_reuseFailAlloc_1785_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1785_, 0, v___x_1781_);
lean_ctor_set(v_reuseFailAlloc_1785_, 1, v_trace_1755_);
lean_ctor_set(v_reuseFailAlloc_1785_, 2, v_buildTime_1756_);
lean_ctor_set_uint8(v_reuseFailAlloc_1785_, sizeof(void*)*3, v_action_1752_);
lean_ctor_set_uint8(v_reuseFailAlloc_1785_, sizeof(void*)*3 + 1, v_wantsRebuild_1753_);
lean_ctor_set_uint8(v_reuseFailAlloc_1785_, sizeof(void*)*3 + 2, v_canceled_1754_);
v___x_1783_ = v_reuseFailAlloc_1785_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
lean_object* v___x_1784_; 
v___x_1784_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1784_, 0, v___x_1780_);
lean_ctor_set(v___x_1784_, 1, v___x_1783_);
return v___x_1784_;
}
}
}
}
else
{
lean_object* v___x_1791_; uint8_t v_isShared_1792_; uint8_t v_isSharedCheck_1800_; 
lean_inc(v_buildTime_1756_);
lean_inc_ref(v_trace_1755_);
lean_inc_ref(v_log_1751_);
lean_dec(v___x_1758_);
lean_dec_ref(v_scope_1747_);
lean_dec(v_origName_1745_);
v_isSharedCheck_1800_ = !lean_is_exclusive(v_a_1743_);
if (v_isSharedCheck_1800_ == 0)
{
lean_object* v_unused_1801_; lean_object* v_unused_1802_; lean_object* v_unused_1803_; 
v_unused_1801_ = lean_ctor_get(v_a_1743_, 2);
lean_dec(v_unused_1801_);
v_unused_1802_ = lean_ctor_get(v_a_1743_, 1);
lean_dec(v_unused_1802_);
v_unused_1803_ = lean_ctor_get(v_a_1743_, 0);
lean_dec(v_unused_1803_);
v___x_1791_ = v_a_1743_;
v_isShared_1792_ = v_isSharedCheck_1800_;
goto v_resetjp_1790_;
}
else
{
lean_dec(v_a_1743_);
v___x_1791_ = lean_box(0);
v_isShared_1792_ = v_isSharedCheck_1800_;
goto v_resetjp_1790_;
}
v_resetjp_1790_:
{
lean_object* v___x_1793_; lean_object* v___x_1794_; lean_object* v___x_1795_; lean_object* v___x_1797_; 
v___x_1793_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__6));
v___x_1794_ = lean_array_get_size(v_log_1751_);
v___x_1795_ = lean_array_push(v_log_1751_, v___x_1793_);
if (v_isShared_1792_ == 0)
{
lean_ctor_set(v___x_1791_, 0, v___x_1795_);
v___x_1797_ = v___x_1791_;
goto v_reusejp_1796_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v___x_1795_);
lean_ctor_set(v_reuseFailAlloc_1799_, 1, v_trace_1755_);
lean_ctor_set(v_reuseFailAlloc_1799_, 2, v_buildTime_1756_);
lean_ctor_set_uint8(v_reuseFailAlloc_1799_, sizeof(void*)*3, v_action_1752_);
lean_ctor_set_uint8(v_reuseFailAlloc_1799_, sizeof(void*)*3 + 1, v_wantsRebuild_1753_);
lean_ctor_set_uint8(v_reuseFailAlloc_1799_, sizeof(void*)*3 + 2, v_canceled_1754_);
v___x_1797_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1796_;
}
v_reusejp_1796_:
{
lean_object* v___x_1798_; 
v___x_1798_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1798_, 0, v___x_1794_);
lean_ctor_set(v___x_1798_, 1, v___x_1797_);
return v___x_1798_;
}
}
}
}
else
{
lean_object* v_log_1804_; uint8_t v_action_1805_; uint8_t v_wantsRebuild_1806_; uint8_t v_canceled_1807_; lean_object* v_trace_1808_; lean_object* v_buildTime_1809_; lean_object* v___x_1811_; uint8_t v_isShared_1812_; uint8_t v_isSharedCheck_1820_; 
lean_dec_ref(v_scope_1747_);
lean_dec_ref(v_dir_1746_);
lean_dec(v_origName_1745_);
v_log_1804_ = lean_ctor_get(v_a_1743_, 0);
v_action_1805_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*3);
v_wantsRebuild_1806_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*3 + 1);
v_canceled_1807_ = lean_ctor_get_uint8(v_a_1743_, sizeof(void*)*3 + 2);
v_trace_1808_ = lean_ctor_get(v_a_1743_, 1);
v_buildTime_1809_ = lean_ctor_get(v_a_1743_, 2);
v_isSharedCheck_1820_ = !lean_is_exclusive(v_a_1743_);
if (v_isSharedCheck_1820_ == 0)
{
v___x_1811_ = v_a_1743_;
v_isShared_1812_ = v_isSharedCheck_1820_;
goto v_resetjp_1810_;
}
else
{
lean_inc(v_buildTime_1809_);
lean_inc(v_trace_1808_);
lean_inc(v_log_1804_);
lean_dec(v_a_1743_);
v___x_1811_ = lean_box(0);
v_isShared_1812_ = v_isSharedCheck_1820_;
goto v_resetjp_1810_;
}
v_resetjp_1810_:
{
lean_object* v___x_1813_; lean_object* v___x_1814_; lean_object* v___x_1815_; lean_object* v___x_1817_; 
v___x_1813_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__8));
v___x_1814_ = lean_array_get_size(v_log_1804_);
v___x_1815_ = lean_array_push(v_log_1804_, v___x_1813_);
if (v_isShared_1812_ == 0)
{
lean_ctor_set(v___x_1811_, 0, v___x_1815_);
v___x_1817_ = v___x_1811_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1819_; 
v_reuseFailAlloc_1819_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1819_, 0, v___x_1815_);
lean_ctor_set(v_reuseFailAlloc_1819_, 1, v_trace_1808_);
lean_ctor_set(v_reuseFailAlloc_1819_, 2, v_buildTime_1809_);
lean_ctor_set_uint8(v_reuseFailAlloc_1819_, sizeof(void*)*3, v_action_1805_);
lean_ctor_set_uint8(v_reuseFailAlloc_1819_, sizeof(void*)*3 + 1, v_wantsRebuild_1806_);
lean_ctor_set_uint8(v_reuseFailAlloc_1819_, sizeof(void*)*3 + 2, v_canceled_1807_);
v___x_1817_ = v_reuseFailAlloc_1819_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
lean_object* v___x_1818_; 
v___x_1818_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1818_, 0, v___x_1814_);
lean_ctor_set(v___x_1818_, 1, v___x_1817_);
return v___x_1818_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___boxed(lean_object* v_self_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
lean_object* v_res_1825_; 
v_res_1825_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(v_self_1821_, v_a_1822_, v_a_1823_);
lean_dec_ref(v_a_1822_);
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl(lean_object* v_self_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_, lean_object* v_a_1831_, lean_object* v_a_1832_){
_start:
{
lean_object* v___x_1834_; 
v___x_1834_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(v_self_1826_, v_a_1831_, v_a_1832_);
return v___x_1834_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___boxed(lean_object* v_self_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_, lean_object* v_a_1841_, lean_object* v_a_1842_){
_start:
{
lean_object* v_res_1843_; 
v_res_1843_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl(v_self_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_, v_a_1840_, v_a_1841_);
lean_dec_ref(v_a_1840_);
lean_dec_ref(v_a_1839_);
lean_dec(v_a_1838_);
lean_dec(v_a_1837_);
lean_dec_ref(v_a_1836_);
return v_res_1843_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0(lean_object* v_fetch_1844_, lean_object* v_pkg_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_){
_start:
{
uint8_t v_r_1854_; lean_object* v___y_1855_; lean_object* v___x_1858_; 
lean_inc_ref(v___y_1850_);
lean_inc_ref(v___y_1849_);
lean_inc(v___y_1848_);
lean_inc(v___y_1847_);
v___x_1858_ = lean_apply_8(v_fetch_1844_, v_pkg_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_, lean_box(0));
if (lean_ptr_tag(v___x_1858_) == 0)
{
lean_object* v_a_1859_; uint8_t v___x_1860_; 
v_a_1859_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___x_1858_, 2);
v___x_1860_ = 1;
v_r_1854_ = v___x_1860_;
v___y_1855_ = v_a_1859_;
goto v___jp_1853_;
}
else
{
lean_object* v_a_1861_; lean_object* v_log_1862_; uint8_t v_action_1863_; uint8_t v_wantsRebuild_1864_; uint8_t v_canceled_1865_; lean_object* v_trace_1866_; lean_object* v_buildTime_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1877_; 
v_a_1861_ = lean_ctor_get(v___x_1858_, 1);
lean_inc(v_a_1861_);
lean_dec_ref_known(v___x_1858_, 2);
v_log_1862_ = lean_ctor_get(v_a_1861_, 0);
v_action_1863_ = lean_ctor_get_uint8(v_a_1861_, sizeof(void*)*3);
v_wantsRebuild_1864_ = lean_ctor_get_uint8(v_a_1861_, sizeof(void*)*3 + 1);
v_canceled_1865_ = lean_ctor_get_uint8(v_a_1861_, sizeof(void*)*3 + 2);
v_trace_1866_ = lean_ctor_get(v_a_1861_, 1);
v_buildTime_1867_ = lean_ctor_get(v_a_1861_, 2);
v_isSharedCheck_1877_ = !lean_is_exclusive(v_a_1861_);
if (v_isSharedCheck_1877_ == 0)
{
v___x_1869_ = v_a_1861_;
v_isShared_1870_ = v_isSharedCheck_1877_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_buildTime_1867_);
lean_inc(v_trace_1866_);
lean_inc(v_log_1862_);
lean_dec(v_a_1861_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1877_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
uint8_t v___x_1871_; uint8_t v___x_1872_; lean_object* v___x_1874_; 
v___x_1871_ = 4;
v___x_1872_ = l_Lake_JobAction_merge(v_action_1863_, v___x_1871_);
if (v_isShared_1870_ == 0)
{
v___x_1874_ = v___x_1869_;
goto v_reusejp_1873_;
}
else
{
lean_object* v_reuseFailAlloc_1876_; 
v_reuseFailAlloc_1876_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1876_, 0, v_log_1862_);
lean_ctor_set(v_reuseFailAlloc_1876_, 1, v_trace_1866_);
lean_ctor_set(v_reuseFailAlloc_1876_, 2, v_buildTime_1867_);
lean_ctor_set_uint8(v_reuseFailAlloc_1876_, sizeof(void*)*3 + 1, v_wantsRebuild_1864_);
lean_ctor_set_uint8(v_reuseFailAlloc_1876_, sizeof(void*)*3 + 2, v_canceled_1865_);
v___x_1874_ = v_reuseFailAlloc_1876_;
goto v_reusejp_1873_;
}
v_reusejp_1873_:
{
uint8_t v___x_1875_; 
lean_ctor_set_uint8(v___x_1874_, sizeof(void*)*3, v___x_1872_);
v___x_1875_ = 0;
v_r_1854_ = v___x_1875_;
v___y_1855_ = v___x_1874_;
goto v___jp_1853_;
}
}
}
v___jp_1853_:
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
v___x_1856_ = lean_box(v_r_1854_);
v___x_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
lean_ctor_set(v___x_1857_, 1, v___y_1855_);
return v___x_1857_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0___boxed(lean_object* v_fetch_1878_, lean_object* v_pkg_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v_res_1887_; 
v_res_1887_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0(v_fetch_1878_, v_pkg_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec_ref(v___y_1883_);
lean_dec(v___y_1882_);
lean_dec(v___y_1881_);
return v_res_1887_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1(lean_object* v_fetch_1888_, lean_object* v_facet_1889_, lean_object* v___x_1890_, lean_object* v_pkg_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_){
_start:
{
lean_object* v_baseName_1899_; lean_object* v___f_1900_; uint8_t v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; lean_object* v___x_1912_; lean_object* v___x_1913_; 
v_baseName_1899_ = lean_ctor_get(v_pkg_1891_, 1);
lean_inc(v_baseName_1899_);
v___f_1900_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1900_, 0, v_fetch_1888_);
lean_closure_set(v___f_1900_, 1, v_pkg_1891_);
v___x_1901_ = 1;
v___x_1902_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1899_, v___x_1901_);
v___x_1903_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1904_ = lean_string_append(v___x_1902_, v___x_1903_);
v___x_1905_ = l_Lake_Name_eraseHead(v_facet_1889_);
v___x_1906_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1905_, v___x_1901_);
v___x_1907_ = lean_string_append(v___x_1904_, v___x_1906_);
lean_dec_ref(v___x_1906_);
v___x_1908_ = lean_unsigned_to_nat(0u);
v___x_1909_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_1890_);
v___x_1910_ = lean_alloc_closure((void*)(l_Lake_Job_async___boxed), 12, 5);
lean_closure_set(v___x_1910_, 0, lean_box(0));
lean_closure_set(v___x_1910_, 1, v___x_1890_);
lean_closure_set(v___x_1910_, 2, v___f_1900_);
lean_closure_set(v___x_1910_, 3, v___x_1908_);
lean_closure_set(v___x_1910_, 4, v___x_1909_);
v___x_1911_ = lean_alloc_closure((void*)(l_Lake_JobM_runSpawnM___boxed), 9, 2);
lean_closure_set(v___x_1911_, 0, lean_box(0));
lean_closure_set(v___x_1911_, 1, v___x_1910_);
v___x_1912_ = lean_alloc_closure((void*)(l_Lake_FetchM_runJobM___boxed), 9, 2);
lean_closure_set(v___x_1912_, 0, lean_box(0));
lean_closure_set(v___x_1912_, 1, v___x_1911_);
v___x_1913_ = l_Lake_ensureJob___redArg(v___x_1890_, v___x_1912_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_);
if (lean_ptr_tag(v___x_1913_) == 0)
{
lean_object* v_a_1914_; lean_object* v_a_1915_; lean_object* v___x_1917_; uint8_t v_isShared_1918_; uint8_t v_isSharedCheck_1938_; 
v_a_1914_ = lean_ctor_get(v___x_1913_, 0);
v_a_1915_ = lean_ctor_get(v___x_1913_, 1);
v_isSharedCheck_1938_ = !lean_is_exclusive(v___x_1913_);
if (v_isSharedCheck_1938_ == 0)
{
v___x_1917_ = v___x_1913_;
v_isShared_1918_ = v_isSharedCheck_1938_;
goto v_resetjp_1916_;
}
else
{
lean_inc(v_a_1915_);
lean_inc(v_a_1914_);
lean_dec(v___x_1913_);
v___x_1917_ = lean_box(0);
v_isShared_1918_ = v_isSharedCheck_1938_;
goto v_resetjp_1916_;
}
v_resetjp_1916_:
{
lean_object* v_task_1919_; lean_object* v_kind_1920_; lean_object* v___x_1922_; uint8_t v_isShared_1923_; uint8_t v_isSharedCheck_1936_; 
v_task_1919_ = lean_ctor_get(v_a_1914_, 0);
v_kind_1920_ = lean_ctor_get(v_a_1914_, 1);
v_isSharedCheck_1936_ = !lean_is_exclusive(v_a_1914_);
if (v_isSharedCheck_1936_ == 0)
{
lean_object* v_unused_1937_; 
v_unused_1937_ = lean_ctor_get(v_a_1914_, 2);
lean_dec(v_unused_1937_);
v___x_1922_ = v_a_1914_;
v_isShared_1923_ = v_isSharedCheck_1936_;
goto v_resetjp_1921_;
}
else
{
lean_inc(v_kind_1920_);
lean_inc(v_task_1919_);
lean_dec(v_a_1914_);
v___x_1922_ = lean_box(0);
v_isShared_1923_ = v_isSharedCheck_1936_;
goto v_resetjp_1921_;
}
v_resetjp_1921_:
{
lean_object* v_registeredJobs_1924_; lean_object* v_job_1926_; 
v_registeredJobs_1924_ = lean_ctor_get(v___y_1896_, 4);
if (v_isShared_1923_ == 0)
{
lean_ctor_set(v___x_1922_, 2, v___x_1907_);
v_job_1926_ = v___x_1922_;
goto v_reusejp_1925_;
}
else
{
lean_object* v_reuseFailAlloc_1935_; 
v_reuseFailAlloc_1935_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1935_, 0, v_task_1919_);
lean_ctor_set(v_reuseFailAlloc_1935_, 1, v_kind_1920_);
lean_ctor_set(v_reuseFailAlloc_1935_, 2, v___x_1907_);
v_job_1926_ = v_reuseFailAlloc_1935_;
goto v_reusejp_1925_;
}
v_reusejp_1925_:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1930_; lean_object* v___x_1931_; lean_object* v___x_1933_; 
lean_ctor_set_uint8(v_job_1926_, sizeof(void*)*3, v___x_1901_);
v___x_1927_ = lean_st_ref_take(v_registeredJobs_1924_);
lean_inc_ref(v_job_1926_);
v___x_1928_ = l_Lake_Job_toOpaque___redArg(v_job_1926_);
v___x_1929_ = lean_array_push(v___x_1927_, v___x_1928_);
v___x_1930_ = lean_st_ref_put(v_registeredJobs_1924_, v___x_1929_);
v___x_1931_ = l_Lake_Job_renew___redArg(v_job_1926_);
if (v_isShared_1918_ == 0)
{
lean_ctor_set(v___x_1917_, 0, v___x_1931_);
v___x_1933_ = v___x_1917_;
goto v_reusejp_1932_;
}
else
{
lean_object* v_reuseFailAlloc_1934_; 
v_reuseFailAlloc_1934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1934_, 0, v___x_1931_);
lean_ctor_set(v_reuseFailAlloc_1934_, 1, v_a_1915_);
v___x_1933_ = v_reuseFailAlloc_1934_;
goto v_reusejp_1932_;
}
v_reusejp_1932_:
{
return v___x_1933_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1907_);
return v___x_1913_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed(lean_object* v_fetch_1939_, lean_object* v_facet_1940_, lean_object* v___x_1941_, lean_object* v_pkg_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_){
_start:
{
lean_object* v_res_1950_; 
v_res_1950_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1(v_fetch_1939_, v_facet_1940_, v___x_1941_, v_pkg_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_);
lean_dec_ref(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec(v___y_1944_);
return v_res_1950_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg(lean_object* v_facet_1958_, lean_object* v_fetch_1959_){
_start:
{
lean_object* v___x_1960_; lean_object* v___f_1961_; lean_object* v___x_1962_; uint8_t v___x_1963_; lean_object* v___x_1964_; lean_object* v___x_1965_; 
v___x_1960_ = l_Lake_instDataKindBool;
v___f_1961_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed), 11, 3);
lean_closure_set(v___f_1961_, 0, v_fetch_1959_);
lean_closure_set(v___f_1961_, 1, v_facet_1958_);
lean_closure_set(v___f_1961_, 2, v___x_1960_);
v___x_1962_ = l_Lake_Package_keyword;
v___x_1963_ = 1;
v___x_1964_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_1965_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1965_, 0, v___x_1962_);
lean_ctor_set(v___x_1965_, 1, v___f_1961_);
lean_ctor_set(v___x_1965_, 2, v___x_1960_);
lean_ctor_set(v___x_1965_, 3, v___x_1964_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*4, v___x_1963_);
lean_ctor_set_uint8(v___x_1965_, sizeof(void*)*4 + 1, v___x_1963_);
return v___x_1965_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig(lean_object* v_facet_1966_, lean_object* v_fetch_1967_, lean_object* v_inst_1968_){
_start:
{
lean_object* v___x_1969_; lean_object* v___f_1970_; lean_object* v___x_1971_; uint8_t v___x_1972_; lean_object* v___x_1973_; lean_object* v___x_1974_; 
v___x_1969_ = l_Lake_instDataKindBool;
v___f_1970_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed), 11, 3);
lean_closure_set(v___f_1970_, 0, v_fetch_1967_);
lean_closure_set(v___f_1970_, 1, v_facet_1966_);
lean_closure_set(v___f_1970_, 2, v___x_1969_);
v___x_1971_ = l_Lake_Package_keyword;
v___x_1972_ = 1;
v___x_1973_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_1974_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1974_, 0, v___x_1971_);
lean_ctor_set(v___x_1974_, 1, v___f_1970_);
lean_ctor_set(v___x_1974_, 2, v___x_1969_);
lean_ctor_set(v___x_1974_, 3, v___x_1973_);
lean_ctor_set_uint8(v___x_1974_, sizeof(void*)*4, v___x_1972_);
lean_ctor_set_uint8(v___x_1974_, sizeof(void*)*4 + 1, v___x_1972_);
return v___x_1974_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(lean_object* v_x_1975_, lean_object* v_x_1976_){
_start:
{
if (!lean_is_scalar(v_x_1975_))
{
if (!lean_is_scalar(v_x_1976_))
{
lean_object* v_val_1980_; uint8_t v___x_1981_; 
v_val_1980_ = lean_ctor_get(v_x_1976_, 0);
v___x_1981_ = lean_unbox(v_val_1980_);
if (v___x_1981_ == 0)
{
lean_object* v_val_1982_; uint8_t v___x_1983_; 
v_val_1982_ = lean_ctor_get(v_x_1975_, 0);
v___x_1983_ = lean_unbox(v_val_1982_);
if (v___x_1983_ == 0)
{
uint8_t v___x_1984_; 
v___x_1984_ = 1;
return v___x_1984_;
}
else
{
uint8_t v___x_1985_; 
v___x_1985_ = lean_unbox(v_val_1980_);
return v___x_1985_;
}
}
else
{
lean_object* v_val_1986_; uint8_t v___x_1987_; 
v_val_1986_ = lean_ctor_get(v_x_1975_, 0);
v___x_1987_ = lean_unbox(v_val_1986_);
return v___x_1987_;
}
}
else
{
uint8_t v___x_1979_; 
v___x_1979_ = 0;
return v___x_1979_;
}
}
else
{
if (!lean_is_scalar(v_x_1976_))
{
uint8_t v___x_1978_; 
v___x_1978_ = 0;
return v___x_1978_;
}
else
{
uint8_t v___x_1977_; 
v___x_1977_ = 1;
return v___x_1977_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1___boxed(lean_object* v_x_1988_, lean_object* v_x_1989_){
_start:
{
uint8_t v_res_1990_; lean_object* v_r_1991_; 
v_res_1990_ = l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(v_x_1988_, v_x_1989_);
lean_dec(v_x_1989_);
lean_dec(v_x_1988_);
v_r_1991_ = lean_box(v_res_1990_);
return v_r_1991_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0(lean_object* v_val_1992_, lean_object* v_e_1993_){
_start:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; 
v___x_1995_ = lean_st_ref_take(v_val_1992_);
v___x_1996_ = lean_array_push(v___x_1995_, v_e_1993_);
v___x_1997_ = lean_st_ref_put(v_val_1992_, v___x_1996_);
return v___x_1997_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0___boxed(lean_object* v_val_1998_, lean_object* v_e_1999_, lean_object* v___y_2000_){
_start:
{
lean_object* v_res_2001_; 
v_res_2001_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0(v_val_1998_, v_e_1999_);
lean_dec(v_val_1998_);
return v_res_2001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(lean_object* v_pkg_2005_, lean_object* v___x_2006_, lean_object* v_val_2007_, lean_object* v_a_2008_, lean_object* v___y_2009_, lean_object* v___y_2010_, uint8_t v___y_2011_, lean_object* v_as_2012_, size_t v_sz_2013_, size_t v_i_2014_, lean_object* v_b_2015_, lean_object* v___y_2016_){
_start:
{
uint8_t v___x_2018_; 
v___x_2018_ = lean_usize_dec_lt(v_i_2014_, v_sz_2013_);
if (v___x_2018_ == 0)
{
uint8_t v_tag_2019_; 
lean_dec(v_a_2008_);
lean_dec_ref(v_val_2007_);
lean_dec_ref(v___x_2006_);
lean_dec_ref(v_pkg_2005_);
v_tag_2019_ = 0;
struct lean_results_1 _res = {v_b_2015_, v_tag_2019_};
return _res;
}
else
{
lean_object* v___x_2020_; lean_object* v___x_2021_; lean_object* v_a_2022_; lean_object* v___x_2023_; lean_object* v___y_2024_; uint8_t v___y_2025_; 
lean_dec_ref(v_b_2015_);
v___x_2020_ = lean_box(0);
v___x_2021_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0));
v_a_2022_ = lean_array_uget_borrowed(v_as_2012_, v_i_2014_);
lean_inc_ref(v_pkg_2005_);
v___x_2023_ = l_Lake_Package_cacheScope(v_pkg_2005_);
lean_inc(v_a_2008_);
lean_inc_ref(v_val_2007_);
lean_inc_ref(v___x_2006_);
lean_inc(v_a_2022_);
{
struct lean_results_1 _res = l_Lake_CacheService_downloadRevisionOutputs_x3f(v_a_2022_, v___x_2006_, v_val_2007_, v___x_2023_, v_a_2008_, v___y_2009_, v___y_2010_, v___y_2011_, v___y_2016_);
v___y_2024_ = _res.v0;
v___y_2025_ = _res.v1;
}
if (v___y_2025_ == 0)
{
if (!lean_is_scalar(v___y_2024_))
{
lean_object* v___x_2030_; lean_object* v___x_2031_; uint8_t v_tag_2032_; 
lean_dec(v_a_2008_);
lean_dec_ref(v_val_2007_);
lean_dec_ref(v___x_2006_);
lean_dec_ref(v_pkg_2005_);
v___x_2030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2030_, 0, v___y_2024_);
v___x_2031_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2031_, 0, v___x_2030_);
lean_ctor_set(v___x_2031_, 1, v___x_2020_);
v_tag_2032_ = 0;
struct lean_results_1 _res = {v___x_2031_, v_tag_2032_};
return _res;
}
else
{
size_t v___x_2026_; size_t v___x_2027_; 
v___x_2026_ = ((size_t)1ULL);
v___x_2027_ = lean_usize_add(v_i_2014_, v___x_2026_);
v_i_2014_ = v___x_2027_;
v_b_2015_ = v___x_2021_;
goto _start;
}
}
else
{
uint8_t v_tag_2033_; 
lean_dec(v_a_2008_);
lean_dec_ref(v_val_2007_);
lean_dec_ref(v___x_2006_);
lean_dec_ref(v_pkg_2005_);
v_tag_2033_ = 1;
struct lean_results_1 _res = {v___y_2024_, v_tag_2033_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___boxed(lean_object* v_pkg_2034_, lean_object* v___x_2035_, lean_object* v_val_2036_, lean_object* v_a_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v_as_2041_, lean_object* v_sz_2042_, lean_object* v_i_2043_, lean_object* v_b_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
uint8_t v___y_103855__boxed_2047_; size_t v_sz_boxed_2048_; size_t v_i_boxed_2049_; lean_object* v_res_2050_; 
v___y_103855__boxed_2047_ = lean_unbox(v___y_2040_);
v_sz_boxed_2048_ = lean_unbox_usize(v_sz_2042_);
lean_dec(v_sz_2042_);
v_i_boxed_2049_ = lean_unbox_usize(v_i_2043_);
lean_dec(v_i_2043_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(v_pkg_2034_, v___x_2035_, v_val_2036_, v_a_2037_, v___y_2038_, v___y_2039_, v___y_103855__boxed_2047_, v_as_2041_, v_sz_boxed_2048_, v_i_boxed_2049_, v_b_2044_, v___y_2045_);
v_res_2050_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2050_, 0, _res.v0);
}
lean_dec_ref(v___y_2045_);
lean_dec_ref(v_as_2041_);
lean_dec_ref(v___y_2039_);
lean_dec_ref(v___y_2038_);
return v_res_2050_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(lean_object* v_dir_2051_, lean_object* v_val_2052_, lean_object* v_a_2053_, lean_object* v_pkg_2054_, lean_object* v_lakeCache_2055_, lean_object* v___y_2056_, lean_object* v___y_2057_, uint8_t v___y_2058_, lean_object* v_____r_2059_, lean_object* v___y_2060_, lean_object* v___y_2061_, lean_object* v___y_2062_, lean_object* v___y_2063_, lean_object* v___y_2064_, lean_object* v___y_2065_){
_start:
{
lean_object* v_toBuildConfig_2067_; lean_object* v_log_2068_; uint8_t v_action_2069_; uint8_t v_wantsRebuild_2070_; uint8_t v_canceled_2071_; lean_object* v_trace_2072_; lean_object* v_buildTime_2073_; lean_object* v___x_2075_; uint8_t v_isShared_2076_; uint8_t v_isSharedCheck_2140_; 
v_toBuildConfig_2067_ = lean_ctor_get(v___y_2064_, 0);
v_log_2068_ = lean_ctor_get(v___y_2065_, 0);
v_action_2069_ = lean_ctor_get_uint8(v___y_2065_, sizeof(void*)*3);
v_wantsRebuild_2070_ = lean_ctor_get_uint8(v___y_2065_, sizeof(void*)*3 + 1);
v_canceled_2071_ = lean_ctor_get_uint8(v___y_2065_, sizeof(void*)*3 + 2);
v_trace_2072_ = lean_ctor_get(v___y_2065_, 1);
v_buildTime_2073_ = lean_ctor_get(v___y_2065_, 2);
v_isSharedCheck_2140_ = !lean_is_exclusive(v___y_2065_);
if (v_isSharedCheck_2140_ == 0)
{
v___x_2075_ = v___y_2065_;
v_isShared_2076_ = v_isSharedCheck_2140_;
goto v_resetjp_2074_;
}
else
{
lean_inc(v_buildTime_2073_);
lean_inc(v_trace_2072_);
lean_inc(v_log_2068_);
lean_dec(v___y_2065_);
v___x_2075_ = lean_box(0);
v_isShared_2076_ = v_isSharedCheck_2140_;
goto v_resetjp_2074_;
}
v_resetjp_2074_:
{
lean_object* v_maxRevs_2077_; lean_object* v___x_2078_; 
v_maxRevs_2077_ = lean_ctor_get(v_toBuildConfig_2067_, 5);
v___x_2078_ = l_Lake_GitRepo_getHeadRevisions(v_dir_2051_, v_maxRevs_2077_, v_log_2068_);
if (lean_ptr_tag(v___x_2078_) == 0)
{
lean_object* v_a_2079_; lean_object* v_a_2080_; lean_object* v___x_2082_; uint8_t v_isShared_2083_; uint8_t v_isSharedCheck_2127_; 
v_a_2079_ = lean_ctor_get(v___x_2078_, 0);
v_a_2080_ = lean_ctor_get(v___x_2078_, 1);
v_isSharedCheck_2127_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2127_ == 0)
{
v___x_2082_ = v___x_2078_;
v_isShared_2083_ = v_isSharedCheck_2127_;
goto v_resetjp_2081_;
}
else
{
lean_inc(v_a_2080_);
lean_inc(v_a_2079_);
lean_dec(v___x_2078_);
v___x_2082_ = lean_box(0);
v_isShared_2083_ = v_isSharedCheck_2127_;
goto v_resetjp_2081_;
}
v_resetjp_2081_:
{
lean_object* v___x_2084_; lean_object* v___x_2085_; size_t v_sz_2086_; size_t v___x_2087_; lean_object* v_startPos_2088_; lean_object* v___x_2089_; lean_object* v_val_2091_; lean_object* v_a_2119_; lean_object* v___f_2121_; lean_object* v___y_2122_; uint8_t v___y_2123_; 
v___x_2084_ = lean_box(0);
v___x_2085_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0));
v_sz_2086_ = lean_array_size(v_a_2079_);
v___x_2087_ = ((size_t)0ULL);
v_startPos_2088_ = lean_array_get_size(v_a_2080_);
v___x_2089_ = lean_st_mk_ref(v_a_2080_);
lean_inc(v___x_2089_);
v___f_2121_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2121_, 0, v___x_2089_);
lean_inc(v_a_2053_);
lean_inc_ref(v_val_2052_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(v_pkg_2054_, v_lakeCache_2055_, v_val_2052_, v_a_2053_, v___y_2056_, v___y_2057_, v___y_2058_, v_a_2079_, v_sz_2086_, v___x_2087_, v___x_2085_, v___f_2121_);
v___y_2122_ = _res.v0;
v___y_2123_ = _res.v1;
}
lean_dec_ref(v___f_2121_);
if (v___y_2123_ == 0)
{
lean_object* v_fst_2124_; 
v_fst_2124_ = lean_ctor_get(v___y_2122_, 0);
lean_inc(v_fst_2124_);
lean_dec(v___y_2122_);
if (!lean_is_scalar(v_fst_2124_))
{
lean_object* v_val_2125_; 
v_val_2125_ = lean_ctor_get(v_fst_2124_, 0);
lean_inc(v_val_2125_);
lean_dec_ref_known(v_fst_2124_, 1);
v_a_2119_ = v_val_2125_;
goto v___jp_2118_;
}
else
{
v_a_2119_ = v___x_2084_;
goto v___jp_2118_;
}
}
else
{
lean_object* v___x_2126_; 
v___x_2126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2126_, 0, v___y_2122_);
v_val_2091_ = v___x_2126_;
goto v___jp_2090_;
}
v___jp_2090_:
{
lean_object* v___x_2092_; 
v___x_2092_ = lean_st_ref_get(v___x_2089_);
lean_dec(v___x_2089_);
if (lean_ptr_tag(v_val_2091_) == 0)
{
lean_object* v___x_2094_; 
lean_dec_ref_known(v_val_2091_, 1);
lean_dec(v_a_2079_);
lean_dec(v_a_2053_);
lean_dec_ref(v_val_2052_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v___x_2092_);
v___x_2094_ = v___x_2075_;
goto v_reusejp_2093_;
}
else
{
lean_object* v_reuseFailAlloc_2098_; 
v_reuseFailAlloc_2098_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2098_, 0, v___x_2092_);
lean_ctor_set(v_reuseFailAlloc_2098_, 1, v_trace_2072_);
lean_ctor_set(v_reuseFailAlloc_2098_, 2, v_buildTime_2073_);
lean_ctor_set_uint8(v_reuseFailAlloc_2098_, sizeof(void*)*3, v_action_2069_);
lean_ctor_set_uint8(v_reuseFailAlloc_2098_, sizeof(void*)*3 + 1, v_wantsRebuild_2070_);
lean_ctor_set_uint8(v_reuseFailAlloc_2098_, sizeof(void*)*3 + 2, v_canceled_2071_);
v___x_2094_ = v_reuseFailAlloc_2098_;
goto v_reusejp_2093_;
}
v_reusejp_2093_:
{
lean_object* v___x_2096_; 
if (v_isShared_2083_ == 0)
{
lean_ctor_set_tag(v___x_2082_, 1);
lean_ctor_set(v___x_2082_, 1, v___x_2094_);
lean_ctor_set(v___x_2082_, 0, v_startPos_2088_);
v___x_2096_ = v___x_2082_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2097_; 
v_reuseFailAlloc_2097_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2097_, 0, v_startPos_2088_);
lean_ctor_set(v_reuseFailAlloc_2097_, 1, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2097_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
return v___x_2096_;
}
}
}
else
{
lean_object* v_a_2099_; 
v_a_2099_ = lean_ctor_get(v_val_2091_, 0);
lean_inc(v_a_2099_);
lean_dec_ref_known(v_val_2091_, 1);
if (lean_obj_tag(v_a_2099_) == 1)
{
lean_object* v_val_2100_; lean_object* v___x_2102_; 
lean_dec(v_a_2079_);
lean_dec(v_a_2053_);
lean_dec_ref(v_val_2052_);
v_val_2100_ = lean_ctor_get(v_a_2099_, 0);
lean_inc(v_val_2100_);
lean_dec_ref_known(v_a_2099_, 1);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v___x_2092_);
v___x_2102_ = v___x_2075_;
goto v_reusejp_2101_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v___x_2092_);
lean_ctor_set(v_reuseFailAlloc_2106_, 1, v_trace_2072_);
lean_ctor_set(v_reuseFailAlloc_2106_, 2, v_buildTime_2073_);
lean_ctor_set_uint8(v_reuseFailAlloc_2106_, sizeof(void*)*3, v_action_2069_);
lean_ctor_set_uint8(v_reuseFailAlloc_2106_, sizeof(void*)*3 + 1, v_wantsRebuild_2070_);
lean_ctor_set_uint8(v_reuseFailAlloc_2106_, sizeof(void*)*3 + 2, v_canceled_2071_);
v___x_2102_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2101_;
}
v_reusejp_2101_:
{
lean_object* v___x_2104_; 
if (v_isShared_2083_ == 0)
{
lean_ctor_set(v___x_2082_, 1, v___x_2102_);
lean_ctor_set(v___x_2082_, 0, v_val_2100_);
v___x_2104_ = v___x_2082_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2105_; 
v_reuseFailAlloc_2105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2105_, 0, v_val_2100_);
lean_ctor_set(v_reuseFailAlloc_2105_, 1, v___x_2102_);
v___x_2104_ = v_reuseFailAlloc_2105_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
return v___x_2104_;
}
}
}
else
{
lean_object* v___x_2107_; uint8_t v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; lean_object* v___x_2113_; 
lean_dec(v_a_2099_);
v___x_2107_ = l_Lake_Internal_noOutputs(v_val_2052_, v_a_2053_, v_maxRevs_2077_, v_a_2079_);
lean_dec(v_a_2079_);
lean_dec(v_a_2053_);
v___x_2108_ = 3;
v___x_2109_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2109_, 0, v___x_2107_);
lean_ctor_set_uint8(v___x_2109_, sizeof(void*)*1, v___x_2108_);
v___x_2110_ = lean_array_get_size(v___x_2092_);
v___x_2111_ = lean_array_push(v___x_2092_, v___x_2109_);
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v___x_2111_);
v___x_2113_ = v___x_2075_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2117_; 
v_reuseFailAlloc_2117_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2117_, 0, v___x_2111_);
lean_ctor_set(v_reuseFailAlloc_2117_, 1, v_trace_2072_);
lean_ctor_set(v_reuseFailAlloc_2117_, 2, v_buildTime_2073_);
lean_ctor_set_uint8(v_reuseFailAlloc_2117_, sizeof(void*)*3, v_action_2069_);
lean_ctor_set_uint8(v_reuseFailAlloc_2117_, sizeof(void*)*3 + 1, v_wantsRebuild_2070_);
lean_ctor_set_uint8(v_reuseFailAlloc_2117_, sizeof(void*)*3 + 2, v_canceled_2071_);
v___x_2113_ = v_reuseFailAlloc_2117_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
lean_object* v___x_2115_; 
if (v_isShared_2083_ == 0)
{
lean_ctor_set_tag(v___x_2082_, 1);
lean_ctor_set(v___x_2082_, 1, v___x_2113_);
lean_ctor_set(v___x_2082_, 0, v___x_2110_);
v___x_2115_ = v___x_2082_;
goto v_reusejp_2114_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v___x_2110_);
lean_ctor_set(v_reuseFailAlloc_2116_, 1, v___x_2113_);
v___x_2115_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2114_;
}
v_reusejp_2114_:
{
return v___x_2115_;
}
}
}
}
}
v___jp_2118_:
{
lean_object* v___x_2120_; 
v___x_2120_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2120_, 0, v_a_2119_);
v_val_2091_ = v___x_2120_;
goto v___jp_2090_;
}
}
}
else
{
lean_object* v_a_2128_; lean_object* v_a_2129_; lean_object* v___x_2131_; uint8_t v_isShared_2132_; uint8_t v_isSharedCheck_2139_; 
lean_dec_ref(v_lakeCache_2055_);
lean_dec_ref(v_pkg_2054_);
lean_dec(v_a_2053_);
lean_dec_ref(v_val_2052_);
v_a_2128_ = lean_ctor_get(v___x_2078_, 0);
v_a_2129_ = lean_ctor_get(v___x_2078_, 1);
v_isSharedCheck_2139_ = !lean_is_exclusive(v___x_2078_);
if (v_isSharedCheck_2139_ == 0)
{
v___x_2131_ = v___x_2078_;
v_isShared_2132_ = v_isSharedCheck_2139_;
goto v_resetjp_2130_;
}
else
{
lean_inc(v_a_2129_);
lean_inc(v_a_2128_);
lean_dec(v___x_2078_);
v___x_2131_ = lean_box(0);
v_isShared_2132_ = v_isSharedCheck_2139_;
goto v_resetjp_2130_;
}
v_resetjp_2130_:
{
lean_object* v___x_2134_; 
if (v_isShared_2076_ == 0)
{
lean_ctor_set(v___x_2075_, 0, v_a_2129_);
v___x_2134_ = v___x_2075_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2138_; 
v_reuseFailAlloc_2138_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2138_, 0, v_a_2129_);
lean_ctor_set(v_reuseFailAlloc_2138_, 1, v_trace_2072_);
lean_ctor_set(v_reuseFailAlloc_2138_, 2, v_buildTime_2073_);
lean_ctor_set_uint8(v_reuseFailAlloc_2138_, sizeof(void*)*3, v_action_2069_);
lean_ctor_set_uint8(v_reuseFailAlloc_2138_, sizeof(void*)*3 + 1, v_wantsRebuild_2070_);
lean_ctor_set_uint8(v_reuseFailAlloc_2138_, sizeof(void*)*3 + 2, v_canceled_2071_);
v___x_2134_ = v_reuseFailAlloc_2138_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
lean_object* v___x_2136_; 
if (v_isShared_2132_ == 0)
{
lean_ctor_set(v___x_2131_, 1, v___x_2134_);
v___x_2136_ = v___x_2131_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_a_2128_);
lean_ctor_set(v_reuseFailAlloc_2137_, 1, v___x_2134_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1___boxed(lean_object* v_dir_2141_, lean_object* v_val_2142_, lean_object* v_a_2143_, lean_object* v_pkg_2144_, lean_object* v_lakeCache_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v_____r_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_){
_start:
{
uint8_t v___y_103917__boxed_2157_; lean_object* v_res_2158_; 
v___y_103917__boxed_2157_ = lean_unbox(v___y_2148_);
v_res_2158_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(v_dir_2141_, v_val_2142_, v_a_2143_, v_pkg_2144_, v_lakeCache_2145_, v___y_2146_, v___y_2147_, v___y_103917__boxed_2157_, v_____r_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
lean_dec_ref(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v___y_2152_);
lean_dec(v___y_2151_);
lean_dec_ref(v___y_2150_);
lean_dec_ref(v___y_2147_);
lean_dec_ref(v___y_2146_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(lean_object* v___x_2162_, lean_object* v_as_2163_, size_t v_sz_2164_, size_t v_i_2165_, lean_object* v_b_2166_){
_start:
{
uint8_t v___x_2167_; 
v___x_2167_ = lean_usize_dec_lt(v_i_2165_, v_sz_2164_);
if (v___x_2167_ == 0)
{
lean_inc_ref(v_b_2166_);
return v_b_2166_;
}
else
{
lean_object* v_a_2168_; lean_object* v_cacheServices_2169_; lean_object* v___x_2170_; lean_object* v___x_2171_; 
v_a_2168_ = lean_array_uget_borrowed(v_as_2163_, v_i_2165_);
v_cacheServices_2169_ = lean_ctor_get(v_a_2168_, 18);
v___x_2170_ = lean_box(0);
v___x_2171_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_cacheServices_2169_, v___x_2162_);
if (!lean_is_scalar(v___x_2171_))
{
lean_object* v___x_2176_; lean_object* v___x_2177_; 
v___x_2176_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2176_, 0, v___x_2171_);
v___x_2177_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2177_, 0, v___x_2176_);
lean_ctor_set(v___x_2177_, 1, v___x_2170_);
return v___x_2177_;
}
else
{
lean_object* v___x_2172_; size_t v___x_2173_; size_t v___x_2174_; 
v___x_2172_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0));
v___x_2173_ = ((size_t)1ULL);
v___x_2174_ = lean_usize_add(v_i_2165_, v___x_2173_);
v_i_2165_ = v___x_2174_;
v_b_2166_ = v___x_2172_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___boxed(lean_object* v___x_2178_, lean_object* v_as_2179_, lean_object* v_sz_2180_, lean_object* v_i_2181_, lean_object* v_b_2182_){
_start:
{
size_t v_sz_boxed_2183_; size_t v_i_boxed_2184_; lean_object* v_res_2185_; 
v_sz_boxed_2183_ = lean_unbox_usize(v_sz_2180_);
lean_dec(v_sz_2180_);
v_i_boxed_2184_ = lean_unbox_usize(v_i_2181_);
lean_dec(v_i_2181_);
v_res_2185_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(v___x_2178_, v_as_2179_, v_sz_boxed_2183_, v_i_boxed_2184_, v_b_2182_);
lean_dec_ref(v_b_2182_);
lean_dec_ref(v_as_2179_);
lean_dec(v___x_2178_);
return v_res_2185_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(lean_object* v_pkg_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_, lean_object* v_a_2200_, lean_object* v_a_2201_){
_start:
{
lean_object* v___y_2204_; lean_object* v___y_2205_; uint8_t v___y_2206_; lean_object* v___y_2207_; lean_object* v___y_2208_; lean_object* v_baseName_2256_; lean_object* v_dir_2257_; lean_object* v_config_2258_; lean_object* v_scope_2259_; lean_object* v___y_2261_; lean_object* v___y_2262_; uint8_t v___y_2263_; lean_object* v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; uint8_t v___y_2267_; lean_object* v___y_2268_; uint8_t v___y_2269_; lean_object* v___y_2270_; uint8_t v___y_2271_; lean_object* v_downloadCacheService_x3f_2280_; 
v_baseName_2256_ = lean_ctor_get(v_pkg_2195_, 1);
v_dir_2257_ = lean_ctor_get(v_pkg_2195_, 4);
v_config_2258_ = lean_ctor_get(v_pkg_2195_, 6);
v_scope_2259_ = lean_ctor_get(v_pkg_2195_, 10);
v_downloadCacheService_x3f_2280_ = lean_ctor_get(v_config_2258_, 12);
if (!lean_is_scalar(v_downloadCacheService_x3f_2280_))
{
lean_object* v_toLeanConfig_2298_; uint8_t v_bootstrap_2299_; uint8_t v_fixedToolchain_2300_; lean_object* v_val_2301_; lean_object* v_log_2302_; uint8_t v_action_2303_; uint8_t v_wantsRebuild_2304_; uint8_t v_canceled_2305_; lean_object* v_trace_2306_; lean_object* v_buildTime_2307_; lean_object* v_toContext_2319_; lean_object* v_lakeEnv_2320_; lean_object* v_lakeConfig_2321_; lean_object* v_lakeCache_2322_; lean_object* v_packages_2323_; lean_object* v___y_2325_; lean_object* v___y_2326_; lean_object* v___y_2327_; uint8_t v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; uint8_t v___y_2331_; lean_object* v_a_2332_; lean_object* v_a_2333_; lean_object* v___y_2346_; lean_object* v___y_2347_; lean_object* v___y_2348_; lean_object* v___y_2349_; uint8_t v___y_2350_; uint8_t v___y_2351_; lean_object* v___y_2352_; lean_object* v___y_2353_; lean_object* v___y_2369_; uint8_t v___y_2370_; lean_object* v___y_2371_; lean_object* v___y_2372_; lean_object* v___y_2373_; uint8_t v___y_2374_; lean_object* v___y_2375_; lean_object* v___y_2380_; lean_object* v___y_2381_; uint8_t v___y_2382_; lean_object* v_val_2389_; lean_object* v_cacheServices_2410_; lean_object* v___x_2411_; lean_object* v___x_2412_; lean_object* v___x_2413_; 
v_toLeanConfig_2298_ = lean_ctor_get(v_config_2258_, 1);
v_bootstrap_2299_ = lean_ctor_get_uint8(v_config_2258_, sizeof(void*)*29);
v_fixedToolchain_2300_ = lean_ctor_get_uint8(v_config_2258_, sizeof(void*)*29 + 6);
v_val_2301_ = lean_ctor_get(v_downloadCacheService_x3f_2280_, 0);
v_log_2302_ = lean_ctor_get(v_a_2201_, 0);
lean_inc_ref(v_log_2302_);
v_action_2303_ = lean_ctor_get_uint8(v_a_2201_, sizeof(void*)*3);
v_wantsRebuild_2304_ = lean_ctor_get_uint8(v_a_2201_, sizeof(void*)*3 + 1);
v_canceled_2305_ = lean_ctor_get_uint8(v_a_2201_, sizeof(void*)*3 + 2);
v_trace_2306_ = lean_ctor_get(v_a_2201_, 1);
lean_inc_ref(v_trace_2306_);
v_buildTime_2307_ = lean_ctor_get(v_a_2201_, 2);
lean_inc(v_buildTime_2307_);
v_toContext_2319_ = lean_ctor_get(v_a_2200_, 1);
v_lakeEnv_2320_ = lean_ctor_get(v_toContext_2319_, 0);
v_lakeConfig_2321_ = lean_ctor_get(v_toContext_2319_, 1);
v_lakeCache_2322_ = lean_ctor_get(v_toContext_2319_, 2);
v_packages_2323_ = lean_ctor_get(v_toContext_2319_, 4);
v_cacheServices_2410_ = lean_ctor_get(v_lakeConfig_2321_, 3);
v___x_2411_ = lean_box(0);
lean_inc(v_val_2301_);
v___x_2412_ = l_Lean_Name_str___override(v___x_2411_, v_val_2301_);
v___x_2413_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_cacheServices_2410_, v___x_2412_);
if (!lean_is_scalar(v___x_2413_))
{
lean_object* v_val_2421_; 
lean_dec(v___x_2412_);
v_val_2421_ = lean_ctor_get(v___x_2413_, 0);
lean_inc(v_val_2421_);
lean_dec_ref_known(v___x_2413_, 1);
v_val_2389_ = v_val_2421_;
goto v___jp_2388_;
}
else
{
lean_object* v___x_2414_; size_t v_sz_2415_; size_t v___x_2416_; lean_object* v___x_2417_; lean_object* v_fst_2418_; 
v___x_2414_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0));
v_sz_2415_ = lean_array_size(v_packages_2323_);
v___x_2416_ = ((size_t)0ULL);
v___x_2417_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(v___x_2412_, v_packages_2323_, v_sz_2415_, v___x_2416_, v___x_2414_);
lean_dec(v___x_2412_);
v_fst_2418_ = lean_ctor_get(v___x_2417_, 0);
lean_inc(v_fst_2418_);
lean_dec_ref(v___x_2417_);
if (!lean_is_scalar(v_fst_2418_))
{
lean_object* v_val_2419_; 
v_val_2419_ = lean_ctor_get(v_fst_2418_, 0);
lean_inc(v_val_2419_);
lean_dec_ref_known(v_fst_2418_, 1);
if (lean_obj_tag(v_val_2419_) == 1)
{
lean_object* v_val_2420_; 
v_val_2420_ = lean_ctor_get(v_val_2419_, 0);
lean_inc(v_val_2420_);
lean_dec_ref_known(v_val_2419_, 1);
v_val_2389_ = v_val_2420_;
goto v___jp_2388_;
}
else
{
lean_inc(v_val_2301_);
lean_dec(v_val_2419_);
lean_dec_ref(v_a_2201_);
lean_dec_ref(v_a_2196_);
lean_dec_ref(v_pkg_2195_);
goto v___jp_2308_;
}
}
else
{
lean_inc(v_val_2301_);
lean_dec_ref(v_a_2201_);
lean_dec_ref(v_a_2196_);
lean_dec_ref(v_pkg_2195_);
goto v___jp_2308_;
}
}
v___jp_2308_:
{
lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2311_; lean_object* v___x_2312_; uint8_t v___x_2313_; lean_object* v___x_2314_; lean_object* v___x_2315_; lean_object* v___x_2316_; lean_object* v___x_2317_; lean_object* v___x_2318_; 
v___x_2309_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__2));
v___x_2310_ = lean_string_append(v___x_2309_, v_val_2301_);
lean_dec(v_val_2301_);
v___x_2311_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__3));
v___x_2312_ = lean_string_append(v___x_2310_, v___x_2311_);
v___x_2313_ = 3;
v___x_2314_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2314_, 0, v___x_2312_);
lean_ctor_set_uint8(v___x_2314_, sizeof(void*)*1, v___x_2313_);
v___x_2315_ = lean_array_get_size(v_log_2302_);
v___x_2316_ = lean_array_push(v_log_2302_, v___x_2314_);
v___x_2317_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2317_, 0, v___x_2316_);
lean_ctor_set(v___x_2317_, 1, v_trace_2306_);
lean_ctor_set(v___x_2317_, 2, v_buildTime_2307_);
lean_ctor_set_uint8(v___x_2317_, sizeof(void*)*3, v_action_2303_);
lean_ctor_set_uint8(v___x_2317_, sizeof(void*)*3 + 1, v_wantsRebuild_2304_);
lean_ctor_set_uint8(v___x_2317_, sizeof(void*)*3 + 2, v_canceled_2305_);
v___x_2318_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2318_, 0, v___x_2315_);
lean_ctor_set(v___x_2318_, 1, v___x_2317_);
return v___x_2318_;
}
v___jp_2324_:
{
lean_object* v_log_2334_; uint8_t v_action_2335_; uint8_t v_wantsRebuild_2336_; uint8_t v_canceled_2337_; lean_object* v_trace_2338_; lean_object* v_buildTime_2339_; lean_object* v___x_2340_; lean_object* v___f_2341_; uint8_t v___x_2342_; 
v_log_2334_ = lean_ctor_get(v_a_2333_, 0);
v_action_2335_ = lean_ctor_get_uint8(v_a_2333_, sizeof(void*)*3);
v_wantsRebuild_2336_ = lean_ctor_get_uint8(v_a_2333_, sizeof(void*)*3 + 1);
v_canceled_2337_ = lean_ctor_get_uint8(v_a_2333_, sizeof(void*)*3 + 2);
v_trace_2338_ = lean_ctor_get(v_a_2333_, 1);
v_buildTime_2339_ = lean_ctor_get(v_a_2333_, 2);
v___x_2340_ = lean_box(v___y_2328_);
lean_inc_ref(v___y_2325_);
lean_inc_ref(v___y_2327_);
lean_inc_ref(v_lakeCache_2322_);
lean_inc_ref(v_pkg_2195_);
lean_inc(v_a_2332_);
lean_inc_ref(v___y_2326_);
lean_inc_ref_n(v_dir_2257_, 2);
v___f_2341_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1___boxed), 16, 8);
lean_closure_set(v___f_2341_, 0, v_dir_2257_);
lean_closure_set(v___f_2341_, 1, v___y_2326_);
lean_closure_set(v___f_2341_, 2, v_a_2332_);
lean_closure_set(v___f_2341_, 3, v_pkg_2195_);
lean_closure_set(v___f_2341_, 4, v_lakeCache_2322_);
lean_closure_set(v___f_2341_, 5, v___y_2327_);
lean_closure_set(v___f_2341_, 6, v___y_2325_);
lean_closure_set(v___f_2341_, 7, v___x_2340_);
v___x_2342_ = l_Lake_GitRepo_hasNoDiff(v_dir_2257_);
if (v___x_2342_ == 0)
{
lean_inc(v_buildTime_2339_);
lean_inc_ref(v_trace_2338_);
lean_inc_ref(v_log_2334_);
lean_dec_ref(v_a_2333_);
lean_dec_ref(v___y_2326_);
lean_dec_ref(v___y_2325_);
v___y_2261_ = v___f_2341_;
v___y_2262_ = v___y_2329_;
v___y_2263_ = v_canceled_2337_;
v___y_2264_ = v_log_2334_;
v___y_2265_ = v_buildTime_2339_;
v___y_2266_ = v_trace_2338_;
v___y_2267_ = v_action_2335_;
v___y_2268_ = v___y_2330_;
v___y_2269_ = v_wantsRebuild_2336_;
v___y_2270_ = v_a_2332_;
v___y_2271_ = v___y_2331_;
goto v___jp_2260_;
}
else
{
if (v___y_2331_ == 0)
{
lean_object* v___x_2343_; lean_object* v___x_2344_; 
lean_dec_ref(v___f_2341_);
v___x_2343_ = lean_box(0);
lean_inc_ref(v_lakeCache_2322_);
lean_inc_ref(v_pkg_2195_);
lean_inc(v_a_2332_);
lean_inc_ref(v_dir_2257_);
v___x_2344_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(v_dir_2257_, v___y_2326_, v_a_2332_, v_pkg_2195_, v_lakeCache_2322_, v___y_2327_, v___y_2325_, v___y_2328_, v___x_2343_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_, v_a_2333_);
lean_dec_ref(v_a_2196_);
lean_dec_ref(v___y_2325_);
v___y_2204_ = v___y_2329_;
v___y_2205_ = v___y_2330_;
v___y_2206_ = v___y_2331_;
v___y_2207_ = v_a_2332_;
v___y_2208_ = v___x_2344_;
goto v___jp_2203_;
}
else
{
lean_inc(v_buildTime_2339_);
lean_inc_ref(v_trace_2338_);
lean_inc_ref(v_log_2334_);
lean_dec_ref(v_a_2333_);
lean_dec_ref(v___y_2326_);
lean_dec_ref(v___y_2325_);
v___y_2261_ = v___f_2341_;
v___y_2262_ = v___y_2329_;
v___y_2263_ = v_canceled_2337_;
v___y_2264_ = v_log_2334_;
v___y_2265_ = v_buildTime_2339_;
v___y_2266_ = v_trace_2338_;
v___y_2267_ = v_action_2335_;
v___y_2268_ = v___y_2330_;
v___y_2269_ = v_wantsRebuild_2336_;
v___y_2270_ = v_a_2332_;
v___y_2271_ = v___y_2331_;
goto v___jp_2260_;
}
}
}
v___jp_2345_:
{
uint8_t v_isReservoir_2354_; 
v_isReservoir_2354_ = lean_ctor_get_uint8(v___y_2346_, sizeof(void*)*6 + 1);
if (v_isReservoir_2354_ == 0)
{
lean_object* v___x_2355_; 
lean_dec(v_buildTime_2307_);
lean_dec_ref(v_trace_2306_);
lean_dec_ref(v_log_2302_);
v___x_2355_ = lean_box(0);
v___y_2325_ = v___y_2353_;
v___y_2326_ = v___y_2347_;
v___y_2327_ = v___y_2348_;
v___y_2328_ = v___y_2351_;
v___y_2329_ = v___y_2346_;
v___y_2330_ = v___y_2349_;
v___y_2331_ = v___y_2350_;
v_a_2332_ = v___x_2355_;
v_a_2333_ = v___y_2352_;
goto v___jp_2324_;
}
else
{
lean_object* v___x_2356_; lean_object* v___x_2357_; uint8_t v___x_2358_; 
v___x_2356_ = lean_string_utf8_byte_size(v_scope_2259_);
v___x_2357_ = lean_unsigned_to_nat(0u);
v___x_2358_ = lean_nat_dec_eq(v___x_2356_, v___x_2357_);
if (v___x_2358_ == 0)
{
lean_object* v___x_2359_; 
lean_dec(v_buildTime_2307_);
lean_dec_ref(v_trace_2306_);
lean_dec_ref(v_log_2302_);
lean_inc_ref(v_pkg_2195_);
v___x_2359_ = l___private_Lake_Config_Package_0__Lake_Package_reservoirScope(v_pkg_2195_);
v___y_2325_ = v___y_2353_;
v___y_2326_ = v___y_2347_;
v___y_2327_ = v___y_2348_;
v___y_2328_ = v___y_2351_;
v___y_2329_ = v___y_2346_;
v___y_2330_ = v___y_2349_;
v___y_2331_ = v___y_2350_;
v_a_2332_ = v___x_2359_;
v_a_2333_ = v___y_2352_;
goto v___jp_2324_;
}
else
{
lean_object* v___x_2360_; lean_object* v___x_2361_; uint8_t v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; lean_object* v___x_2366_; lean_object* v___x_2367_; 
lean_inc(v_baseName_2256_);
lean_dec_ref(v___y_2353_);
lean_dec_ref(v___y_2352_);
lean_dec_ref(v___y_2349_);
lean_dec_ref(v___y_2347_);
lean_dec_ref(v___y_2346_);
lean_dec_ref(v_a_2196_);
lean_dec_ref(v_pkg_2195_);
v___x_2360_ = l_Lean_Name_toString(v_baseName_2256_, v___y_2350_);
v___x_2361_ = l_Lake_Internal_packageNotReservoir(v___x_2360_);
v___x_2362_ = 3;
v___x_2363_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2363_, 0, v___x_2361_);
lean_ctor_set_uint8(v___x_2363_, sizeof(void*)*1, v___x_2362_);
v___x_2364_ = lean_array_get_size(v_log_2302_);
v___x_2365_ = lean_array_push(v_log_2302_, v___x_2363_);
v___x_2366_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2366_, 0, v___x_2365_);
lean_ctor_set(v___x_2366_, 1, v_trace_2306_);
lean_ctor_set(v___x_2366_, 2, v_buildTime_2307_);
lean_ctor_set_uint8(v___x_2366_, sizeof(void*)*3, v_action_2303_);
lean_ctor_set_uint8(v___x_2366_, sizeof(void*)*3 + 1, v_wantsRebuild_2304_);
lean_ctor_set_uint8(v___x_2366_, sizeof(void*)*3 + 2, v_canceled_2305_);
v___x_2367_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2364_);
lean_ctor_set(v___x_2367_, 1, v___x_2366_);
return v___x_2367_;
}
}
}
v___jp_2368_:
{
if (v_fixedToolchain_2300_ == 0)
{
if (v_bootstrap_2299_ == 0)
{
lean_object* v_toolchain_2376_; 
v_toolchain_2376_ = lean_ctor_get(v___y_2373_, 20);
lean_inc_ref(v_toolchain_2376_);
lean_dec_ref(v___y_2373_);
v___y_2346_ = v___y_2371_;
v___y_2347_ = v___y_2369_;
v___y_2348_ = v___y_2375_;
v___y_2349_ = v___y_2372_;
v___y_2350_ = v___y_2374_;
v___y_2351_ = v___y_2370_;
v___y_2352_ = v_a_2201_;
v___y_2353_ = v_toolchain_2376_;
goto v___jp_2345_;
}
else
{
lean_object* v___x_2377_; 
lean_dec_ref(v___y_2373_);
v___x_2377_ = l_Lake_CacheToolchain_none;
v___y_2346_ = v___y_2371_;
v___y_2347_ = v___y_2369_;
v___y_2348_ = v___y_2375_;
v___y_2349_ = v___y_2372_;
v___y_2350_ = v___y_2374_;
v___y_2351_ = v___y_2370_;
v___y_2352_ = v_a_2201_;
v___y_2353_ = v___x_2377_;
goto v___jp_2345_;
}
}
else
{
lean_object* v___x_2378_; 
lean_dec_ref(v___y_2373_);
v___x_2378_ = l_Lake_CacheToolchain_none;
v___y_2346_ = v___y_2371_;
v___y_2347_ = v___y_2369_;
v___y_2348_ = v___y_2375_;
v___y_2349_ = v___y_2372_;
v___y_2350_ = v___y_2374_;
v___y_2351_ = v___y_2370_;
v___y_2352_ = v_a_2201_;
v___y_2353_ = v___x_2378_;
goto v___jp_2345_;
}
}
v___jp_2379_:
{
lean_object* v_platformIndependent_2383_; lean_object* v___x_2384_; uint8_t v___x_2385_; 
v_platformIndependent_2383_ = lean_ctor_get(v_toLeanConfig_2298_, 10);
v___x_2384_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__4));
v___x_2385_ = l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(v_platformIndependent_2383_, v___x_2384_);
if (v___x_2385_ == 0)
{
lean_object* v___x_2386_; 
v___x_2386_ = l_Lake_CachePlatform_system;
lean_inc_ref(v_lakeEnv_2320_);
lean_inc_ref(v_lakeCache_2322_);
v___y_2369_ = v___y_2380_;
v___y_2370_ = v___y_2382_;
v___y_2371_ = v___y_2381_;
v___y_2372_ = v_lakeCache_2322_;
v___y_2373_ = v_lakeEnv_2320_;
v___y_2374_ = v___y_2382_;
v___y_2375_ = v___x_2386_;
goto v___jp_2368_;
}
else
{
lean_object* v___x_2387_; 
v___x_2387_ = l_Lake_CachePlatform_none;
lean_inc_ref(v_lakeEnv_2320_);
lean_inc_ref(v_lakeCache_2322_);
v___y_2369_ = v___y_2380_;
v___y_2370_ = v___y_2382_;
v___y_2371_ = v___y_2381_;
v___y_2372_ = v_lakeCache_2322_;
v___y_2373_ = v_lakeEnv_2320_;
v___y_2374_ = v___y_2382_;
v___y_2375_ = v___x_2387_;
goto v___jp_2368_;
}
}
v___jp_2388_:
{
uint8_t v_hasPackageScopes_2390_; 
v_hasPackageScopes_2390_ = lean_ctor_get_uint8(v_val_2389_, sizeof(void*)*6);
if (v_hasPackageScopes_2390_ == 0)
{
lean_inc_ref(v_val_2389_);
v___y_2380_ = v_val_2389_;
v___y_2381_ = v_val_2389_;
v___y_2382_ = v_hasPackageScopes_2390_;
goto v___jp_2379_;
}
else
{
uint8_t v_isReservoir_2391_; 
v_isReservoir_2391_ = lean_ctor_get_uint8(v_val_2389_, sizeof(void*)*6 + 1);
if (v_isReservoir_2391_ == 0)
{
lean_object* v___x_2393_; uint8_t v_isShared_2394_; uint8_t v_isSharedCheck_2405_; 
lean_inc(v_val_2301_);
lean_inc(v_baseName_2256_);
lean_dec_ref(v_val_2389_);
lean_dec_ref(v_a_2196_);
lean_dec_ref(v_pkg_2195_);
v_isSharedCheck_2405_ = !lean_is_exclusive(v_a_2201_);
if (v_isSharedCheck_2405_ == 0)
{
lean_object* v_unused_2406_; lean_object* v_unused_2407_; lean_object* v_unused_2408_; 
v_unused_2406_ = lean_ctor_get(v_a_2201_, 2);
lean_dec(v_unused_2406_);
v_unused_2407_ = lean_ctor_get(v_a_2201_, 1);
lean_dec(v_unused_2407_);
v_unused_2408_ = lean_ctor_get(v_a_2201_, 0);
lean_dec(v_unused_2408_);
v___x_2393_ = v_a_2201_;
v_isShared_2394_ = v_isSharedCheck_2405_;
goto v_resetjp_2392_;
}
else
{
lean_dec(v_a_2201_);
v___x_2393_ = lean_box(0);
v_isShared_2394_ = v_isSharedCheck_2405_;
goto v_resetjp_2392_;
}
v_resetjp_2392_:
{
lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; lean_object* v___x_2398_; lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2402_; 
v___x_2395_ = l_Lean_Name_toString(v_baseName_2256_, v_isReservoir_2391_);
v___x_2396_ = l_Lake_Internal_packageServiceRequiresScope(v___x_2395_, v_val_2301_);
lean_dec(v_val_2301_);
v___x_2397_ = 3;
v___x_2398_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2398_, 0, v___x_2396_);
lean_ctor_set_uint8(v___x_2398_, sizeof(void*)*1, v___x_2397_);
v___x_2399_ = lean_array_get_size(v_log_2302_);
v___x_2400_ = lean_array_push(v_log_2302_, v___x_2398_);
if (v_isShared_2394_ == 0)
{
lean_ctor_set(v___x_2393_, 0, v___x_2400_);
v___x_2402_ = v___x_2393_;
goto v_reusejp_2401_;
}
else
{
lean_object* v_reuseFailAlloc_2404_; 
v_reuseFailAlloc_2404_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2404_, 0, v___x_2400_);
lean_ctor_set(v_reuseFailAlloc_2404_, 1, v_trace_2306_);
lean_ctor_set(v_reuseFailAlloc_2404_, 2, v_buildTime_2307_);
lean_ctor_set_uint8(v_reuseFailAlloc_2404_, sizeof(void*)*3, v_action_2303_);
lean_ctor_set_uint8(v_reuseFailAlloc_2404_, sizeof(void*)*3 + 1, v_wantsRebuild_2304_);
lean_ctor_set_uint8(v_reuseFailAlloc_2404_, sizeof(void*)*3 + 2, v_canceled_2305_);
v___x_2402_ = v_reuseFailAlloc_2404_;
goto v_reusejp_2401_;
}
v_reusejp_2401_:
{
lean_object* v___x_2403_; 
v___x_2403_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2403_, 0, v___x_2399_);
lean_ctor_set(v___x_2403_, 1, v___x_2402_);
return v___x_2403_;
}
}
}
else
{
uint8_t v___x_2409_; 
v___x_2409_ = 0;
lean_inc_ref(v_val_2389_);
v___y_2380_ = v_val_2389_;
v___y_2381_ = v_val_2389_;
v___y_2382_ = v___x_2409_;
goto v___jp_2379_;
}
}
}
}
else
{
lean_object* v_log_2281_; uint8_t v_action_2282_; uint8_t v_wantsRebuild_2283_; uint8_t v_canceled_2284_; lean_object* v_trace_2285_; lean_object* v_buildTime_2286_; lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2297_; 
lean_dec_ref(v_a_2196_);
lean_dec_ref(v_pkg_2195_);
v_log_2281_ = lean_ctor_get(v_a_2201_, 0);
v_action_2282_ = lean_ctor_get_uint8(v_a_2201_, sizeof(void*)*3);
v_wantsRebuild_2283_ = lean_ctor_get_uint8(v_a_2201_, sizeof(void*)*3 + 1);
v_canceled_2284_ = lean_ctor_get_uint8(v_a_2201_, sizeof(void*)*3 + 2);
v_trace_2285_ = lean_ctor_get(v_a_2201_, 1);
v_buildTime_2286_ = lean_ctor_get(v_a_2201_, 2);
v_isSharedCheck_2297_ = !lean_is_exclusive(v_a_2201_);
if (v_isSharedCheck_2297_ == 0)
{
v___x_2288_ = v_a_2201_;
v_isShared_2289_ = v_isSharedCheck_2297_;
goto v_resetjp_2287_;
}
else
{
lean_inc(v_buildTime_2286_);
lean_inc(v_trace_2285_);
lean_inc(v_log_2281_);
lean_dec(v_a_2201_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2297_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; lean_object* v___x_2292_; lean_object* v___x_2294_; 
v___x_2290_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__1));
v___x_2291_ = lean_array_get_size(v_log_2281_);
v___x_2292_ = lean_array_push(v_log_2281_, v___x_2290_);
if (v_isShared_2289_ == 0)
{
lean_ctor_set(v___x_2288_, 0, v___x_2292_);
v___x_2294_ = v___x_2288_;
goto v_reusejp_2293_;
}
else
{
lean_object* v_reuseFailAlloc_2296_; 
v_reuseFailAlloc_2296_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2296_, 0, v___x_2292_);
lean_ctor_set(v_reuseFailAlloc_2296_, 1, v_trace_2285_);
lean_ctor_set(v_reuseFailAlloc_2296_, 2, v_buildTime_2286_);
lean_ctor_set_uint8(v_reuseFailAlloc_2296_, sizeof(void*)*3, v_action_2282_);
lean_ctor_set_uint8(v_reuseFailAlloc_2296_, sizeof(void*)*3 + 1, v_wantsRebuild_2283_);
lean_ctor_set_uint8(v_reuseFailAlloc_2296_, sizeof(void*)*3 + 2, v_canceled_2284_);
v___x_2294_ = v_reuseFailAlloc_2296_;
goto v_reusejp_2293_;
}
v_reusejp_2293_:
{
lean_object* v___x_2295_; 
v___x_2295_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2295_, 0, v___x_2291_);
lean_ctor_set(v___x_2295_, 1, v___x_2294_);
return v___x_2295_;
}
}
}
v___jp_2203_:
{
if (lean_ptr_tag(v___y_2208_) == 0)
{
lean_object* v_a_2209_; lean_object* v_a_2210_; lean_object* v___x_2212_; uint8_t v_isShared_2213_; uint8_t v_isSharedCheck_2246_; 
v_a_2209_ = lean_ctor_get(v___y_2208_, 1);
v_a_2210_ = lean_ctor_get(v___y_2208_, 0);
v_isSharedCheck_2246_ = !lean_is_exclusive(v___y_2208_);
if (v_isSharedCheck_2246_ == 0)
{
v___x_2212_ = v___y_2208_;
v_isShared_2213_ = v_isSharedCheck_2246_;
goto v_resetjp_2211_;
}
else
{
lean_inc(v_a_2209_);
lean_inc(v_a_2210_);
lean_dec(v___y_2208_);
v___x_2212_ = lean_box(0);
v_isShared_2213_ = v_isSharedCheck_2246_;
goto v_resetjp_2211_;
}
v_resetjp_2211_:
{
lean_object* v_name_x3f_2214_; lean_object* v_log_2215_; uint8_t v_action_2216_; uint8_t v_wantsRebuild_2217_; uint8_t v_canceled_2218_; lean_object* v_trace_2219_; lean_object* v_buildTime_2220_; lean_object* v___x_2221_; lean_object* v___x_2222_; lean_object* v___y_2223_; uint8_t v___y_2224_; 
v_name_x3f_2214_ = lean_ctor_get(v___y_2204_, 0);
lean_inc(v_name_x3f_2214_);
lean_dec_ref(v___y_2204_);
v_log_2215_ = lean_ctor_get(v_a_2209_, 0);
v_action_2216_ = lean_ctor_get_uint8(v_a_2209_, sizeof(void*)*3);
v_wantsRebuild_2217_ = lean_ctor_get_uint8(v_a_2209_, sizeof(void*)*3 + 1);
v_canceled_2218_ = lean_ctor_get_uint8(v_a_2209_, sizeof(void*)*3 + 2);
v_trace_2219_ = lean_ctor_get(v_a_2209_, 1);
v_buildTime_2220_ = lean_ctor_get(v_a_2209_, 2);
v___x_2221_ = l_Lake_Package_cacheScope(v_pkg_2195_);
v___x_2222_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2222_, 0, v___y_2207_);
{
struct lean_results_1 _res = l_Lake_Cache_writeMap(v___y_2205_, v___x_2221_, v_a_2210_, v_name_x3f_2214_, v___x_2222_, v___y_2206_);
v___y_2223_ = _res.v0;
v___y_2224_ = _res.v1;
}
lean_dec(v_a_2210_);
if (v___y_2224_ == 0)
{
lean_object* v___x_2226_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set(v___x_2212_, 0, v___y_2223_);
v___x_2226_ = v___x_2212_;
goto v_reusejp_2225_;
}
else
{
lean_object* v_reuseFailAlloc_2227_; 
v_reuseFailAlloc_2227_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2227_, 0, v___y_2223_);
lean_ctor_set(v_reuseFailAlloc_2227_, 1, v_a_2209_);
v___x_2226_ = v_reuseFailAlloc_2227_;
goto v_reusejp_2225_;
}
v_reusejp_2225_:
{
return v___x_2226_;
}
}
else
{
lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2242_; 
lean_inc(v_buildTime_2220_);
lean_inc_ref(v_trace_2219_);
lean_inc_ref(v_log_2215_);
v_isSharedCheck_2242_ = !lean_is_exclusive(v_a_2209_);
if (v_isSharedCheck_2242_ == 0)
{
lean_object* v_unused_2243_; lean_object* v_unused_2244_; lean_object* v_unused_2245_; 
v_unused_2243_ = lean_ctor_get(v_a_2209_, 2);
lean_dec(v_unused_2243_);
v_unused_2244_ = lean_ctor_get(v_a_2209_, 1);
lean_dec(v_unused_2244_);
v_unused_2245_ = lean_ctor_get(v_a_2209_, 0);
lean_dec(v_unused_2245_);
v___x_2229_ = v_a_2209_;
v_isShared_2230_ = v_isSharedCheck_2242_;
goto v_resetjp_2228_;
}
else
{
lean_dec(v_a_2209_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2242_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v___x_2231_; uint8_t v___x_2232_; lean_object* v___x_2233_; lean_object* v___x_2234_; lean_object* v___x_2235_; lean_object* v___x_2237_; 
v___x_2231_ = lean_io_error_to_string(v___y_2223_);
v___x_2232_ = 3;
v___x_2233_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2233_, 0, v___x_2231_);
lean_ctor_set_uint8(v___x_2233_, sizeof(void*)*1, v___x_2232_);
v___x_2234_ = lean_array_get_size(v_log_2215_);
v___x_2235_ = lean_array_push(v_log_2215_, v___x_2233_);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 0, v___x_2235_);
v___x_2237_ = v___x_2229_;
goto v_reusejp_2236_;
}
else
{
lean_object* v_reuseFailAlloc_2241_; 
v_reuseFailAlloc_2241_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2241_, 0, v___x_2235_);
lean_ctor_set(v_reuseFailAlloc_2241_, 1, v_trace_2219_);
lean_ctor_set(v_reuseFailAlloc_2241_, 2, v_buildTime_2220_);
lean_ctor_set_uint8(v_reuseFailAlloc_2241_, sizeof(void*)*3, v_action_2216_);
lean_ctor_set_uint8(v_reuseFailAlloc_2241_, sizeof(void*)*3 + 1, v_wantsRebuild_2217_);
lean_ctor_set_uint8(v_reuseFailAlloc_2241_, sizeof(void*)*3 + 2, v_canceled_2218_);
v___x_2237_ = v_reuseFailAlloc_2241_;
goto v_reusejp_2236_;
}
v_reusejp_2236_:
{
lean_object* v___x_2239_; 
if (v_isShared_2213_ == 0)
{
lean_ctor_set_tag(v___x_2212_, 1);
lean_ctor_set(v___x_2212_, 1, v___x_2237_);
lean_ctor_set(v___x_2212_, 0, v___x_2234_);
v___x_2239_ = v___x_2212_;
goto v_reusejp_2238_;
}
else
{
lean_object* v_reuseFailAlloc_2240_; 
v_reuseFailAlloc_2240_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2240_, 0, v___x_2234_);
lean_ctor_set(v_reuseFailAlloc_2240_, 1, v___x_2237_);
v___x_2239_ = v_reuseFailAlloc_2240_;
goto v_reusejp_2238_;
}
v_reusejp_2238_:
{
return v___x_2239_;
}
}
}
}
}
}
else
{
lean_object* v_a_2247_; lean_object* v_a_2248_; lean_object* v___x_2250_; uint8_t v_isShared_2251_; uint8_t v_isSharedCheck_2255_; 
lean_dec(v___y_2207_);
lean_dec_ref(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec_ref(v_pkg_2195_);
v_a_2247_ = lean_ctor_get(v___y_2208_, 0);
v_a_2248_ = lean_ctor_get(v___y_2208_, 1);
v_isSharedCheck_2255_ = !lean_is_exclusive(v___y_2208_);
if (v_isSharedCheck_2255_ == 0)
{
v___x_2250_ = v___y_2208_;
v_isShared_2251_ = v_isSharedCheck_2255_;
goto v_resetjp_2249_;
}
else
{
lean_inc(v_a_2248_);
lean_inc(v_a_2247_);
lean_dec(v___y_2208_);
v___x_2250_ = lean_box(0);
v_isShared_2251_ = v_isSharedCheck_2255_;
goto v_resetjp_2249_;
}
v_resetjp_2249_:
{
lean_object* v___x_2253_; 
if (v_isShared_2251_ == 0)
{
v___x_2253_ = v___x_2250_;
goto v_reusejp_2252_;
}
else
{
lean_object* v_reuseFailAlloc_2254_; 
v_reuseFailAlloc_2254_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2254_, 0, v_a_2247_);
lean_ctor_set(v_reuseFailAlloc_2254_, 1, v_a_2248_);
v___x_2253_ = v_reuseFailAlloc_2254_;
goto v_reusejp_2252_;
}
v_reusejp_2252_:
{
return v___x_2253_;
}
}
}
}
v___jp_2260_:
{
lean_object* v___x_2272_; lean_object* v___x_2273_; uint8_t v___x_2274_; lean_object* v___x_2275_; lean_object* v___x_2276_; lean_object* v___x_2277_; lean_object* v___x_2278_; lean_object* v___x_2279_; 
lean_inc(v_baseName_2256_);
v___x_2272_ = l_Lean_Name_toString(v_baseName_2256_, v___y_2271_);
v___x_2273_ = l_Lake_Internal_packageHasChanges(v___x_2272_);
v___x_2274_ = 2;
v___x_2275_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2275_, 0, v___x_2273_);
lean_ctor_set_uint8(v___x_2275_, sizeof(void*)*1, v___x_2274_);
v___x_2276_ = lean_box(0);
v___x_2277_ = lean_array_push(v___y_2264_, v___x_2275_);
v___x_2278_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2278_, 0, v___x_2277_);
lean_ctor_set(v___x_2278_, 1, v___y_2266_);
lean_ctor_set(v___x_2278_, 2, v___y_2265_);
lean_ctor_set_uint8(v___x_2278_, sizeof(void*)*3, v___y_2267_);
lean_ctor_set_uint8(v___x_2278_, sizeof(void*)*3 + 1, v___y_2269_);
lean_ctor_set_uint8(v___x_2278_, sizeof(void*)*3 + 2, v___y_2263_);
lean_inc_ref(v_a_2200_);
lean_inc_ref(v_a_2199_);
lean_inc(v_a_2198_);
lean_inc(v_a_2197_);
v___x_2279_ = lean_apply_8(v___y_2261_, v___x_2276_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_, v_a_2200_, v___x_2278_, lean_box(0));
v___y_2204_ = v___y_2262_;
v___y_2205_ = v___y_2268_;
v___y_2206_ = v___y_2271_;
v___y_2207_ = v___y_2270_;
v___y_2208_ = v___x_2279_;
goto v___jp_2203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___boxed(lean_object* v_pkg_2422_, lean_object* v_a_2423_, lean_object* v_a_2424_, lean_object* v_a_2425_, lean_object* v_a_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_){
_start:
{
lean_object* v_res_2430_; 
v_res_2430_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(v_pkg_2422_, v_a_2423_, v_a_2424_, v_a_2425_, v_a_2426_, v_a_2427_, v_a_2428_);
lean_dec_ref(v_a_2427_);
lean_dec_ref(v_a_2426_);
lean_dec(v_a_2425_);
lean_dec(v_a_2424_);
return v_res_2430_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__0(lean_object* v_pkg_2431_, lean_object* v___y_2432_, lean_object* v___y_2433_, lean_object* v___y_2434_, lean_object* v___y_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_){
_start:
{
uint8_t v_r_2440_; lean_object* v___y_2441_; lean_object* v___x_2444_; 
v___x_2444_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(v_pkg_2431_, v___y_2432_, v___y_2433_, v___y_2434_, v___y_2435_, v___y_2436_, v___y_2437_);
if (lean_ptr_tag(v___x_2444_) == 0)
{
lean_object* v_a_2445_; uint8_t v___x_2446_; 
v_a_2445_ = lean_ctor_get(v___x_2444_, 1);
lean_inc(v_a_2445_);
lean_dec_ref_known(v___x_2444_, 2);
v___x_2446_ = 1;
v_r_2440_ = v___x_2446_;
v___y_2441_ = v_a_2445_;
goto v___jp_2439_;
}
else
{
lean_object* v_a_2447_; lean_object* v_log_2448_; uint8_t v_action_2449_; uint8_t v_wantsRebuild_2450_; uint8_t v_canceled_2451_; lean_object* v_trace_2452_; lean_object* v_buildTime_2453_; lean_object* v___x_2455_; uint8_t v_isShared_2456_; uint8_t v_isSharedCheck_2463_; 
v_a_2447_ = lean_ctor_get(v___x_2444_, 1);
lean_inc(v_a_2447_);
lean_dec_ref_known(v___x_2444_, 2);
v_log_2448_ = lean_ctor_get(v_a_2447_, 0);
v_action_2449_ = lean_ctor_get_uint8(v_a_2447_, sizeof(void*)*3);
v_wantsRebuild_2450_ = lean_ctor_get_uint8(v_a_2447_, sizeof(void*)*3 + 1);
v_canceled_2451_ = lean_ctor_get_uint8(v_a_2447_, sizeof(void*)*3 + 2);
v_trace_2452_ = lean_ctor_get(v_a_2447_, 1);
v_buildTime_2453_ = lean_ctor_get(v_a_2447_, 2);
v_isSharedCheck_2463_ = !lean_is_exclusive(v_a_2447_);
if (v_isSharedCheck_2463_ == 0)
{
v___x_2455_ = v_a_2447_;
v_isShared_2456_ = v_isSharedCheck_2463_;
goto v_resetjp_2454_;
}
else
{
lean_inc(v_buildTime_2453_);
lean_inc(v_trace_2452_);
lean_inc(v_log_2448_);
lean_dec(v_a_2447_);
v___x_2455_ = lean_box(0);
v_isShared_2456_ = v_isSharedCheck_2463_;
goto v_resetjp_2454_;
}
v_resetjp_2454_:
{
uint8_t v___x_2457_; uint8_t v___x_2458_; lean_object* v___x_2460_; 
v___x_2457_ = 4;
v___x_2458_ = l_Lake_JobAction_merge(v_action_2449_, v___x_2457_);
if (v_isShared_2456_ == 0)
{
v___x_2460_ = v___x_2455_;
goto v_reusejp_2459_;
}
else
{
lean_object* v_reuseFailAlloc_2462_; 
v_reuseFailAlloc_2462_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2462_, 0, v_log_2448_);
lean_ctor_set(v_reuseFailAlloc_2462_, 1, v_trace_2452_);
lean_ctor_set(v_reuseFailAlloc_2462_, 2, v_buildTime_2453_);
lean_ctor_set_uint8(v_reuseFailAlloc_2462_, sizeof(void*)*3 + 1, v_wantsRebuild_2450_);
lean_ctor_set_uint8(v_reuseFailAlloc_2462_, sizeof(void*)*3 + 2, v_canceled_2451_);
v___x_2460_ = v_reuseFailAlloc_2462_;
goto v_reusejp_2459_;
}
v_reusejp_2459_:
{
uint8_t v___x_2461_; 
lean_ctor_set_uint8(v___x_2460_, sizeof(void*)*3, v___x_2458_);
v___x_2461_ = 0;
v_r_2440_ = v___x_2461_;
v___y_2441_ = v___x_2460_;
goto v___jp_2439_;
}
}
}
v___jp_2439_:
{
lean_object* v___x_2442_; lean_object* v___x_2443_; 
v___x_2442_ = lean_box(v_r_2440_);
v___x_2443_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2443_, 0, v___x_2442_);
lean_ctor_set(v___x_2443_, 1, v___y_2441_);
return v___x_2443_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__0___boxed(lean_object* v_pkg_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_){
_start:
{
lean_object* v_res_2472_; 
v_res_2472_ = l_Lake_Package_optArtifactCacheFacetConfig___lam__0(v_pkg_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_);
lean_dec_ref(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec(v___y_2466_);
return v_res_2472_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__1(lean_object* v___x_2473_, lean_object* v___f_2474_, lean_object* v___x_2475_, lean_object* v___x_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_){
_start:
{
lean_object* v___x_2484_; lean_object* v___x_2485_; 
v___x_2484_ = l_Lake_Job_async___redArg(v___x_2473_, v___f_2474_, v___x_2475_, v___x_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_);
v___x_2485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2485_, 0, v___x_2484_);
lean_ctor_set(v___x_2485_, 1, v___y_2482_);
return v___x_2485_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed(lean_object* v___x_2486_, lean_object* v___f_2487_, lean_object* v___x_2488_, lean_object* v___x_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_){
_start:
{
lean_object* v_res_2497_; 
v_res_2497_ = l_Lake_Package_optArtifactCacheFacetConfig___lam__1(v___x_2486_, v___f_2487_, v___x_2488_, v___x_2489_, v___y_2490_, v___y_2491_, v___y_2492_, v___y_2493_, v___y_2494_, v___y_2495_);
lean_dec_ref(v___y_2494_);
lean_dec_ref(v___y_2493_);
lean_dec(v___y_2492_);
lean_dec(v___y_2491_);
return v_res_2497_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__2(lean_object* v___x_2498_, lean_object* v___x_2499_, lean_object* v_pkg_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_){
_start:
{
lean_object* v_baseName_2508_; lean_object* v___f_2509_; uint8_t v___x_2510_; lean_object* v___x_2511_; lean_object* v___x_2512_; lean_object* v___x_2513_; lean_object* v___x_2514_; lean_object* v___x_2515_; lean_object* v___x_2516_; lean_object* v___x_2517_; lean_object* v___x_2518_; lean_object* v___f_2519_; lean_object* v___x_2520_; 
v_baseName_2508_ = lean_ctor_get(v_pkg_2500_, 1);
lean_inc(v_baseName_2508_);
v___f_2509_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2509_, 0, v_pkg_2500_);
v___x_2510_ = 1;
v___x_2511_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_2508_, v___x_2510_);
v___x_2512_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_2513_ = lean_string_append(v___x_2511_, v___x_2512_);
v___x_2514_ = l_Lake_Name_eraseHead(v___x_2498_);
v___x_2515_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2514_, v___x_2510_);
v___x_2516_ = lean_string_append(v___x_2513_, v___x_2515_);
lean_dec_ref(v___x_2515_);
v___x_2517_ = lean_unsigned_to_nat(0u);
v___x_2518_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_2499_);
v___f_2519_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed), 11, 4);
lean_closure_set(v___f_2519_, 0, v___x_2499_);
lean_closure_set(v___f_2519_, 1, v___f_2509_);
lean_closure_set(v___f_2519_, 2, v___x_2517_);
lean_closure_set(v___f_2519_, 3, v___x_2518_);
v___x_2520_ = l_Lake_ensureJob___redArg(v___x_2499_, v___f_2519_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_);
if (lean_ptr_tag(v___x_2520_) == 0)
{
lean_object* v_a_2521_; lean_object* v_a_2522_; lean_object* v___x_2524_; uint8_t v_isShared_2525_; uint8_t v_isSharedCheck_2545_; 
v_a_2521_ = lean_ctor_get(v___x_2520_, 0);
v_a_2522_ = lean_ctor_get(v___x_2520_, 1);
v_isSharedCheck_2545_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2545_ == 0)
{
v___x_2524_ = v___x_2520_;
v_isShared_2525_ = v_isSharedCheck_2545_;
goto v_resetjp_2523_;
}
else
{
lean_inc(v_a_2522_);
lean_inc(v_a_2521_);
lean_dec(v___x_2520_);
v___x_2524_ = lean_box(0);
v_isShared_2525_ = v_isSharedCheck_2545_;
goto v_resetjp_2523_;
}
v_resetjp_2523_:
{
lean_object* v_task_2526_; lean_object* v_kind_2527_; lean_object* v___x_2529_; uint8_t v_isShared_2530_; uint8_t v_isSharedCheck_2543_; 
v_task_2526_ = lean_ctor_get(v_a_2521_, 0);
v_kind_2527_ = lean_ctor_get(v_a_2521_, 1);
v_isSharedCheck_2543_ = !lean_is_exclusive(v_a_2521_);
if (v_isSharedCheck_2543_ == 0)
{
lean_object* v_unused_2544_; 
v_unused_2544_ = lean_ctor_get(v_a_2521_, 2);
lean_dec(v_unused_2544_);
v___x_2529_ = v_a_2521_;
v_isShared_2530_ = v_isSharedCheck_2543_;
goto v_resetjp_2528_;
}
else
{
lean_inc(v_kind_2527_);
lean_inc(v_task_2526_);
lean_dec(v_a_2521_);
v___x_2529_ = lean_box(0);
v_isShared_2530_ = v_isSharedCheck_2543_;
goto v_resetjp_2528_;
}
v_resetjp_2528_:
{
lean_object* v_registeredJobs_2531_; lean_object* v_job_2533_; 
v_registeredJobs_2531_ = lean_ctor_get(v___y_2505_, 4);
if (v_isShared_2530_ == 0)
{
lean_ctor_set(v___x_2529_, 2, v___x_2516_);
v_job_2533_ = v___x_2529_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v_task_2526_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v_kind_2527_);
lean_ctor_set(v_reuseFailAlloc_2542_, 2, v___x_2516_);
v_job_2533_ = v_reuseFailAlloc_2542_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___x_2537_; lean_object* v___x_2538_; lean_object* v___x_2540_; 
lean_ctor_set_uint8(v_job_2533_, sizeof(void*)*3, v___x_2510_);
v___x_2534_ = lean_st_ref_take(v_registeredJobs_2531_);
lean_inc_ref(v_job_2533_);
v___x_2535_ = l_Lake_Job_toOpaque___redArg(v_job_2533_);
v___x_2536_ = lean_array_push(v___x_2534_, v___x_2535_);
v___x_2537_ = lean_st_ref_put(v_registeredJobs_2531_, v___x_2536_);
v___x_2538_ = l_Lake_Job_renew___redArg(v_job_2533_);
if (v_isShared_2525_ == 0)
{
lean_ctor_set(v___x_2524_, 0, v___x_2538_);
v___x_2540_ = v___x_2524_;
goto v_reusejp_2539_;
}
else
{
lean_object* v_reuseFailAlloc_2541_; 
v_reuseFailAlloc_2541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2541_, 0, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2541_, 1, v_a_2522_);
v___x_2540_ = v_reuseFailAlloc_2541_;
goto v_reusejp_2539_;
}
v_reusejp_2539_:
{
return v___x_2540_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2516_);
return v___x_2520_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__2___boxed(lean_object* v___x_2546_, lean_object* v___x_2547_, lean_object* v_pkg_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_){
_start:
{
lean_object* v_res_2556_; 
v_res_2556_ = l_Lake_Package_optArtifactCacheFacetConfig___lam__2(v___x_2546_, v___x_2547_, v_pkg_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec_ref(v___y_2552_);
lean_dec(v___y_2551_);
lean_dec(v___y_2550_);
return v_res_2556_;
}
}
static lean_object* _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_2557_; lean_object* v___x_2558_; lean_object* v___f_2559_; 
v___x_2557_ = l_Lake_instDataKindBool;
v___x_2558_ = l_Lake_Package_optArtifactCacheFacet;
v___f_2559_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__2___boxed), 10, 2);
lean_closure_set(v___f_2559_, 0, v___x_2558_);
lean_closure_set(v___f_2559_, 1, v___x_2557_);
return v___f_2559_;
}
}
static lean_object* _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_2560_; uint8_t v___x_2561_; lean_object* v___x_2562_; lean_object* v___f_2563_; lean_object* v___x_2564_; lean_object* v___x_2565_; 
v___f_2560_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_2561_ = 1;
v___x_2562_ = l_Lake_instDataKindBool;
v___f_2563_ = lean_obj_once(&l_Lake_Package_optArtifactCacheFacetConfig___closed__0, &l_Lake_Package_optArtifactCacheFacetConfig___closed__0_once, _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__0);
v___x_2564_ = l_Lake_Package_keyword;
v___x_2565_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2565_, 0, v___x_2564_);
lean_ctor_set(v___x_2565_, 1, v___f_2563_);
lean_ctor_set(v___x_2565_, 2, v___x_2562_);
lean_ctor_set(v___x_2565_, 3, v___f_2560_);
lean_ctor_set_uint8(v___x_2565_, sizeof(void*)*4, v___x_2561_);
lean_ctor_set_uint8(v___x_2565_, sizeof(void*)*4 + 1, v___x_2561_);
return v___x_2565_;
}
}
static lean_object* _init_l_Lake_Package_optArtifactCacheFacetConfig(void){
_start:
{
lean_object* v___x_2566_; 
v___x_2566_ = lean_obj_once(&l_Lake_Package_optArtifactCacheFacetConfig___closed__1, &l_Lake_Package_optArtifactCacheFacetConfig___closed__1_once, _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__1);
return v___x_2566_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(lean_object* v_self_2576_, lean_object* v_a_2577_){
_start:
{
lean_object* v_rev_2580_; lean_object* v_log_2581_; uint8_t v_action_2582_; uint8_t v_wantsRebuild_2583_; uint8_t v_canceled_2584_; lean_object* v_trace_2585_; lean_object* v_buildTime_2586_; lean_object* v_dir_2595_; lean_object* v_config_2596_; lean_object* v_remoteUrl_2597_; lean_object* v_buildArchive_2598_; uint8_t v___y_2600_; lean_object* v___y_2601_; uint8_t v___y_2602_; lean_object* v___y_2603_; lean_object* v___y_2604_; uint8_t v___y_2605_; lean_object* v_val_2606_; lean_object* v___y_2626_; lean_object* v_releaseRepo_2648_; 
v_dir_2595_ = lean_ctor_get(v_self_2576_, 4);
lean_inc_ref(v_dir_2595_);
v_config_2596_ = lean_ctor_get(v_self_2576_, 6);
lean_inc_ref(v_config_2596_);
v_remoteUrl_2597_ = lean_ctor_get(v_self_2576_, 11);
lean_inc_ref(v_remoteUrl_2597_);
v_buildArchive_2598_ = lean_ctor_get(v_self_2576_, 22);
lean_inc_ref(v_buildArchive_2598_);
lean_dec_ref(v_self_2576_);
v_releaseRepo_2648_ = lean_ctor_get(v_config_2596_, 10);
lean_inc(v_releaseRepo_2648_);
lean_dec_ref(v_config_2596_);
if (!lean_is_scalar(v_releaseRepo_2648_))
{
lean_dec_ref(v_remoteUrl_2597_);
v___y_2626_ = v_releaseRepo_2648_;
goto v___jp_2625_;
}
else
{
lean_object* v___x_2649_; lean_object* v___x_2650_; uint8_t v___x_2651_; 
v___x_2649_ = lean_string_utf8_byte_size(v_remoteUrl_2597_);
v___x_2650_ = lean_unsigned_to_nat(0u);
v___x_2651_ = lean_nat_dec_eq(v___x_2649_, v___x_2650_);
if (v___x_2651_ == 0)
{
lean_object* v___x_2652_; 
v___x_2652_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2652_, 0, v_remoteUrl_2597_);
v___y_2626_ = v___x_2652_;
goto v___jp_2625_;
}
else
{
lean_dec_ref(v_remoteUrl_2597_);
v___y_2626_ = v_releaseRepo_2648_;
goto v___jp_2625_;
}
}
v___jp_2579_:
{
lean_object* v___x_2587_; lean_object* v___x_2588_; uint8_t v___x_2589_; lean_object* v___x_2590_; lean_object* v___x_2591_; lean_object* v___x_2592_; lean_object* v___x_2593_; lean_object* v___x_2594_; 
v___x_2587_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__0));
v___x_2588_ = lean_string_append(v___x_2587_, v_rev_2580_);
lean_dec_ref(v_rev_2580_);
v___x_2589_ = 3;
v___x_2590_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2590_, 0, v___x_2588_);
lean_ctor_set_uint8(v___x_2590_, sizeof(void*)*1, v___x_2589_);
v___x_2591_ = lean_array_get_size(v_log_2581_);
v___x_2592_ = lean_array_push(v_log_2581_, v___x_2590_);
v___x_2593_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2593_, 0, v___x_2592_);
lean_ctor_set(v___x_2593_, 1, v_trace_2585_);
lean_ctor_set(v___x_2593_, 2, v_buildTime_2586_);
lean_ctor_set_uint8(v___x_2593_, sizeof(void*)*3, v_action_2582_);
lean_ctor_set_uint8(v___x_2593_, sizeof(void*)*3 + 1, v_wantsRebuild_2583_);
lean_ctor_set_uint8(v___x_2593_, sizeof(void*)*3 + 2, v_canceled_2584_);
v___x_2594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2594_, 0, v___x_2591_);
lean_ctor_set(v___x_2594_, 1, v___x_2593_);
return v___x_2594_;
}
v___jp_2599_:
{
lean_object* v___x_2607_; lean_object* v___x_2608_; 
v___x_2607_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0));
lean_inc_ref(v_dir_2595_);
v___x_2608_ = l_Lake_GitRepo_findTag_x3f(v___x_2607_, v_dir_2595_);
if (lean_obj_tag(v___x_2608_) == 1)
{
lean_object* v_val_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
lean_dec_ref(v_dir_2595_);
v_val_2609_ = lean_ctor_get(v___x_2608_, 0);
lean_inc(v_val_2609_);
lean_dec_ref_known(v___x_2608_, 1);
v___x_2610_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2610_, 0, v___y_2604_);
lean_ctor_set(v___x_2610_, 1, v___y_2603_);
lean_ctor_set(v___x_2610_, 2, v___y_2601_);
lean_ctor_set_uint8(v___x_2610_, sizeof(void*)*3, v___y_2600_);
lean_ctor_set_uint8(v___x_2610_, sizeof(void*)*3 + 1, v___y_2605_);
lean_ctor_set_uint8(v___x_2610_, sizeof(void*)*3 + 2, v___y_2602_);
v___x_2611_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__1));
v___x_2612_ = lean_string_append(v_val_2606_, v___x_2611_);
v___x_2613_ = lean_string_append(v___x_2612_, v_val_2609_);
lean_dec(v_val_2609_);
v___x_2614_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__2));
v___x_2615_ = lean_string_append(v___x_2613_, v___x_2614_);
v___x_2616_ = lean_string_append(v___x_2615_, v_buildArchive_2598_);
lean_dec_ref(v_buildArchive_2598_);
v___x_2617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2616_);
lean_ctor_set(v___x_2617_, 1, v___x_2610_);
return v___x_2617_;
}
else
{
lean_object* v___x_2618_; 
lean_dec(v___x_2608_);
lean_dec_ref(v_val_2606_);
lean_dec_ref(v_buildArchive_2598_);
v___x_2618_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_2607_, v_dir_2595_);
if (lean_obj_tag(v___x_2618_) == 1)
{
lean_object* v_val_2619_; lean_object* v___x_2620_; lean_object* v___x_2621_; lean_object* v___x_2622_; lean_object* v___x_2623_; 
v_val_2619_ = lean_ctor_get(v___x_2618_, 0);
lean_inc(v_val_2619_);
lean_dec_ref_known(v___x_2618_, 1);
v___x_2620_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__3));
v___x_2621_ = lean_string_append(v___x_2620_, v_val_2619_);
lean_dec(v_val_2619_);
v___x_2622_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__4));
v___x_2623_ = lean_string_append(v___x_2621_, v___x_2622_);
v_rev_2580_ = v___x_2623_;
v_log_2581_ = v___y_2604_;
v_action_2582_ = v___y_2600_;
v_wantsRebuild_2583_ = v___y_2605_;
v_canceled_2584_ = v___y_2602_;
v_trace_2585_ = v___y_2603_;
v_buildTime_2586_ = v___y_2601_;
goto v___jp_2579_;
}
else
{
lean_object* v___x_2624_; 
lean_dec(v___x_2618_);
v___x_2624_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v_rev_2580_ = v___x_2624_;
v_log_2581_ = v___y_2604_;
v_action_2582_ = v___y_2600_;
v_wantsRebuild_2583_ = v___y_2605_;
v_canceled_2584_ = v___y_2602_;
v_trace_2585_ = v___y_2603_;
v_buildTime_2586_ = v___y_2601_;
goto v___jp_2579_;
}
}
}
v___jp_2625_:
{
lean_object* v_log_2627_; uint8_t v_action_2628_; uint8_t v_wantsRebuild_2629_; uint8_t v_canceled_2630_; lean_object* v_trace_2631_; lean_object* v_buildTime_2632_; lean_object* v___x_2634_; uint8_t v_isShared_2635_; uint8_t v_isSharedCheck_2647_; 
v_log_2627_ = lean_ctor_get(v_a_2577_, 0);
v_action_2628_ = lean_ctor_get_uint8(v_a_2577_, sizeof(void*)*3);
v_wantsRebuild_2629_ = lean_ctor_get_uint8(v_a_2577_, sizeof(void*)*3 + 1);
v_canceled_2630_ = lean_ctor_get_uint8(v_a_2577_, sizeof(void*)*3 + 2);
v_trace_2631_ = lean_ctor_get(v_a_2577_, 1);
v_buildTime_2632_ = lean_ctor_get(v_a_2577_, 2);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_a_2577_);
if (v_isSharedCheck_2647_ == 0)
{
v___x_2634_ = v_a_2577_;
v_isShared_2635_ = v_isSharedCheck_2647_;
goto v_resetjp_2633_;
}
else
{
lean_inc(v_buildTime_2632_);
lean_inc(v_trace_2631_);
lean_inc(v_log_2627_);
lean_dec(v_a_2577_);
v___x_2634_ = lean_box(0);
v_isShared_2635_ = v_isSharedCheck_2647_;
goto v_resetjp_2633_;
}
v_resetjp_2633_:
{
lean_object* v___x_2636_; lean_object* v___x_2637_; 
v___x_2636_ = l_Lake_Git_defaultRemote;
lean_inc_ref(v_dir_2595_);
v___x_2637_ = l_Lake_GitRepo_getFilteredRemoteUrl_x3f(v___x_2636_, v_dir_2595_);
if (!lean_is_scalar(v___y_2626_))
{
lean_object* v_val_2646_; 
lean_dec(v___x_2637_);
lean_del_object(v___x_2634_);
v_val_2646_ = lean_ctor_get(v___y_2626_, 0);
lean_inc(v_val_2646_);
lean_dec_ref_known(v___y_2626_, 1);
v___y_2600_ = v_action_2628_;
v___y_2601_ = v_buildTime_2632_;
v___y_2602_ = v_canceled_2630_;
v___y_2603_ = v_trace_2631_;
v___y_2604_ = v_log_2627_;
v___y_2605_ = v_wantsRebuild_2629_;
v_val_2606_ = v_val_2646_;
goto v___jp_2599_;
}
else
{
if (lean_obj_tag(v___x_2637_) == 1)
{
lean_object* v_val_2638_; 
lean_del_object(v___x_2634_);
v_val_2638_ = lean_ctor_get(v___x_2637_, 0);
lean_inc(v_val_2638_);
lean_dec_ref_known(v___x_2637_, 1);
v___y_2600_ = v_action_2628_;
v___y_2601_ = v_buildTime_2632_;
v___y_2602_ = v_canceled_2630_;
v___y_2603_ = v_trace_2631_;
v___y_2604_ = v_log_2627_;
v___y_2605_ = v_wantsRebuild_2629_;
v_val_2606_ = v_val_2638_;
goto v___jp_2599_;
}
else
{
lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; lean_object* v___x_2643_; 
lean_dec(v___x_2637_);
lean_dec_ref(v_buildArchive_2598_);
lean_dec_ref(v_dir_2595_);
v___x_2639_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__6));
v___x_2640_ = lean_array_get_size(v_log_2627_);
v___x_2641_ = lean_array_push(v_log_2627_, v___x_2639_);
if (v_isShared_2635_ == 0)
{
lean_ctor_set(v___x_2634_, 0, v___x_2641_);
v___x_2643_ = v___x_2634_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2645_; 
v_reuseFailAlloc_2645_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2645_, 0, v___x_2641_);
lean_ctor_set(v_reuseFailAlloc_2645_, 1, v_trace_2631_);
lean_ctor_set(v_reuseFailAlloc_2645_, 2, v_buildTime_2632_);
lean_ctor_set_uint8(v_reuseFailAlloc_2645_, sizeof(void*)*3, v_action_2628_);
lean_ctor_set_uint8(v_reuseFailAlloc_2645_, sizeof(void*)*3 + 1, v_wantsRebuild_2629_);
lean_ctor_set_uint8(v_reuseFailAlloc_2645_, sizeof(void*)*3 + 2, v_canceled_2630_);
v___x_2643_ = v_reuseFailAlloc_2645_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
lean_object* v___x_2644_; 
v___x_2644_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2644_, 0, v___x_2640_);
lean_ctor_set(v___x_2644_, 1, v___x_2643_);
return v___x_2644_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___boxed(lean_object* v_self_2653_, lean_object* v_a_2654_, lean_object* v_a_2655_){
_start:
{
lean_object* v_res_2656_; 
v_res_2656_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(v_self_2653_, v_a_2654_);
return v_res_2656_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl(lean_object* v_self_2657_, lean_object* v_a_2658_, lean_object* v_a_2659_, lean_object* v_a_2660_, lean_object* v_a_2661_, lean_object* v_a_2662_, lean_object* v_a_2663_){
_start:
{
lean_object* v___x_2665_; 
v___x_2665_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(v_self_2657_, v_a_2663_);
return v___x_2665_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___boxed(lean_object* v_self_2666_, lean_object* v_a_2667_, lean_object* v_a_2668_, lean_object* v_a_2669_, lean_object* v_a_2670_, lean_object* v_a_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl(v_self_2666_, v_a_2667_, v_a_2668_, v_a_2669_, v_a_2670_, v_a_2671_, v_a_2672_);
lean_dec_ref(v_a_2671_);
lean_dec_ref(v_a_2670_);
lean_dec(v_a_2669_);
lean_dec(v_a_2668_);
lean_dec_ref(v_a_2667_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(lean_object* v_val_2675_, lean_object* v_a_x3f_2676_, lean_object* v___y_2677_){
_start:
{
lean_object* v_log_2679_; uint8_t v_action_2680_; uint8_t v_wantsRebuild_2681_; uint8_t v_canceled_2682_; lean_object* v_trace_2683_; lean_object* v_buildTime_2684_; lean_object* v___x_2686_; uint8_t v_isShared_2687_; uint8_t v_isSharedCheck_2696_; 
v_log_2679_ = lean_ctor_get(v___y_2677_, 0);
v_action_2680_ = lean_ctor_get_uint8(v___y_2677_, sizeof(void*)*3);
v_wantsRebuild_2681_ = lean_ctor_get_uint8(v___y_2677_, sizeof(void*)*3 + 1);
v_canceled_2682_ = lean_ctor_get_uint8(v___y_2677_, sizeof(void*)*3 + 2);
v_trace_2683_ = lean_ctor_get(v___y_2677_, 1);
v_buildTime_2684_ = lean_ctor_get(v___y_2677_, 2);
v_isSharedCheck_2696_ = !lean_is_exclusive(v___y_2677_);
if (v_isSharedCheck_2696_ == 0)
{
v___x_2686_ = v___y_2677_;
v_isShared_2687_ = v_isSharedCheck_2696_;
goto v_resetjp_2685_;
}
else
{
lean_inc(v_buildTime_2684_);
lean_inc(v_trace_2683_);
lean_inc(v_log_2679_);
lean_dec(v___y_2677_);
v___x_2686_ = lean_box(0);
v_isShared_2687_ = v_isSharedCheck_2696_;
goto v_resetjp_2685_;
}
v_resetjp_2685_:
{
lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2693_; 
v___x_2688_ = lean_io_mono_ms_now();
v___x_2689_ = lean_nat_sub(v___x_2688_, v_val_2675_);
lean_dec(v___x_2688_);
v___x_2690_ = lean_box(0);
v___x_2691_ = lean_nat_add(v_buildTime_2684_, v___x_2689_);
lean_dec(v___x_2689_);
lean_dec(v_buildTime_2684_);
if (v_isShared_2687_ == 0)
{
lean_ctor_set(v___x_2686_, 2, v___x_2691_);
v___x_2693_ = v___x_2686_;
goto v_reusejp_2692_;
}
else
{
lean_object* v_reuseFailAlloc_2695_; 
v_reuseFailAlloc_2695_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2695_, 0, v_log_2679_);
lean_ctor_set(v_reuseFailAlloc_2695_, 1, v_trace_2683_);
lean_ctor_set(v_reuseFailAlloc_2695_, 2, v___x_2691_);
lean_ctor_set_uint8(v_reuseFailAlloc_2695_, sizeof(void*)*3, v_action_2680_);
lean_ctor_set_uint8(v_reuseFailAlloc_2695_, sizeof(void*)*3 + 1, v_wantsRebuild_2681_);
lean_ctor_set_uint8(v_reuseFailAlloc_2695_, sizeof(void*)*3 + 2, v_canceled_2682_);
v___x_2693_ = v_reuseFailAlloc_2695_;
goto v_reusejp_2692_;
}
v_reusejp_2692_:
{
lean_object* v___x_2694_; 
v___x_2694_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2694_, 0, v___x_2690_);
lean_ctor_set(v___x_2694_, 1, v___x_2693_);
return v___x_2694_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0___boxed(lean_object* v_val_2697_, lean_object* v_a_x3f_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_){
_start:
{
lean_object* v_res_2701_; 
v_res_2701_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(v_val_2697_, v_a_x3f_2698_, v___y_2699_);
lean_dec(v_a_x3f_2698_);
lean_dec(v_val_2697_);
return v_res_2701_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(lean_object* v_url_2707_, lean_object* v_archiveFile_2708_, lean_object* v_headers_2709_, lean_object* v_depTrace_2710_, lean_object* v_traceFile_2711_, uint8_t v_action_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_){
_start:
{
lean_object* v_a_2717_; lean_object* v_a_2718_; lean_object* v_log_2721_; uint8_t v_action_2722_; uint8_t v_wantsRebuild_2723_; uint8_t v_canceled_2724_; lean_object* v_trace_2725_; lean_object* v_buildTime_2726_; lean_object* v_toBuildConfig_2732_; lean_object* v_log_2733_; uint8_t v_action_2734_; uint8_t v_wantsRebuild_2735_; uint8_t v_canceled_2736_; lean_object* v_trace_2737_; lean_object* v_buildTime_2738_; lean_object* v___x_2740_; uint8_t v_isShared_2741_; uint8_t v_isSharedCheck_2825_; 
v_toBuildConfig_2732_ = lean_ctor_get(v_a_2713_, 0);
v_log_2733_ = lean_ctor_get(v_a_2714_, 0);
v_action_2734_ = lean_ctor_get_uint8(v_a_2714_, sizeof(void*)*3);
v_wantsRebuild_2735_ = lean_ctor_get_uint8(v_a_2714_, sizeof(void*)*3 + 1);
v_canceled_2736_ = lean_ctor_get_uint8(v_a_2714_, sizeof(void*)*3 + 2);
v_trace_2737_ = lean_ctor_get(v_a_2714_, 1);
v_buildTime_2738_ = lean_ctor_get(v_a_2714_, 2);
v_isSharedCheck_2825_ = !lean_is_exclusive(v_a_2714_);
if (v_isSharedCheck_2825_ == 0)
{
v___x_2740_ = v_a_2714_;
v_isShared_2741_ = v_isSharedCheck_2825_;
goto v_resetjp_2739_;
}
else
{
lean_inc(v_buildTime_2738_);
lean_inc(v_trace_2737_);
lean_inc(v_log_2733_);
lean_dec(v_a_2714_);
v___x_2740_ = lean_box(0);
v_isShared_2741_ = v_isSharedCheck_2825_;
goto v_resetjp_2739_;
}
v___jp_2716_:
{
lean_object* v___x_2719_; 
v___x_2719_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2719_, 0, v_a_2717_);
lean_ctor_set(v___x_2719_, 1, v_a_2718_);
return v___x_2719_;
}
v___jp_2720_:
{
lean_object* v___x_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; lean_object* v___x_2730_; lean_object* v___x_2731_; 
v___x_2727_ = ((lean_object*)(l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__1));
v___x_2728_ = lean_array_get_size(v_log_2721_);
v___x_2729_ = lean_array_push(v_log_2721_, v___x_2727_);
v___x_2730_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2730_, 0, v___x_2729_);
lean_ctor_set(v___x_2730_, 1, v_trace_2725_);
lean_ctor_set(v___x_2730_, 2, v_buildTime_2726_);
lean_ctor_set_uint8(v___x_2730_, sizeof(void*)*3, v_action_2722_);
lean_ctor_set_uint8(v___x_2730_, sizeof(void*)*3 + 1, v_wantsRebuild_2723_);
lean_ctor_set_uint8(v___x_2730_, sizeof(void*)*3 + 2, v_canceled_2724_);
v___x_2731_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2731_, 0, v___x_2728_);
lean_ctor_set(v___x_2731_, 1, v___x_2730_);
return v___x_2731_;
}
v_resetjp_2739_:
{
uint8_t v_noBuild_2742_; uint8_t v___x_2743_; lean_object* v___x_2744_; lean_object* v___x_2745_; 
v_noBuild_2742_ = lean_ctor_get_uint8(v_toBuildConfig_2732_, sizeof(void*)*6 + 2);
v___x_2743_ = l_Lake_JobAction_merge(v_action_2734_, v_action_2712_);
v___x_2744_ = ((lean_object*)(l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__2));
lean_inc_ref(v_traceFile_2711_);
v___x_2745_ = l_System_FilePath_addExtension(v_traceFile_2711_, v___x_2744_);
if (v_noBuild_2742_ == 0)
{
lean_object* v___y_2746_; uint8_t v___y_2747_; 
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v_traceFile_2711_);
v___y_2746_ = _res.v0;
v___y_2747_ = _res.v1;
}
if (v___y_2747_ == 0)
{
lean_object* v___x_2748_; lean_object* v_a_2750_; lean_object* v_a_2751_; lean_object* v___x_2755_; lean_object* v___x_2756_; 
lean_dec(v___y_2746_);
v___x_2748_ = lean_io_mono_ms_now();
v___x_2755_ = lean_array_get_size(v_log_2733_);
v___x_2756_ = l_Lake_download(v_url_2707_, v_archiveFile_2708_, v_headers_2709_, v_log_2733_);
if (lean_ptr_tag(v___x_2756_) == 0)
{
lean_object* v_a_2757_; lean_object* v_a_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___y_2763_; uint8_t v___y_2764_; 
v_a_2757_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_a_2757_);
v_a_2758_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_a_2758_);
lean_dec_ref_known(v___x_2756_, 2);
v___x_2759_ = lean_array_get_size(v_a_2758_);
v___x_2760_ = l_Array_extract___redArg(v_a_2758_, v___x_2755_, v___x_2759_);
v___x_2761_ = lean_box(0);
v___x_2762_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_2710_, v___x_2761_, v___x_2760_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v_traceFile_2711_, v___x_2762_);
v___y_2763_ = _res.v0;
v___y_2764_ = _res.v1;
}
if (v___y_2764_ == 0)
{
lean_object* v___y_2765_; uint8_t v___y_2766_; 
lean_dec(v___y_2763_);
{
struct lean_results_1 _res = l_Lake_removeFileIfExists(v___x_2745_);
v___y_2765_ = _res.v0;
v___y_2766_ = _res.v1;
}
lean_dec_ref(v___x_2745_);
if (v___y_2766_ == 0)
{
lean_object* v___x_2768_; 
lean_dec(v___y_2765_);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 0, v_a_2758_);
v___x_2768_ = v___x_2740_;
goto v_reusejp_2767_;
}
else
{
lean_object* v_reuseFailAlloc_2781_; 
v_reuseFailAlloc_2781_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2781_, 0, v_a_2758_);
lean_ctor_set(v_reuseFailAlloc_2781_, 1, v_trace_2737_);
lean_ctor_set(v_reuseFailAlloc_2781_, 2, v_buildTime_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2781_, sizeof(void*)*3 + 1, v_wantsRebuild_2735_);
lean_ctor_set_uint8(v_reuseFailAlloc_2781_, sizeof(void*)*3 + 2, v_canceled_2736_);
v___x_2768_ = v_reuseFailAlloc_2781_;
goto v_reusejp_2767_;
}
v_reusejp_2767_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v___x_2771_; lean_object* v_a_2772_; lean_object* v___x_2774_; uint8_t v_isShared_2775_; uint8_t v_isSharedCheck_2779_; 
lean_ctor_set_uint8(v___x_2768_, sizeof(void*)*3, v___x_2743_);
lean_inc(v_a_2757_);
v___x_2769_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2769_, 0, v_a_2757_);
v___x_2770_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2770_, 0, v___x_2769_);
v___x_2771_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(v___x_2748_, v___x_2770_, v___x_2768_);
lean_dec_ref_known(v___x_2770_, 1);
lean_dec(v___x_2748_);
v_a_2772_ = lean_ctor_get(v___x_2771_, 1);
v_isSharedCheck_2779_ = !lean_is_exclusive(v___x_2771_);
if (v_isSharedCheck_2779_ == 0)
{
lean_object* v_unused_2780_; 
v_unused_2780_ = lean_ctor_get(v___x_2771_, 0);
lean_dec(v_unused_2780_);
v___x_2774_ = v___x_2771_;
v_isShared_2775_ = v_isSharedCheck_2779_;
goto v_resetjp_2773_;
}
else
{
lean_inc(v_a_2772_);
lean_dec(v___x_2771_);
v___x_2774_ = lean_box(0);
v_isShared_2775_ = v_isSharedCheck_2779_;
goto v_resetjp_2773_;
}
v_resetjp_2773_:
{
lean_object* v___x_2777_; 
if (v_isShared_2775_ == 0)
{
lean_ctor_set(v___x_2774_, 0, v_a_2757_);
v___x_2777_ = v___x_2774_;
goto v_reusejp_2776_;
}
else
{
lean_object* v_reuseFailAlloc_2778_; 
v_reuseFailAlloc_2778_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2778_, 0, v_a_2757_);
lean_ctor_set(v_reuseFailAlloc_2778_, 1, v_a_2772_);
v___x_2777_ = v_reuseFailAlloc_2778_;
goto v_reusejp_2776_;
}
v_reusejp_2776_:
{
return v___x_2777_;
}
}
}
}
else
{
lean_object* v___x_2782_; uint8_t v___x_2783_; lean_object* v___x_2784_; lean_object* v___x_2785_; lean_object* v___x_2787_; 
lean_dec(v_a_2757_);
v___x_2782_ = lean_io_error_to_string(v___y_2765_);
v___x_2783_ = 3;
v___x_2784_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2784_, 0, v___x_2782_);
lean_ctor_set_uint8(v___x_2784_, sizeof(void*)*1, v___x_2783_);
v___x_2785_ = lean_array_push(v_a_2758_, v___x_2784_);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 0, v___x_2785_);
v___x_2787_ = v___x_2740_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2788_; 
v_reuseFailAlloc_2788_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2788_, 0, v___x_2785_);
lean_ctor_set(v_reuseFailAlloc_2788_, 1, v_trace_2737_);
lean_ctor_set(v_reuseFailAlloc_2788_, 2, v_buildTime_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2788_, sizeof(void*)*3 + 1, v_wantsRebuild_2735_);
lean_ctor_set_uint8(v_reuseFailAlloc_2788_, sizeof(void*)*3 + 2, v_canceled_2736_);
v___x_2787_ = v_reuseFailAlloc_2788_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
lean_ctor_set_uint8(v___x_2787_, sizeof(void*)*3, v___x_2743_);
v_a_2750_ = v___x_2759_;
v_a_2751_ = v___x_2787_;
goto v___jp_2749_;
}
}
}
else
{
lean_object* v___x_2789_; uint8_t v___x_2790_; lean_object* v___x_2791_; lean_object* v___x_2792_; lean_object* v___x_2794_; 
lean_dec(v_a_2757_);
lean_dec_ref(v___x_2745_);
v___x_2789_ = lean_io_error_to_string(v___y_2763_);
v___x_2790_ = 3;
v___x_2791_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2791_, 0, v___x_2789_);
lean_ctor_set_uint8(v___x_2791_, sizeof(void*)*1, v___x_2790_);
v___x_2792_ = lean_array_push(v_a_2758_, v___x_2791_);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 0, v___x_2792_);
v___x_2794_ = v___x_2740_;
goto v_reusejp_2793_;
}
else
{
lean_object* v_reuseFailAlloc_2795_; 
v_reuseFailAlloc_2795_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2795_, 0, v___x_2792_);
lean_ctor_set(v_reuseFailAlloc_2795_, 1, v_trace_2737_);
lean_ctor_set(v_reuseFailAlloc_2795_, 2, v_buildTime_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2795_, sizeof(void*)*3 + 1, v_wantsRebuild_2735_);
lean_ctor_set_uint8(v_reuseFailAlloc_2795_, sizeof(void*)*3 + 2, v_canceled_2736_);
v___x_2794_ = v_reuseFailAlloc_2795_;
goto v_reusejp_2793_;
}
v_reusejp_2793_:
{
lean_ctor_set_uint8(v___x_2794_, sizeof(void*)*3, v___x_2743_);
v_a_2750_ = v___x_2759_;
v_a_2751_ = v___x_2794_;
goto v___jp_2749_;
}
}
}
else
{
lean_object* v_a_2796_; lean_object* v_a_2797_; lean_object* v___x_2799_; 
lean_dec_ref(v___x_2745_);
lean_dec_ref(v_traceFile_2711_);
lean_dec_ref(v_depTrace_2710_);
v_a_2796_ = lean_ctor_get(v___x_2756_, 0);
lean_inc(v_a_2796_);
v_a_2797_ = lean_ctor_get(v___x_2756_, 1);
lean_inc(v_a_2797_);
lean_dec_ref_known(v___x_2756_, 2);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 0, v_a_2797_);
v___x_2799_ = v___x_2740_;
goto v_reusejp_2798_;
}
else
{
lean_object* v_reuseFailAlloc_2800_; 
v_reuseFailAlloc_2800_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2800_, 0, v_a_2797_);
lean_ctor_set(v_reuseFailAlloc_2800_, 1, v_trace_2737_);
lean_ctor_set(v_reuseFailAlloc_2800_, 2, v_buildTime_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2800_, sizeof(void*)*3 + 1, v_wantsRebuild_2735_);
lean_ctor_set_uint8(v_reuseFailAlloc_2800_, sizeof(void*)*3 + 2, v_canceled_2736_);
v___x_2799_ = v_reuseFailAlloc_2800_;
goto v_reusejp_2798_;
}
v_reusejp_2798_:
{
lean_ctor_set_uint8(v___x_2799_, sizeof(void*)*3, v___x_2743_);
v_a_2750_ = v_a_2796_;
v_a_2751_ = v___x_2799_;
goto v___jp_2749_;
}
}
v___jp_2749_:
{
lean_object* v___x_2752_; lean_object* v___x_2753_; lean_object* v_a_2754_; 
v___x_2752_ = lean_box(0);
v___x_2753_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(v___x_2748_, v___x_2752_, v_a_2751_);
lean_dec(v___x_2748_);
v_a_2754_ = lean_ctor_get(v___x_2753_, 1);
lean_inc(v_a_2754_);
lean_dec_ref(v___x_2753_);
v_a_2717_ = v_a_2750_;
v_a_2718_ = v_a_2754_;
goto v___jp_2716_;
}
}
else
{
lean_object* v___x_2801_; uint8_t v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2804_; lean_object* v___x_2805_; lean_object* v___x_2807_; 
lean_dec_ref(v___x_2745_);
lean_dec_ref(v_traceFile_2711_);
lean_dec_ref(v_depTrace_2710_);
lean_dec_ref(v_archiveFile_2708_);
lean_dec_ref(v_url_2707_);
v___x_2801_ = lean_io_error_to_string(v___y_2746_);
v___x_2802_ = 3;
v___x_2803_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2803_, 0, v___x_2801_);
lean_ctor_set_uint8(v___x_2803_, sizeof(void*)*1, v___x_2802_);
v___x_2804_ = lean_array_get_size(v_log_2733_);
v___x_2805_ = lean_array_push(v_log_2733_, v___x_2803_);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 0, v___x_2805_);
v___x_2807_ = v___x_2740_;
goto v_reusejp_2806_;
}
else
{
lean_object* v_reuseFailAlloc_2809_; 
v_reuseFailAlloc_2809_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2809_, 0, v___x_2805_);
lean_ctor_set(v_reuseFailAlloc_2809_, 1, v_trace_2737_);
lean_ctor_set(v_reuseFailAlloc_2809_, 2, v_buildTime_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2809_, sizeof(void*)*3 + 1, v_wantsRebuild_2735_);
lean_ctor_set_uint8(v_reuseFailAlloc_2809_, sizeof(void*)*3 + 2, v_canceled_2736_);
v___x_2807_ = v_reuseFailAlloc_2809_;
goto v_reusejp_2806_;
}
v_reusejp_2806_:
{
lean_object* v___x_2808_; 
lean_ctor_set_uint8(v___x_2807_, sizeof(void*)*3, v___x_2743_);
v___x_2808_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2808_, 0, v___x_2804_);
lean_ctor_set(v___x_2808_, 1, v___x_2807_);
return v___x_2808_;
}
}
}
else
{
uint8_t v___x_2810_; 
lean_dec_ref(v_archiveFile_2708_);
lean_dec_ref(v_url_2707_);
v___x_2810_ = l_System_FilePath_pathExists(v_traceFile_2711_);
lean_dec_ref(v_traceFile_2711_);
if (v___x_2810_ == 0)
{
lean_dec_ref(v___x_2745_);
lean_del_object(v___x_2740_);
lean_dec_ref(v_depTrace_2710_);
v_log_2721_ = v_log_2733_;
v_action_2722_ = v___x_2743_;
v_wantsRebuild_2723_ = v_noBuild_2742_;
v_canceled_2724_ = v_canceled_2736_;
v_trace_2725_ = v_trace_2737_;
v_buildTime_2726_ = v_buildTime_2738_;
goto v___jp_2720_;
}
else
{
lean_object* v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___y_2814_; uint8_t v___y_2815_; 
v___x_2811_ = lean_box(0);
v___x_2812_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_2813_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_2710_, v___x_2811_, v___x_2812_);
{
struct lean_results_1 _res = l_Lake_BuildMetadata_writeFile(v___x_2745_, v___x_2813_);
v___y_2814_ = _res.v0;
v___y_2815_ = _res.v1;
}
if (v___y_2815_ == 0)
{
lean_dec(v___y_2814_);
lean_del_object(v___x_2740_);
v_log_2721_ = v_log_2733_;
v_action_2722_ = v___x_2743_;
v_wantsRebuild_2723_ = v_noBuild_2742_;
v_canceled_2724_ = v_canceled_2736_;
v_trace_2725_ = v_trace_2737_;
v_buildTime_2726_ = v_buildTime_2738_;
goto v___jp_2720_;
}
else
{
lean_object* v___x_2816_; uint8_t v___x_2817_; lean_object* v___x_2818_; lean_object* v___x_2819_; lean_object* v___x_2820_; lean_object* v___x_2822_; 
v___x_2816_ = lean_io_error_to_string(v___y_2814_);
v___x_2817_ = 3;
v___x_2818_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2818_, 0, v___x_2816_);
lean_ctor_set_uint8(v___x_2818_, sizeof(void*)*1, v___x_2817_);
v___x_2819_ = lean_array_get_size(v_log_2733_);
v___x_2820_ = lean_array_push(v_log_2733_, v___x_2818_);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 0, v___x_2820_);
v___x_2822_ = v___x_2740_;
goto v_reusejp_2821_;
}
else
{
lean_object* v_reuseFailAlloc_2824_; 
v_reuseFailAlloc_2824_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2824_, 0, v___x_2820_);
lean_ctor_set(v_reuseFailAlloc_2824_, 1, v_trace_2737_);
lean_ctor_set(v_reuseFailAlloc_2824_, 2, v_buildTime_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2824_, sizeof(void*)*3 + 2, v_canceled_2736_);
v___x_2822_ = v_reuseFailAlloc_2824_;
goto v_reusejp_2821_;
}
v_reusejp_2821_:
{
lean_object* v___x_2823_; 
lean_ctor_set_uint8(v___x_2822_, sizeof(void*)*3, v___x_2743_);
lean_ctor_set_uint8(v___x_2822_, sizeof(void*)*3 + 1, v_noBuild_2742_);
v___x_2823_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2823_, 0, v___x_2819_);
lean_ctor_set(v___x_2823_, 1, v___x_2822_);
return v___x_2823_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___boxed(lean_object* v_url_2826_, lean_object* v_archiveFile_2827_, lean_object* v_headers_2828_, lean_object* v_depTrace_2829_, lean_object* v_traceFile_2830_, lean_object* v_action_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_, lean_object* v_a_2834_){
_start:
{
uint8_t v_action_boxed_2835_; lean_object* v_res_2836_; 
v_action_boxed_2835_ = lean_unbox(v_action_2831_);
v_res_2836_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(v_url_2826_, v_archiveFile_2827_, v_headers_2828_, v_depTrace_2829_, v_traceFile_2830_, v_action_boxed_2835_, v_a_2832_, v_a_2833_);
lean_dec_ref(v_a_2832_);
lean_dec_ref(v_headers_2828_);
return v_res_2836_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1(lean_object* v_url_2837_, lean_object* v_archiveFile_2838_, lean_object* v_headers_2839_, lean_object* v_a_2840_, lean_object* v_depTrace_2841_, lean_object* v_traceFile_2842_, uint8_t v_action_2843_, lean_object* v_a_2844_, lean_object* v_a_2845_, lean_object* v_a_2846_, lean_object* v_a_2847_, lean_object* v_a_2848_){
_start:
{
lean_object* v___x_2850_; 
v___x_2850_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(v_url_2837_, v_archiveFile_2838_, v_headers_2839_, v_depTrace_2841_, v_traceFile_2842_, v_action_2843_, v_a_2847_, v_a_2848_);
return v___x_2850_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___boxed(lean_object* v_url_2851_, lean_object* v_archiveFile_2852_, lean_object* v_headers_2853_, lean_object* v_a_2854_, lean_object* v_depTrace_2855_, lean_object* v_traceFile_2856_, lean_object* v_action_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_){
_start:
{
uint8_t v_action_boxed_2864_; lean_object* v_res_2865_; 
v_action_boxed_2864_ = lean_unbox(v_action_2857_);
v_res_2865_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1(v_url_2851_, v_archiveFile_2852_, v_headers_2853_, v_a_2854_, v_depTrace_2855_, v_traceFile_2856_, v_action_boxed_2864_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_);
lean_dec_ref(v_a_2861_);
lean_dec_ref(v_a_2860_);
lean_dec(v_a_2859_);
lean_dec(v_a_2858_);
lean_dec_ref(v_a_2854_);
lean_dec_ref(v_headers_2853_);
return v_res_2865_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(lean_object* v_info_2866_, lean_object* v_self_2867_){
_start:
{
lean_object* v___x_2869_; 
v___x_2869_ = lean_io_metadata(v_info_2866_);
if (lean_ptr_tag(v___x_2869_) == 0)
{
lean_object* v_a_2870_; lean_object* v_modified_2871_; uint8_t v___x_2872_; 
v_a_2870_ = lean_ctor_get(v___x_2869_, 0);
lean_inc(v_a_2870_);
lean_dec_ref_known(v___x_2869_, 1);
v_modified_2871_ = lean_ctor_get(v_a_2870_, 1);
lean_inc_ref(v_modified_2871_);
lean_dec(v_a_2870_);
v___x_2872_ = l_IO_FS_instOrdSystemTime_ord(v_self_2867_, v_modified_2871_);
lean_dec_ref(v_modified_2871_);
if (v___x_2872_ == 0)
{
uint8_t v___x_2873_; 
v___x_2873_ = 1;
return v___x_2873_;
}
else
{
uint8_t v___x_2874_; 
v___x_2874_ = 0;
return v___x_2874_;
}
}
else
{
uint8_t v___x_2875_; 
lean_dec_ref_known(v___x_2869_, 1);
v___x_2875_ = 0;
return v___x_2875_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1___boxed(lean_object* v_info_2876_, lean_object* v_self_2877_, lean_object* v_a_2878_){
_start:
{
uint8_t v_res_2879_; lean_object* v_r_2880_; 
v_res_2879_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(v_info_2876_, v_self_2877_);
lean_dec_ref(v_self_2877_);
lean_dec_ref(v_info_2876_);
v_r_2880_ = lean_box(v_res_2879_);
return v_r_2880_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(lean_object* v_x_2881_, lean_object* v_x_2882_){
_start:
{
if (!lean_is_scalar(v_x_2881_))
{
if (!lean_is_scalar(v_x_2882_))
{
lean_object* v_val_2886_; lean_object* v_val_2887_; uint64_t v___x_2888_; uint64_t v___x_2889_; uint8_t v___x_2890_; 
v_val_2886_ = lean_ctor_get(v_x_2881_, 0);
v_val_2887_ = lean_ctor_get(v_x_2882_, 0);
v___x_2888_ = lean_unbox_uint64(v_val_2886_);
v___x_2889_ = lean_unbox_uint64(v_val_2887_);
v___x_2890_ = lean_uint64_dec_eq(v___x_2888_, v___x_2889_);
return v___x_2890_;
}
else
{
uint8_t v___x_2885_; 
v___x_2885_ = 0;
return v___x_2885_;
}
}
else
{
if (!lean_is_scalar(v_x_2882_))
{
uint8_t v___x_2884_; 
v___x_2884_ = 0;
return v___x_2884_;
}
else
{
uint8_t v___x_2883_; 
v___x_2883_ = 1;
return v___x_2883_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2___boxed(lean_object* v_x_2891_, lean_object* v_x_2892_){
_start:
{
uint8_t v_res_2893_; lean_object* v_r_2894_; 
v_res_2893_ = l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(v_x_2891_, v_x_2892_);
lean_dec(v_x_2892_);
lean_dec(v_x_2891_);
v_r_2894_ = lean_box(v_res_2893_);
return v_r_2894_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(lean_object* v_info_2895_, lean_object* v_depTrace_2896_, lean_object* v_depHash_2897_, lean_object* v_oldTrace_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_){
_start:
{
uint64_t v_hash_2902_; lean_object* v___x_2903_; lean_object* v___x_2904_; uint8_t v___x_2905_; 
v_hash_2902_ = lean_ctor_get_uint64(v_depTrace_2896_, sizeof(void*)*3);
v___x_2903_ = lean_box_uint64(v_hash_2902_);
v___x_2904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2904_, 0, v___x_2903_);
v___x_2905_ = l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(v___x_2904_, v_depHash_2897_);
lean_dec_ref_known(v___x_2904_, 1);
if (v___x_2905_ == 0)
{
lean_object* v_toBuildConfig_2906_; uint8_t v_oldMode_2907_; 
v_toBuildConfig_2906_ = lean_ctor_get(v_a_2899_, 0);
v_oldMode_2907_ = lean_ctor_get_uint8(v_toBuildConfig_2906_, sizeof(void*)*6);
if (v_oldMode_2907_ == 0)
{
uint8_t v___x_2908_; lean_object* v___x_2909_; lean_object* v___x_2910_; 
v___x_2908_ = 0;
v___x_2909_ = lean_box(v___x_2908_);
v___x_2910_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2910_, 0, v___x_2909_);
lean_ctor_set(v___x_2910_, 1, v_a_2900_);
return v___x_2910_;
}
else
{
uint8_t v___x_2911_; 
v___x_2911_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(v_info_2895_, v_oldTrace_2898_);
if (v___x_2911_ == 0)
{
uint8_t v___x_2912_; lean_object* v___x_2913_; lean_object* v___x_2914_; 
v___x_2912_ = 0;
v___x_2913_ = lean_box(v___x_2912_);
v___x_2914_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2914_, 0, v___x_2913_);
lean_ctor_set(v___x_2914_, 1, v_a_2900_);
return v___x_2914_;
}
else
{
uint8_t v___x_2915_; lean_object* v___x_2916_; lean_object* v___x_2917_; 
v___x_2915_ = 1;
v___x_2916_ = lean_box(v___x_2915_);
v___x_2917_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2917_, 0, v___x_2916_);
lean_ctor_set(v___x_2917_, 1, v_a_2900_);
return v___x_2917_;
}
}
}
else
{
uint8_t v___x_2918_; 
v___x_2918_ = l_System_FilePath_pathExists(v_info_2895_);
if (v___x_2918_ == 0)
{
uint8_t v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; 
v___x_2919_ = 0;
v___x_2920_ = lean_box(v___x_2919_);
v___x_2921_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2921_, 0, v___x_2920_);
lean_ctor_set(v___x_2921_, 1, v_a_2900_);
return v___x_2921_;
}
else
{
uint8_t v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; 
v___x_2922_ = 2;
v___x_2923_ = lean_box(v___x_2922_);
v___x_2924_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2924_, 0, v___x_2923_);
lean_ctor_set(v___x_2924_, 1, v_a_2900_);
return v___x_2924_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg___boxed(lean_object* v_info_2925_, lean_object* v_depTrace_2926_, lean_object* v_depHash_2927_, lean_object* v_oldTrace_2928_, lean_object* v_a_2929_, lean_object* v_a_2930_, lean_object* v_a_2931_){
_start:
{
lean_object* v_res_2932_; 
v_res_2932_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(v_info_2925_, v_depTrace_2926_, v_depHash_2927_, v_oldTrace_2928_, v_a_2929_, v_a_2930_);
lean_dec_ref(v_a_2929_);
lean_dec_ref(v_oldTrace_2928_);
lean_dec(v_depHash_2927_);
lean_dec_ref(v_depTrace_2926_);
lean_dec_ref(v_info_2925_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(lean_object* v_a_2933_, lean_object* v_info_2934_, lean_object* v_depTrace_2935_, lean_object* v_savedTrace_2936_, lean_object* v_oldTrace_2937_, lean_object* v_a_2938_, lean_object* v_a_2939_, lean_object* v_a_2940_, lean_object* v_a_2941_, lean_object* v_a_2942_){
_start:
{
if (lean_obj_tag(v_savedTrace_2936_) == 2)
{
lean_object* v_data_2944_; lean_object* v___x_2946_; uint8_t v_isShared_2947_; uint8_t v_isSharedCheck_2995_; 
v_data_2944_ = lean_ctor_get(v_savedTrace_2936_, 0);
v_isSharedCheck_2995_ = !lean_is_exclusive(v_savedTrace_2936_);
if (v_isSharedCheck_2995_ == 0)
{
v___x_2946_ = v_savedTrace_2936_;
v_isShared_2947_ = v_isSharedCheck_2995_;
goto v_resetjp_2945_;
}
else
{
lean_inc(v_data_2944_);
lean_dec(v_savedTrace_2936_);
v___x_2946_ = lean_box(0);
v_isShared_2947_ = v_isSharedCheck_2995_;
goto v_resetjp_2945_;
}
v_resetjp_2945_:
{
uint64_t v_depHash_2948_; lean_object* v_log_2949_; lean_object* v___x_2950_; lean_object* v___x_2952_; 
v_depHash_2948_ = lean_ctor_get_uint64(v_data_2944_, sizeof(void*)*3);
v_log_2949_ = lean_ctor_get(v_data_2944_, 2);
lean_inc_ref(v_log_2949_);
lean_dec_ref(v_data_2944_);
v___x_2950_ = lean_box_uint64(v_depHash_2948_);
if (v_isShared_2947_ == 0)
{
lean_ctor_set_tag(v___x_2946_, 1);
lean_ctor_set(v___x_2946_, 0, v___x_2950_);
v___x_2952_ = v___x_2946_;
goto v_reusejp_2951_;
}
else
{
lean_object* v_reuseFailAlloc_2994_; 
v_reuseFailAlloc_2994_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2994_, 0, v___x_2950_);
v___x_2952_ = v_reuseFailAlloc_2994_;
goto v_reusejp_2951_;
}
v_reusejp_2951_:
{
lean_object* v___x_2953_; lean_object* v_a_2954_; lean_object* v_a_2955_; lean_object* v___x_2957_; uint8_t v_isShared_2958_; uint8_t v_isSharedCheck_2993_; 
v___x_2953_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(v_info_2934_, v_depTrace_2935_, v___x_2952_, v_oldTrace_2937_, v_a_2941_, v_a_2942_);
lean_dec_ref(v___x_2952_);
v_a_2954_ = lean_ctor_get(v___x_2953_, 0);
v_a_2955_ = lean_ctor_get(v___x_2953_, 1);
v_isSharedCheck_2993_ = !lean_is_exclusive(v___x_2953_);
if (v_isSharedCheck_2993_ == 0)
{
v___x_2957_ = v___x_2953_;
v_isShared_2958_ = v_isSharedCheck_2993_;
goto v_resetjp_2956_;
}
else
{
lean_inc(v_a_2955_);
lean_inc(v_a_2954_);
lean_dec(v___x_2953_);
v___x_2957_ = lean_box(0);
v_isShared_2958_ = v_isSharedCheck_2993_;
goto v_resetjp_2956_;
}
v_resetjp_2956_:
{
lean_object* v___y_2960_; lean_object* v___x_2964_; lean_object* v___x_2965_; uint8_t v___x_2966_; 
v___x_2964_ = lean_obj_tag_nat(v_a_2954_);
v___x_2965_ = lean_unsigned_to_nat(0u);
v___x_2966_ = lean_nat_dec_eq(v___x_2964_, v___x_2965_);
if (v___x_2966_ == 0)
{
lean_object* v_log_2967_; uint8_t v_action_2968_; uint8_t v_wantsRebuild_2969_; uint8_t v_canceled_2970_; lean_object* v_trace_2971_; lean_object* v_buildTime_2972_; lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_2992_; 
v_log_2967_ = lean_ctor_get(v_a_2955_, 0);
v_action_2968_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*3);
v_wantsRebuild_2969_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*3 + 1);
v_canceled_2970_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*3 + 2);
v_trace_2971_ = lean_ctor_get(v_a_2955_, 1);
v_buildTime_2972_ = lean_ctor_get(v_a_2955_, 2);
v_isSharedCheck_2992_ = !lean_is_exclusive(v_a_2955_);
if (v_isSharedCheck_2992_ == 0)
{
v___x_2974_ = v_a_2955_;
v_isShared_2975_ = v_isSharedCheck_2992_;
goto v_resetjp_2973_;
}
else
{
lean_inc(v_buildTime_2972_);
lean_inc(v_trace_2971_);
lean_inc(v_log_2967_);
lean_dec(v_a_2955_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_2992_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
uint8_t v___x_2976_; uint8_t v___x_2977_; lean_object* v___x_2979_; 
v___x_2976_ = 2;
v___x_2977_ = l_Lake_JobAction_merge(v_action_2968_, v___x_2976_);
if (v_isShared_2975_ == 0)
{
v___x_2979_ = v___x_2974_;
goto v_reusejp_2978_;
}
else
{
lean_object* v_reuseFailAlloc_2991_; 
v_reuseFailAlloc_2991_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2991_, 0, v_log_2967_);
lean_ctor_set(v_reuseFailAlloc_2991_, 1, v_trace_2971_);
lean_ctor_set(v_reuseFailAlloc_2991_, 2, v_buildTime_2972_);
lean_ctor_set_uint8(v_reuseFailAlloc_2991_, sizeof(void*)*3 + 1, v_wantsRebuild_2969_);
lean_ctor_set_uint8(v_reuseFailAlloc_2991_, sizeof(void*)*3 + 2, v_canceled_2970_);
v___x_2979_ = v_reuseFailAlloc_2991_;
goto v_reusejp_2978_;
}
v_reusejp_2978_:
{
lean_object* v___x_2980_; 
lean_ctor_set_uint8(v___x_2979_, sizeof(void*)*3, v___x_2977_);
v___x_2980_ = l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(v_log_2949_, v_a_2933_, v_a_2938_, v_a_2939_, v_a_2940_, v_a_2941_, v___x_2979_);
lean_dec_ref(v_log_2949_);
if (lean_ptr_tag(v___x_2980_) == 0)
{
lean_object* v_a_2981_; 
v_a_2981_ = lean_ctor_get(v___x_2980_, 1);
lean_inc(v_a_2981_);
lean_dec_ref_known(v___x_2980_, 2);
v___y_2960_ = v_a_2981_;
goto v___jp_2959_;
}
else
{
lean_object* v_a_2982_; lean_object* v_a_2983_; lean_object* v___x_2985_; uint8_t v_isShared_2986_; uint8_t v_isSharedCheck_2990_; 
lean_del_object(v___x_2957_);
lean_dec(v_a_2954_);
v_a_2982_ = lean_ctor_get(v___x_2980_, 0);
v_a_2983_ = lean_ctor_get(v___x_2980_, 1);
v_isSharedCheck_2990_ = !lean_is_exclusive(v___x_2980_);
if (v_isSharedCheck_2990_ == 0)
{
v___x_2985_ = v___x_2980_;
v_isShared_2986_ = v_isSharedCheck_2990_;
goto v_resetjp_2984_;
}
else
{
lean_inc(v_a_2983_);
lean_inc(v_a_2982_);
lean_dec(v___x_2980_);
v___x_2985_ = lean_box(0);
v_isShared_2986_ = v_isSharedCheck_2990_;
goto v_resetjp_2984_;
}
v_resetjp_2984_:
{
lean_object* v___x_2988_; 
if (v_isShared_2986_ == 0)
{
v___x_2988_ = v___x_2985_;
goto v_reusejp_2987_;
}
else
{
lean_object* v_reuseFailAlloc_2989_; 
v_reuseFailAlloc_2989_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2989_, 0, v_a_2982_);
lean_ctor_set(v_reuseFailAlloc_2989_, 1, v_a_2983_);
v___x_2988_ = v_reuseFailAlloc_2989_;
goto v_reusejp_2987_;
}
v_reusejp_2987_:
{
return v___x_2988_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_log_2949_);
v___y_2960_ = v_a_2955_;
goto v___jp_2959_;
}
v___jp_2959_:
{
lean_object* v___x_2962_; 
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 1, v___y_2960_);
v___x_2962_ = v___x_2957_;
goto v_reusejp_2961_;
}
else
{
lean_object* v_reuseFailAlloc_2963_; 
v_reuseFailAlloc_2963_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2963_, 0, v_a_2954_);
lean_ctor_set(v_reuseFailAlloc_2963_, 1, v___y_2960_);
v___x_2962_ = v_reuseFailAlloc_2963_;
goto v_reusejp_2961_;
}
v_reusejp_2961_:
{
return v___x_2962_;
}
}
}
}
}
}
else
{
lean_object* v_toBuildConfig_2996_; uint8_t v_oldMode_2997_; 
lean_dec(v_savedTrace_2936_);
v_toBuildConfig_2996_ = lean_ctor_get(v_a_2941_, 0);
v_oldMode_2997_ = lean_ctor_get_uint8(v_toBuildConfig_2996_, sizeof(void*)*6);
if (v_oldMode_2997_ == 0)
{
uint8_t v___x_2998_; lean_object* v___x_2999_; lean_object* v___x_3000_; 
v___x_2998_ = 0;
v___x_2999_ = lean_box(v___x_2998_);
v___x_3000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3000_, 0, v___x_2999_);
lean_ctor_set(v___x_3000_, 1, v_a_2942_);
return v___x_3000_;
}
else
{
uint8_t v___x_3001_; 
v___x_3001_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(v_info_2934_, v_oldTrace_2937_);
if (v___x_3001_ == 0)
{
uint8_t v___x_3002_; lean_object* v___x_3003_; lean_object* v___x_3004_; 
v___x_3002_ = 0;
v___x_3003_ = lean_box(v___x_3002_);
v___x_3004_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3004_, 0, v___x_3003_);
lean_ctor_set(v___x_3004_, 1, v_a_2942_);
return v___x_3004_;
}
else
{
uint8_t v___x_3005_; lean_object* v___x_3006_; lean_object* v___x_3007_; 
v___x_3005_ = 1;
v___x_3006_ = lean_box(v___x_3005_);
v___x_3007_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3007_, 0, v___x_3006_);
lean_ctor_set(v___x_3007_, 1, v_a_2942_);
return v___x_3007_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0___boxed(lean_object* v_a_3008_, lean_object* v_info_3009_, lean_object* v_depTrace_3010_, lean_object* v_savedTrace_3011_, lean_object* v_oldTrace_3012_, lean_object* v_a_3013_, lean_object* v_a_3014_, lean_object* v_a_3015_, lean_object* v_a_3016_, lean_object* v_a_3017_, lean_object* v_a_3018_){
_start:
{
lean_object* v_res_3019_; 
v_res_3019_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(v_a_3008_, v_info_3009_, v_depTrace_3010_, v_savedTrace_3011_, v_oldTrace_3012_, v_a_3013_, v_a_3014_, v_a_3015_, v_a_3016_, v_a_3017_);
lean_dec_ref(v_a_3016_);
lean_dec_ref(v_a_3015_);
lean_dec(v_a_3014_);
lean_dec(v_a_3013_);
lean_dec_ref(v_oldTrace_3012_);
lean_dec_ref(v_depTrace_3010_);
lean_dec_ref(v_info_3009_);
lean_dec_ref(v_a_3008_);
return v_res_3019_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2(void){
_start:
{
lean_object* v___x_3022_; lean_object* v___x_3023_; 
v___x_3022_ = lean_unsigned_to_nat(0u);
v___x_3023_ = lean_nat_to_int(v___x_3022_);
return v___x_3023_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3(void){
_start:
{
uint32_t v___x_3024_; lean_object* v___x_3025_; lean_object* v___x_3026_; 
v___x_3024_ = 0;
v___x_3025_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2, &l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2_once, _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2);
v___x_3026_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_3026_, 0, v___x_3025_);
lean_ctor_set_uint32(v___x_3026_, sizeof(void*)*1, v___x_3024_);
return v___x_3026_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(lean_object* v_self_3027_, lean_object* v_url_3028_, lean_object* v_archiveFile_3029_, lean_object* v_headers_3030_, lean_object* v_a_3031_, lean_object* v_a_3032_, lean_object* v_a_3033_, lean_object* v_a_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_){
_start:
{
lean_object* v___y_3039_; uint8_t v___y_3040_; lean_object* v___y_3041_; lean_object* v___y_3042_; uint8_t v___y_3043_; uint8_t v___y_3044_; lean_object* v___y_3045_; uint8_t v_a_3071_; lean_object* v_a_3072_; lean_object* v_a_3088_; lean_object* v_a_3089_; lean_object* v_log_3091_; uint8_t v_action_3092_; uint8_t v_wantsRebuild_3093_; uint8_t v_canceled_3094_; lean_object* v_trace_3095_; lean_object* v_buildTime_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3135_; 
v_log_3091_ = lean_ctor_get(v_a_3036_, 0);
v_action_3092_ = lean_ctor_get_uint8(v_a_3036_, sizeof(void*)*3);
v_wantsRebuild_3093_ = lean_ctor_get_uint8(v_a_3036_, sizeof(void*)*3 + 1);
v_canceled_3094_ = lean_ctor_get_uint8(v_a_3036_, sizeof(void*)*3 + 2);
v_trace_3095_ = lean_ctor_get(v_a_3036_, 1);
v_buildTime_3096_ = lean_ctor_get(v_a_3036_, 2);
v_isSharedCheck_3135_ = !lean_is_exclusive(v_a_3036_);
if (v_isSharedCheck_3135_ == 0)
{
v___x_3098_ = v_a_3036_;
v_isShared_3099_ = v_isSharedCheck_3135_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_buildTime_3096_);
lean_inc(v_trace_3095_);
lean_inc(v_log_3091_);
lean_dec(v_a_3036_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3135_;
goto v_resetjp_3097_;
}
v___jp_3038_:
{
uint8_t v___x_3046_; uint8_t v___x_3047_; uint8_t v___x_3048_; lean_object* v___x_3049_; 
v___x_3046_ = 1;
v___x_3047_ = 3;
v___x_3048_ = l_Lake_JobAction_merge(v___y_3044_, v___x_3047_);
v___x_3049_ = l_Lake_untar(v_archiveFile_3029_, v___y_3042_, v___x_3046_, v___y_3039_);
if (lean_ptr_tag(v___x_3049_) == 0)
{
lean_object* v_a_3050_; lean_object* v_a_3051_; lean_object* v___x_3053_; uint8_t v_isShared_3054_; uint8_t v_isSharedCheck_3059_; 
v_a_3050_ = lean_ctor_get(v___x_3049_, 0);
v_a_3051_ = lean_ctor_get(v___x_3049_, 1);
v_isSharedCheck_3059_ = !lean_is_exclusive(v___x_3049_);
if (v_isSharedCheck_3059_ == 0)
{
v___x_3053_ = v___x_3049_;
v_isShared_3054_ = v_isSharedCheck_3059_;
goto v_resetjp_3052_;
}
else
{
lean_inc(v_a_3051_);
lean_inc(v_a_3050_);
lean_dec(v___x_3049_);
v___x_3053_ = lean_box(0);
v_isShared_3054_ = v_isSharedCheck_3059_;
goto v_resetjp_3052_;
}
v_resetjp_3052_:
{
lean_object* v___x_3055_; lean_object* v___x_3057_; 
v___x_3055_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3055_, 0, v_a_3051_);
lean_ctor_set(v___x_3055_, 1, v___y_3041_);
lean_ctor_set(v___x_3055_, 2, v___y_3045_);
lean_ctor_set_uint8(v___x_3055_, sizeof(void*)*3, v___x_3048_);
lean_ctor_set_uint8(v___x_3055_, sizeof(void*)*3 + 1, v___y_3040_);
lean_ctor_set_uint8(v___x_3055_, sizeof(void*)*3 + 2, v___y_3043_);
if (v_isShared_3054_ == 0)
{
lean_ctor_set(v___x_3053_, 1, v___x_3055_);
v___x_3057_ = v___x_3053_;
goto v_reusejp_3056_;
}
else
{
lean_object* v_reuseFailAlloc_3058_; 
v_reuseFailAlloc_3058_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3058_, 0, v_a_3050_);
lean_ctor_set(v_reuseFailAlloc_3058_, 1, v___x_3055_);
v___x_3057_ = v_reuseFailAlloc_3058_;
goto v_reusejp_3056_;
}
v_reusejp_3056_:
{
return v___x_3057_;
}
}
}
else
{
lean_object* v_a_3060_; lean_object* v_a_3061_; lean_object* v___x_3063_; uint8_t v_isShared_3064_; uint8_t v_isSharedCheck_3069_; 
v_a_3060_ = lean_ctor_get(v___x_3049_, 0);
v_a_3061_ = lean_ctor_get(v___x_3049_, 1);
v_isSharedCheck_3069_ = !lean_is_exclusive(v___x_3049_);
if (v_isSharedCheck_3069_ == 0)
{
v___x_3063_ = v___x_3049_;
v_isShared_3064_ = v_isSharedCheck_3069_;
goto v_resetjp_3062_;
}
else
{
lean_inc(v_a_3061_);
lean_inc(v_a_3060_);
lean_dec(v___x_3049_);
v___x_3063_ = lean_box(0);
v_isShared_3064_ = v_isSharedCheck_3069_;
goto v_resetjp_3062_;
}
v_resetjp_3062_:
{
lean_object* v___x_3065_; lean_object* v___x_3067_; 
v___x_3065_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3065_, 0, v_a_3061_);
lean_ctor_set(v___x_3065_, 1, v___y_3041_);
lean_ctor_set(v___x_3065_, 2, v___y_3045_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3, v___x_3048_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 1, v___y_3040_);
lean_ctor_set_uint8(v___x_3065_, sizeof(void*)*3 + 2, v___y_3043_);
if (v_isShared_3064_ == 0)
{
lean_ctor_set(v___x_3063_, 1, v___x_3065_);
v___x_3067_ = v___x_3063_;
goto v_reusejp_3066_;
}
else
{
lean_object* v_reuseFailAlloc_3068_; 
v_reuseFailAlloc_3068_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3068_, 0, v_a_3060_);
lean_ctor_set(v_reuseFailAlloc_3068_, 1, v___x_3065_);
v___x_3067_ = v_reuseFailAlloc_3068_;
goto v_reusejp_3066_;
}
v_reusejp_3066_:
{
return v___x_3067_;
}
}
}
}
v___jp_3070_:
{
lean_object* v_config_3073_; lean_object* v_dir_3074_; lean_object* v_buildDir_3075_; lean_object* v_log_3076_; uint8_t v_action_3077_; uint8_t v_wantsRebuild_3078_; uint8_t v_canceled_3079_; lean_object* v_trace_3080_; lean_object* v_buildTime_3081_; lean_object* v___x_3082_; lean_object* v___x_3083_; uint8_t v___x_3084_; 
v_config_3073_ = lean_ctor_get(v_self_3027_, 6);
lean_inc_ref(v_config_3073_);
v_dir_3074_ = lean_ctor_get(v_self_3027_, 4);
lean_inc_ref(v_dir_3074_);
lean_dec_ref(v_self_3027_);
v_buildDir_3075_ = lean_ctor_get(v_config_3073_, 5);
lean_inc_ref(v_buildDir_3075_);
lean_dec_ref(v_config_3073_);
v_log_3076_ = lean_ctor_get(v_a_3072_, 0);
v_action_3077_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*3);
v_wantsRebuild_3078_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*3 + 1);
v_canceled_3079_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*3 + 2);
v_trace_3080_ = lean_ctor_get(v_a_3072_, 1);
v_buildTime_3081_ = lean_ctor_get(v_a_3072_, 2);
v___x_3082_ = l_System_FilePath_normalize(v_buildDir_3075_);
v___x_3083_ = l_Lake_joinRelative(v_dir_3074_, v___x_3082_);
v___x_3084_ = l_System_FilePath_pathExists(v___x_3083_);
if (v_a_3071_ == 0)
{
lean_inc(v_buildTime_3081_);
lean_inc_ref(v_trace_3080_);
lean_inc_ref(v_log_3076_);
lean_dec_ref(v_a_3072_);
v___y_3039_ = v_log_3076_;
v___y_3040_ = v_wantsRebuild_3078_;
v___y_3041_ = v_trace_3080_;
v___y_3042_ = v___x_3083_;
v___y_3043_ = v_canceled_3079_;
v___y_3044_ = v_action_3077_;
v___y_3045_ = v_buildTime_3081_;
goto v___jp_3038_;
}
else
{
if (v___x_3084_ == 0)
{
lean_inc(v_buildTime_3081_);
lean_inc_ref(v_trace_3080_);
lean_inc_ref(v_log_3076_);
lean_dec_ref(v_a_3072_);
v___y_3039_ = v_log_3076_;
v___y_3040_ = v_wantsRebuild_3078_;
v___y_3041_ = v_trace_3080_;
v___y_3042_ = v___x_3083_;
v___y_3043_ = v_canceled_3079_;
v___y_3044_ = v_action_3077_;
v___y_3045_ = v_buildTime_3081_;
goto v___jp_3038_;
}
else
{
lean_object* v___x_3085_; lean_object* v___x_3086_; 
lean_dec_ref(v___x_3083_);
lean_dec_ref(v_archiveFile_3029_);
v___x_3085_ = lean_box(0);
v___x_3086_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3086_, 0, v___x_3085_);
lean_ctor_set(v___x_3086_, 1, v_a_3072_);
return v___x_3086_;
}
}
}
v___jp_3087_:
{
lean_object* v___x_3090_; 
v___x_3090_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3090_, 0, v_a_3088_);
lean_ctor_set(v___x_3090_, 1, v_a_3089_);
return v___x_3090_;
}
v_resetjp_3097_:
{
uint64_t v___x_3100_; uint64_t v___x_3101_; uint64_t v_depTrace_3102_; lean_object* v___x_3103_; lean_object* v_traceFile_3104_; lean_object* v___x_3105_; lean_object* v___x_3106_; lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; uint8_t v___x_3110_; lean_object* v___x_3111_; 
v___x_3100_ = l_Lake_Hash_nil;
v___x_3101_ = lean_string_hash(v_url_3028_);
v_depTrace_3102_ = lean_uint64_mix_hash(v___x_3100_, v___x_3101_);
v___x_3103_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__0));
lean_inc_ref(v_archiveFile_3029_);
v_traceFile_3104_ = l_System_FilePath_addExtension(v_archiveFile_3029_, v___x_3103_);
v___x_3105_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__1));
v___x_3106_ = lean_box(0);
v___x_3107_ = lean_unsigned_to_nat(0u);
v___x_3108_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3);
v___x_3109_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_3109_, 0, v___x_3105_);
lean_ctor_set(v___x_3109_, 1, v___x_3106_);
lean_ctor_set(v___x_3109_, 2, v___x_3108_);
lean_ctor_set_uint64(v___x_3109_, sizeof(void*)*3, v_depTrace_3102_);
v___x_3110_ = 4;
lean_inc_ref(v_traceFile_3104_);
v___x_3111_ = l_Lake_readTraceFile(v_traceFile_3104_, v_log_3091_);
if (lean_ptr_tag(v___x_3111_) == 0)
{
lean_object* v_a_3112_; lean_object* v_a_3113_; lean_object* v___x_3115_; 
v_a_3112_ = lean_ctor_get(v___x_3111_, 0);
lean_inc(v_a_3112_);
v_a_3113_ = lean_ctor_get(v___x_3111_, 1);
lean_inc(v_a_3113_);
lean_dec_ref_known(v___x_3111_, 2);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 0, v_a_3113_);
v___x_3115_ = v___x_3098_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3129_; 
v_reuseFailAlloc_3129_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3129_, 0, v_a_3113_);
lean_ctor_set(v_reuseFailAlloc_3129_, 1, v_trace_3095_);
lean_ctor_set(v_reuseFailAlloc_3129_, 2, v_buildTime_3096_);
lean_ctor_set_uint8(v_reuseFailAlloc_3129_, sizeof(void*)*3, v_action_3092_);
lean_ctor_set_uint8(v_reuseFailAlloc_3129_, sizeof(void*)*3 + 1, v_wantsRebuild_3093_);
lean_ctor_set_uint8(v_reuseFailAlloc_3129_, sizeof(void*)*3 + 2, v_canceled_3094_);
v___x_3115_ = v_reuseFailAlloc_3129_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
lean_object* v___x_3116_; 
v___x_3116_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(v_a_3031_, v_archiveFile_3029_, v___x_3109_, v_a_3112_, v___x_3108_, v_a_3032_, v_a_3033_, v_a_3034_, v_a_3035_, v___x_3115_);
if (lean_ptr_tag(v___x_3116_) == 0)
{
lean_object* v_a_3117_; lean_object* v_a_3118_; lean_object* v___x_3119_; uint8_t v___x_3120_; 
v_a_3117_ = lean_ctor_get(v___x_3116_, 0);
lean_inc(v_a_3117_);
v_a_3118_ = lean_ctor_get(v___x_3116_, 1);
lean_inc(v_a_3118_);
lean_dec_ref_known(v___x_3116_, 2);
v___x_3119_ = lean_obj_tag_nat(v_a_3117_);
lean_dec(v_a_3117_);
v___x_3120_ = lean_nat_dec_eq(v___x_3119_, v___x_3107_);
if (v___x_3120_ == 0)
{
uint8_t v___x_3121_; 
lean_dec_ref_known(v___x_3109_, 3);
lean_dec_ref(v_traceFile_3104_);
lean_dec_ref(v_url_3028_);
v___x_3121_ = 1;
v_a_3071_ = v___x_3121_;
v_a_3072_ = v_a_3118_;
goto v___jp_3070_;
}
else
{
uint8_t v___x_3122_; lean_object* v___x_3123_; 
v___x_3122_ = 0;
lean_inc_ref(v_archiveFile_3029_);
v___x_3123_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(v_url_3028_, v_archiveFile_3029_, v_headers_3030_, v___x_3109_, v_traceFile_3104_, v___x_3110_, v_a_3035_, v_a_3118_);
if (lean_ptr_tag(v___x_3123_) == 0)
{
lean_object* v_a_3124_; 
v_a_3124_ = lean_ctor_get(v___x_3123_, 1);
lean_inc(v_a_3124_);
lean_dec_ref_known(v___x_3123_, 2);
v_a_3071_ = v___x_3122_;
v_a_3072_ = v_a_3124_;
goto v___jp_3070_;
}
else
{
lean_object* v_a_3125_; lean_object* v_a_3126_; 
lean_dec_ref(v_archiveFile_3029_);
lean_dec_ref(v_self_3027_);
v_a_3125_ = lean_ctor_get(v___x_3123_, 0);
lean_inc(v_a_3125_);
v_a_3126_ = lean_ctor_get(v___x_3123_, 1);
lean_inc(v_a_3126_);
lean_dec_ref_known(v___x_3123_, 2);
v_a_3088_ = v_a_3125_;
v_a_3089_ = v_a_3126_;
goto v___jp_3087_;
}
}
}
else
{
lean_object* v_a_3127_; lean_object* v_a_3128_; 
lean_dec_ref_known(v___x_3109_, 3);
lean_dec_ref(v_traceFile_3104_);
lean_dec_ref(v_archiveFile_3029_);
lean_dec_ref(v_url_3028_);
lean_dec_ref(v_self_3027_);
v_a_3127_ = lean_ctor_get(v___x_3116_, 0);
lean_inc(v_a_3127_);
v_a_3128_ = lean_ctor_get(v___x_3116_, 1);
lean_inc(v_a_3128_);
lean_dec_ref_known(v___x_3116_, 2);
v_a_3088_ = v_a_3127_;
v_a_3089_ = v_a_3128_;
goto v___jp_3087_;
}
}
}
else
{
lean_object* v_a_3130_; lean_object* v_a_3131_; lean_object* v___x_3133_; 
lean_dec_ref_known(v___x_3109_, 3);
lean_dec_ref(v_traceFile_3104_);
lean_dec_ref(v_archiveFile_3029_);
lean_dec_ref(v_url_3028_);
lean_dec_ref(v_self_3027_);
v_a_3130_ = lean_ctor_get(v___x_3111_, 0);
lean_inc(v_a_3130_);
v_a_3131_ = lean_ctor_get(v___x_3111_, 1);
lean_inc(v_a_3131_);
lean_dec_ref_known(v___x_3111_, 2);
if (v_isShared_3099_ == 0)
{
lean_ctor_set(v___x_3098_, 0, v_a_3131_);
v___x_3133_ = v___x_3098_;
goto v_reusejp_3132_;
}
else
{
lean_object* v_reuseFailAlloc_3134_; 
v_reuseFailAlloc_3134_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3134_, 0, v_a_3131_);
lean_ctor_set(v_reuseFailAlloc_3134_, 1, v_trace_3095_);
lean_ctor_set(v_reuseFailAlloc_3134_, 2, v_buildTime_3096_);
lean_ctor_set_uint8(v_reuseFailAlloc_3134_, sizeof(void*)*3, v_action_3092_);
lean_ctor_set_uint8(v_reuseFailAlloc_3134_, sizeof(void*)*3 + 1, v_wantsRebuild_3093_);
lean_ctor_set_uint8(v_reuseFailAlloc_3134_, sizeof(void*)*3 + 2, v_canceled_3094_);
v___x_3133_ = v_reuseFailAlloc_3134_;
goto v_reusejp_3132_;
}
v_reusejp_3132_:
{
v_a_3088_ = v_a_3130_;
v_a_3089_ = v___x_3133_;
goto v___jp_3087_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___boxed(lean_object* v_self_3136_, lean_object* v_url_3137_, lean_object* v_archiveFile_3138_, lean_object* v_headers_3139_, lean_object* v_a_3140_, lean_object* v_a_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v_a_3144_, lean_object* v_a_3145_, lean_object* v_a_3146_){
_start:
{
lean_object* v_res_3147_; 
v_res_3147_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_self_3136_, v_url_3137_, v_archiveFile_3138_, v_headers_3139_, v_a_3140_, v_a_3141_, v_a_3142_, v_a_3143_, v_a_3144_, v_a_3145_);
lean_dec_ref(v_a_3144_);
lean_dec_ref(v_a_3143_);
lean_dec(v_a_3142_);
lean_dec(v_a_3141_);
lean_dec_ref(v_a_3140_);
lean_dec_ref(v_headers_3139_);
return v_res_3147_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0(lean_object* v_a_3148_, lean_object* v_info_3149_, lean_object* v_depTrace_3150_, lean_object* v_depHash_3151_, lean_object* v_oldTrace_3152_, lean_object* v_a_3153_, lean_object* v_a_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_){
_start:
{
lean_object* v___x_3159_; 
v___x_3159_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(v_info_3149_, v_depTrace_3150_, v_depHash_3151_, v_oldTrace_3152_, v_a_3156_, v_a_3157_);
return v___x_3159_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___boxed(lean_object* v_a_3160_, lean_object* v_info_3161_, lean_object* v_depTrace_3162_, lean_object* v_depHash_3163_, lean_object* v_oldTrace_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_){
_start:
{
lean_object* v_res_3171_; 
v_res_3171_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0(v_a_3160_, v_info_3161_, v_depTrace_3162_, v_depHash_3163_, v_oldTrace_3164_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_);
lean_dec_ref(v_a_3168_);
lean_dec_ref(v_a_3167_);
lean_dec(v_a_3166_);
lean_dec(v_a_3165_);
lean_dec_ref(v_oldTrace_3164_);
lean_dec(v_depHash_3163_);
lean_dec_ref(v_depTrace_3162_);
lean_dec_ref(v_info_3161_);
lean_dec_ref(v_a_3160_);
return v_res_3171_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0(lean_object* v_getUrl_3172_, lean_object* v_pkg_3173_, lean_object* v_archiveFile_3174_, lean_object* v_headers_3175_, lean_object* v___y_3176_, lean_object* v___y_3177_, lean_object* v___y_3178_, lean_object* v___y_3179_, lean_object* v___y_3180_, lean_object* v___y_3181_){
_start:
{
uint8_t v_r_3184_; lean_object* v___y_3185_; lean_object* v_a_3189_; lean_object* v___x_3206_; 
lean_inc_ref(v___y_3180_);
lean_inc_ref(v___y_3179_);
lean_inc(v___y_3178_);
lean_inc(v___y_3177_);
lean_inc_ref(v___y_3176_);
lean_inc_ref(v_pkg_3173_);
v___x_3206_ = lean_apply_8(v_getUrl_3172_, v_pkg_3173_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v___y_3181_, lean_box(0));
if (lean_ptr_tag(v___x_3206_) == 0)
{
lean_object* v_a_3207_; lean_object* v_a_3208_; lean_object* v___x_3209_; lean_object* v___x_3210_; 
v_a_3207_ = lean_ctor_get(v___x_3206_, 0);
lean_inc(v_a_3207_);
v_a_3208_ = lean_ctor_get(v___x_3206_, 1);
lean_inc(v_a_3208_);
lean_dec_ref_known(v___x_3206_, 2);
lean_inc_ref(v_pkg_3173_);
v___x_3209_ = lean_apply_1(v_archiveFile_3174_, v_pkg_3173_);
v___x_3210_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_pkg_3173_, v_a_3207_, v___x_3209_, v_headers_3175_, v___y_3176_, v___y_3177_, v___y_3178_, v___y_3179_, v___y_3180_, v_a_3208_);
lean_dec_ref(v___y_3176_);
if (lean_ptr_tag(v___x_3210_) == 0)
{
lean_object* v_a_3211_; uint8_t v___x_3212_; 
v_a_3211_ = lean_ctor_get(v___x_3210_, 1);
lean_inc(v_a_3211_);
lean_dec_ref_known(v___x_3210_, 2);
v___x_3212_ = 1;
v_r_3184_ = v___x_3212_;
v___y_3185_ = v_a_3211_;
goto v___jp_3183_;
}
else
{
lean_object* v_a_3213_; 
v_a_3213_ = lean_ctor_get(v___x_3210_, 1);
lean_inc(v_a_3213_);
lean_dec_ref_known(v___x_3210_, 2);
v_a_3189_ = v_a_3213_;
goto v___jp_3188_;
}
}
else
{
lean_object* v_a_3214_; 
lean_dec_ref(v___y_3176_);
lean_dec_ref(v_archiveFile_3174_);
lean_dec_ref(v_pkg_3173_);
v_a_3214_ = lean_ctor_get(v___x_3206_, 1);
lean_inc(v_a_3214_);
lean_dec_ref_known(v___x_3206_, 2);
v_a_3189_ = v_a_3214_;
goto v___jp_3188_;
}
v___jp_3183_:
{
lean_object* v___x_3186_; lean_object* v___x_3187_; 
v___x_3186_ = lean_box(v_r_3184_);
v___x_3187_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3187_, 0, v___x_3186_);
lean_ctor_set(v___x_3187_, 1, v___y_3185_);
return v___x_3187_;
}
v___jp_3188_:
{
lean_object* v_log_3190_; uint8_t v_action_3191_; uint8_t v_wantsRebuild_3192_; uint8_t v_canceled_3193_; lean_object* v_trace_3194_; lean_object* v_buildTime_3195_; lean_object* v___x_3197_; uint8_t v_isShared_3198_; uint8_t v_isSharedCheck_3205_; 
v_log_3190_ = lean_ctor_get(v_a_3189_, 0);
v_action_3191_ = lean_ctor_get_uint8(v_a_3189_, sizeof(void*)*3);
v_wantsRebuild_3192_ = lean_ctor_get_uint8(v_a_3189_, sizeof(void*)*3 + 1);
v_canceled_3193_ = lean_ctor_get_uint8(v_a_3189_, sizeof(void*)*3 + 2);
v_trace_3194_ = lean_ctor_get(v_a_3189_, 1);
v_buildTime_3195_ = lean_ctor_get(v_a_3189_, 2);
v_isSharedCheck_3205_ = !lean_is_exclusive(v_a_3189_);
if (v_isSharedCheck_3205_ == 0)
{
v___x_3197_ = v_a_3189_;
v_isShared_3198_ = v_isSharedCheck_3205_;
goto v_resetjp_3196_;
}
else
{
lean_inc(v_buildTime_3195_);
lean_inc(v_trace_3194_);
lean_inc(v_log_3190_);
lean_dec(v_a_3189_);
v___x_3197_ = lean_box(0);
v_isShared_3198_ = v_isSharedCheck_3205_;
goto v_resetjp_3196_;
}
v_resetjp_3196_:
{
uint8_t v___x_3199_; uint8_t v___x_3200_; lean_object* v___x_3202_; 
v___x_3199_ = 4;
v___x_3200_ = l_Lake_JobAction_merge(v_action_3191_, v___x_3199_);
if (v_isShared_3198_ == 0)
{
v___x_3202_ = v___x_3197_;
goto v_reusejp_3201_;
}
else
{
lean_object* v_reuseFailAlloc_3204_; 
v_reuseFailAlloc_3204_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3204_, 0, v_log_3190_);
lean_ctor_set(v_reuseFailAlloc_3204_, 1, v_trace_3194_);
lean_ctor_set(v_reuseFailAlloc_3204_, 2, v_buildTime_3195_);
lean_ctor_set_uint8(v_reuseFailAlloc_3204_, sizeof(void*)*3 + 1, v_wantsRebuild_3192_);
lean_ctor_set_uint8(v_reuseFailAlloc_3204_, sizeof(void*)*3 + 2, v_canceled_3193_);
v___x_3202_ = v_reuseFailAlloc_3204_;
goto v_reusejp_3201_;
}
v_reusejp_3201_:
{
uint8_t v___x_3203_; 
lean_ctor_set_uint8(v___x_3202_, sizeof(void*)*3, v___x_3200_);
v___x_3203_ = 0;
v_r_3184_ = v___x_3203_;
v___y_3185_ = v___x_3202_;
goto v___jp_3183_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0___boxed(lean_object* v_getUrl_3215_, lean_object* v_pkg_3216_, lean_object* v_archiveFile_3217_, lean_object* v_headers_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_, lean_object* v___y_3221_, lean_object* v___y_3222_, lean_object* v___y_3223_, lean_object* v___y_3224_, lean_object* v___y_3225_){
_start:
{
lean_object* v_res_3226_; 
v_res_3226_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0(v_getUrl_3215_, v_pkg_3216_, v_archiveFile_3217_, v_headers_3218_, v___y_3219_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_, v___y_3224_);
lean_dec_ref(v___y_3223_);
lean_dec_ref(v___y_3222_);
lean_dec(v___y_3221_);
lean_dec(v___y_3220_);
lean_dec_ref(v_headers_3218_);
return v_res_3226_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1(lean_object* v_getUrl_3227_, lean_object* v_archiveFile_3228_, lean_object* v_headers_3229_, lean_object* v_facet_3230_, lean_object* v___x_3231_, lean_object* v_pkg_3232_, lean_object* v___y_3233_, lean_object* v___y_3234_, lean_object* v___y_3235_, lean_object* v___y_3236_, lean_object* v___y_3237_, lean_object* v___y_3238_){
_start:
{
lean_object* v_baseName_3240_; lean_object* v___f_3241_; uint8_t v___x_3242_; lean_object* v___x_3243_; lean_object* v___x_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3247_; lean_object* v___x_3248_; lean_object* v___x_3249_; lean_object* v___x_3250_; lean_object* v___x_3251_; lean_object* v___x_3252_; lean_object* v___x_3253_; lean_object* v___x_3254_; 
v_baseName_3240_ = lean_ctor_get(v_pkg_3232_, 1);
lean_inc(v_baseName_3240_);
v___f_3241_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_3241_, 0, v_getUrl_3227_);
lean_closure_set(v___f_3241_, 1, v_pkg_3232_);
lean_closure_set(v___f_3241_, 2, v_archiveFile_3228_);
lean_closure_set(v___f_3241_, 3, v_headers_3229_);
v___x_3242_ = 1;
v___x_3243_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3240_, v___x_3242_);
v___x_3244_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3245_ = lean_string_append(v___x_3243_, v___x_3244_);
v___x_3246_ = l_Lake_Name_eraseHead(v_facet_3230_);
v___x_3247_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3246_, v___x_3242_);
v___x_3248_ = lean_string_append(v___x_3245_, v___x_3247_);
lean_dec_ref(v___x_3247_);
v___x_3249_ = lean_unsigned_to_nat(0u);
v___x_3250_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_3231_);
v___x_3251_ = lean_alloc_closure((void*)(l_Lake_Job_async___boxed), 12, 5);
lean_closure_set(v___x_3251_, 0, lean_box(0));
lean_closure_set(v___x_3251_, 1, v___x_3231_);
lean_closure_set(v___x_3251_, 2, v___f_3241_);
lean_closure_set(v___x_3251_, 3, v___x_3249_);
lean_closure_set(v___x_3251_, 4, v___x_3250_);
v___x_3252_ = lean_alloc_closure((void*)(l_Lake_JobM_runSpawnM___boxed), 9, 2);
lean_closure_set(v___x_3252_, 0, lean_box(0));
lean_closure_set(v___x_3252_, 1, v___x_3251_);
v___x_3253_ = lean_alloc_closure((void*)(l_Lake_FetchM_runJobM___boxed), 9, 2);
lean_closure_set(v___x_3253_, 0, lean_box(0));
lean_closure_set(v___x_3253_, 1, v___x_3252_);
v___x_3254_ = l_Lake_ensureJob___redArg(v___x_3231_, v___x_3253_, v___y_3233_, v___y_3234_, v___y_3235_, v___y_3236_, v___y_3237_, v___y_3238_);
if (lean_ptr_tag(v___x_3254_) == 0)
{
lean_object* v_a_3255_; lean_object* v_a_3256_; lean_object* v___x_3258_; uint8_t v_isShared_3259_; uint8_t v_isSharedCheck_3279_; 
v_a_3255_ = lean_ctor_get(v___x_3254_, 0);
v_a_3256_ = lean_ctor_get(v___x_3254_, 1);
v_isSharedCheck_3279_ = !lean_is_exclusive(v___x_3254_);
if (v_isSharedCheck_3279_ == 0)
{
v___x_3258_ = v___x_3254_;
v_isShared_3259_ = v_isSharedCheck_3279_;
goto v_resetjp_3257_;
}
else
{
lean_inc(v_a_3256_);
lean_inc(v_a_3255_);
lean_dec(v___x_3254_);
v___x_3258_ = lean_box(0);
v_isShared_3259_ = v_isSharedCheck_3279_;
goto v_resetjp_3257_;
}
v_resetjp_3257_:
{
lean_object* v_task_3260_; lean_object* v_kind_3261_; lean_object* v___x_3263_; uint8_t v_isShared_3264_; uint8_t v_isSharedCheck_3277_; 
v_task_3260_ = lean_ctor_get(v_a_3255_, 0);
v_kind_3261_ = lean_ctor_get(v_a_3255_, 1);
v_isSharedCheck_3277_ = !lean_is_exclusive(v_a_3255_);
if (v_isSharedCheck_3277_ == 0)
{
lean_object* v_unused_3278_; 
v_unused_3278_ = lean_ctor_get(v_a_3255_, 2);
lean_dec(v_unused_3278_);
v___x_3263_ = v_a_3255_;
v_isShared_3264_ = v_isSharedCheck_3277_;
goto v_resetjp_3262_;
}
else
{
lean_inc(v_kind_3261_);
lean_inc(v_task_3260_);
lean_dec(v_a_3255_);
v___x_3263_ = lean_box(0);
v_isShared_3264_ = v_isSharedCheck_3277_;
goto v_resetjp_3262_;
}
v_resetjp_3262_:
{
lean_object* v_registeredJobs_3265_; lean_object* v_job_3267_; 
v_registeredJobs_3265_ = lean_ctor_get(v___y_3237_, 4);
if (v_isShared_3264_ == 0)
{
lean_ctor_set(v___x_3263_, 2, v___x_3248_);
v_job_3267_ = v___x_3263_;
goto v_reusejp_3266_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v_task_3260_);
lean_ctor_set(v_reuseFailAlloc_3276_, 1, v_kind_3261_);
lean_ctor_set(v_reuseFailAlloc_3276_, 2, v___x_3248_);
v_job_3267_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3266_;
}
v_reusejp_3266_:
{
lean_object* v___x_3268_; lean_object* v___x_3269_; lean_object* v___x_3270_; lean_object* v___x_3271_; lean_object* v___x_3272_; lean_object* v___x_3274_; 
lean_ctor_set_uint8(v_job_3267_, sizeof(void*)*3, v___x_3242_);
v___x_3268_ = lean_st_ref_take(v_registeredJobs_3265_);
lean_inc_ref(v_job_3267_);
v___x_3269_ = l_Lake_Job_toOpaque___redArg(v_job_3267_);
v___x_3270_ = lean_array_push(v___x_3268_, v___x_3269_);
v___x_3271_ = lean_st_ref_put(v_registeredJobs_3265_, v___x_3270_);
v___x_3272_ = l_Lake_Job_renew___redArg(v_job_3267_);
if (v_isShared_3259_ == 0)
{
lean_ctor_set(v___x_3258_, 0, v___x_3272_);
v___x_3274_ = v___x_3258_;
goto v_reusejp_3273_;
}
else
{
lean_object* v_reuseFailAlloc_3275_; 
v_reuseFailAlloc_3275_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3275_, 0, v___x_3272_);
lean_ctor_set(v_reuseFailAlloc_3275_, 1, v_a_3256_);
v___x_3274_ = v_reuseFailAlloc_3275_;
goto v_reusejp_3273_;
}
v_reusejp_3273_:
{
return v___x_3274_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3248_);
return v___x_3254_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed(lean_object* v_getUrl_3280_, lean_object* v_archiveFile_3281_, lean_object* v_headers_3282_, lean_object* v_facet_3283_, lean_object* v___x_3284_, lean_object* v_pkg_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_, lean_object* v___y_3288_, lean_object* v___y_3289_, lean_object* v___y_3290_, lean_object* v___y_3291_, lean_object* v___y_3292_){
_start:
{
lean_object* v_res_3293_; 
v_res_3293_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1(v_getUrl_3280_, v_archiveFile_3281_, v_headers_3282_, v_facet_3283_, v___x_3284_, v_pkg_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_);
lean_dec_ref(v___y_3290_);
lean_dec_ref(v___y_3289_);
lean_dec(v___y_3288_);
lean_dec(v___y_3287_);
return v_res_3293_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg(lean_object* v_facet_3294_, lean_object* v_archiveFile_3295_, lean_object* v_getUrl_3296_, lean_object* v_headers_3297_){
_start:
{
lean_object* v___x_3298_; lean_object* v___f_3299_; lean_object* v___x_3300_; uint8_t v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; 
v___x_3298_ = l_Lake_instDataKindBool;
v___f_3299_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed), 13, 5);
lean_closure_set(v___f_3299_, 0, v_getUrl_3296_);
lean_closure_set(v___f_3299_, 1, v_archiveFile_3295_);
lean_closure_set(v___f_3299_, 2, v_headers_3297_);
lean_closure_set(v___f_3299_, 3, v_facet_3294_);
lean_closure_set(v___f_3299_, 4, v___x_3298_);
v___x_3300_ = l_Lake_Package_keyword;
v___x_3301_ = 1;
v___x_3302_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_3303_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3303_, 0, v___x_3300_);
lean_ctor_set(v___x_3303_, 1, v___f_3299_);
lean_ctor_set(v___x_3303_, 2, v___x_3298_);
lean_ctor_set(v___x_3303_, 3, v___x_3302_);
lean_ctor_set_uint8(v___x_3303_, sizeof(void*)*4, v___x_3301_);
lean_ctor_set_uint8(v___x_3303_, sizeof(void*)*4 + 1, v___x_3301_);
return v___x_3303_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig(lean_object* v_facet_3304_, lean_object* v_archiveFile_3305_, lean_object* v_getUrl_3306_, lean_object* v_headers_3307_, lean_object* v_inst_3308_){
_start:
{
lean_object* v___x_3309_; lean_object* v___f_3310_; lean_object* v___x_3311_; uint8_t v___x_3312_; lean_object* v___x_3313_; lean_object* v___x_3314_; 
v___x_3309_ = l_Lake_instDataKindBool;
v___f_3310_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed), 13, 5);
lean_closure_set(v___f_3310_, 0, v_getUrl_3306_);
lean_closure_set(v___f_3310_, 1, v_archiveFile_3305_);
lean_closure_set(v___f_3310_, 2, v_headers_3307_);
lean_closure_set(v___f_3310_, 3, v_facet_3304_);
lean_closure_set(v___f_3310_, 4, v___x_3309_);
v___x_3311_ = l_Lake_Package_keyword;
v___x_3312_ = 1;
v___x_3313_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_3314_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3314_, 0, v___x_3311_);
lean_ctor_set(v___x_3314_, 1, v___f_3310_);
lean_ctor_set(v___x_3314_, 2, v___x_3309_);
lean_ctor_set(v___x_3314_, 3, v___x_3313_);
lean_ctor_set_uint8(v___x_3314_, sizeof(void*)*4, v___x_3312_);
lean_ctor_set_uint8(v___x_3314_, sizeof(void*)*4 + 1, v___x_3312_);
return v___x_3314_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0(lean_object* v_what_3316_, lean_object* v_baseName_3317_, lean_object* v_optFacet_3318_, uint8_t v_success_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_, lean_object* v___y_3325_){
_start:
{
lean_object* v_a_3328_; lean_object* v_a_3329_; 
if (v_success_3319_ == 0)
{
lean_object* v_toBuildConfig_3351_; uint8_t v_verbosity_3352_; lean_object* v___x_3353_; lean_object* v___x_3354_; lean_object* v___x_3355_; uint8_t v___x_3356_; 
v_toBuildConfig_3351_ = lean_ctor_get(v___y_3324_, 0);
v_verbosity_3352_ = lean_ctor_get_uint8(v_toBuildConfig_3351_, sizeof(void*)*6 + 4);
v___x_3353_ = lean_box(v_verbosity_3352_);
v___x_3354_ = lean_obj_tag_nat(v___x_3353_);
lean_dec(v___x_3353_);
v___x_3355_ = lean_unsigned_to_nat(2u);
v___x_3356_ = lean_nat_dec_eq(v___x_3354_, v___x_3355_);
if (v___x_3356_ == 0)
{
lean_object* v___x_3357_; 
lean_dec(v_optFacet_3318_);
lean_dec(v_baseName_3317_);
v___x_3357_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3328_ = v___x_3357_;
v_a_3329_ = v___y_3325_;
goto v___jp_3327_;
}
else
{
lean_object* v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; lean_object* v___x_3361_; lean_object* v___x_3362_; lean_object* v___x_3363_; lean_object* v___x_3364_; lean_object* v___x_3365_; lean_object* v___x_3366_; lean_object* v___x_3367_; 
v___x_3358_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3359_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3317_, v___x_3356_);
v___x_3360_ = lean_string_append(v___x_3358_, v___x_3359_);
lean_dec_ref(v___x_3359_);
v___x_3361_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3362_ = lean_string_append(v___x_3360_, v___x_3361_);
v___x_3363_ = l_Lake_Name_eraseHead(v_optFacet_3318_);
v___x_3364_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3363_, v___x_3356_);
v___x_3365_ = lean_string_append(v___x_3362_, v___x_3364_);
lean_dec_ref(v___x_3364_);
v___x_3366_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3367_ = lean_string_append(v___x_3365_, v___x_3366_);
v_a_3328_ = v___x_3367_;
v_a_3329_ = v___y_3325_;
goto v___jp_3327_;
}
}
else
{
lean_object* v___x_3368_; lean_object* v___x_3369_; 
lean_dec(v_optFacet_3318_);
lean_dec(v_baseName_3317_);
v___x_3368_ = lean_box(0);
v___x_3369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3369_, 0, v___x_3368_);
lean_ctor_set(v___x_3369_, 1, v___y_3325_);
return v___x_3369_;
}
v___jp_3327_:
{
lean_object* v_log_3330_; uint8_t v_action_3331_; uint8_t v_wantsRebuild_3332_; uint8_t v_canceled_3333_; lean_object* v_trace_3334_; lean_object* v_buildTime_3335_; lean_object* v___x_3337_; uint8_t v_isShared_3338_; uint8_t v_isSharedCheck_3350_; 
v_log_3330_ = lean_ctor_get(v_a_3329_, 0);
v_action_3331_ = lean_ctor_get_uint8(v_a_3329_, sizeof(void*)*3);
v_wantsRebuild_3332_ = lean_ctor_get_uint8(v_a_3329_, sizeof(void*)*3 + 1);
v_canceled_3333_ = lean_ctor_get_uint8(v_a_3329_, sizeof(void*)*3 + 2);
v_trace_3334_ = lean_ctor_get(v_a_3329_, 1);
v_buildTime_3335_ = lean_ctor_get(v_a_3329_, 2);
v_isSharedCheck_3350_ = !lean_is_exclusive(v_a_3329_);
if (v_isSharedCheck_3350_ == 0)
{
v___x_3337_ = v_a_3329_;
v_isShared_3338_ = v_isSharedCheck_3350_;
goto v_resetjp_3336_;
}
else
{
lean_inc(v_buildTime_3335_);
lean_inc(v_trace_3334_);
lean_inc(v_log_3330_);
lean_dec(v_a_3329_);
v___x_3337_ = lean_box(0);
v_isShared_3338_ = v_isSharedCheck_3350_;
goto v_resetjp_3336_;
}
v_resetjp_3336_:
{
lean_object* v___x_3339_; lean_object* v___x_3340_; lean_object* v___x_3341_; uint8_t v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3347_; 
v___x_3339_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___closed__0));
v___x_3340_ = lean_string_append(v___x_3339_, v_what_3316_);
v___x_3341_ = lean_string_append(v___x_3340_, v_a_3328_);
lean_dec_ref(v_a_3328_);
v___x_3342_ = 3;
v___x_3343_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3343_, 0, v___x_3341_);
lean_ctor_set_uint8(v___x_3343_, sizeof(void*)*1, v___x_3342_);
v___x_3344_ = lean_array_get_size(v_log_3330_);
v___x_3345_ = lean_array_push(v_log_3330_, v___x_3343_);
if (v_isShared_3338_ == 0)
{
lean_ctor_set(v___x_3337_, 0, v___x_3345_);
v___x_3347_ = v___x_3337_;
goto v_reusejp_3346_;
}
else
{
lean_object* v_reuseFailAlloc_3349_; 
v_reuseFailAlloc_3349_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3349_, 0, v___x_3345_);
lean_ctor_set(v_reuseFailAlloc_3349_, 1, v_trace_3334_);
lean_ctor_set(v_reuseFailAlloc_3349_, 2, v_buildTime_3335_);
lean_ctor_set_uint8(v_reuseFailAlloc_3349_, sizeof(void*)*3, v_action_3331_);
lean_ctor_set_uint8(v_reuseFailAlloc_3349_, sizeof(void*)*3 + 1, v_wantsRebuild_3332_);
lean_ctor_set_uint8(v_reuseFailAlloc_3349_, sizeof(void*)*3 + 2, v_canceled_3333_);
v___x_3347_ = v_reuseFailAlloc_3349_;
goto v_reusejp_3346_;
}
v_reusejp_3346_:
{
lean_object* v___x_3348_; 
v___x_3348_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3348_, 0, v___x_3344_);
lean_ctor_set(v___x_3348_, 1, v___x_3347_);
return v___x_3348_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___boxed(lean_object* v_what_3370_, lean_object* v_baseName_3371_, lean_object* v_optFacet_3372_, lean_object* v_success_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_, lean_object* v___y_3377_, lean_object* v___y_3378_, lean_object* v___y_3379_, lean_object* v___y_3380_){
_start:
{
uint8_t v_success_boxed_3381_; lean_object* v_res_3382_; 
v_success_boxed_3381_ = lean_unbox(v_success_3373_);
v_res_3382_ = l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0(v_what_3370_, v_baseName_3371_, v_optFacet_3372_, v_success_boxed_3381_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_);
lean_dec_ref(v___y_3378_);
lean_dec_ref(v___y_3377_);
lean_dec(v___y_3376_);
lean_dec(v___y_3375_);
lean_dec_ref(v___y_3374_);
lean_dec_ref(v_what_3370_);
return v_res_3382_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1(lean_object* v___x_3383_, lean_object* v___x_3384_, lean_object* v___f_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_){
_start:
{
lean_object* v___x_3393_; 
lean_inc_ref(v___y_3386_);
lean_inc_ref(v___y_3390_);
lean_inc_ref(v___y_3389_);
lean_inc(v___y_3388_);
lean_inc(v___y_3387_);
v___x_3393_ = lean_apply_7(v___y_3386_, v___x_3383_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_, lean_box(0));
if (lean_ptr_tag(v___x_3393_) == 0)
{
lean_object* v_a_3394_; lean_object* v_a_3395_; lean_object* v___x_3397_; uint8_t v_isShared_3398_; uint8_t v_isSharedCheck_3406_; 
v_a_3394_ = lean_ctor_get(v___x_3393_, 0);
v_a_3395_ = lean_ctor_get(v___x_3393_, 1);
v_isSharedCheck_3406_ = !lean_is_exclusive(v___x_3393_);
if (v_isSharedCheck_3406_ == 0)
{
v___x_3397_ = v___x_3393_;
v_isShared_3398_ = v_isSharedCheck_3406_;
goto v_resetjp_3396_;
}
else
{
lean_inc(v_a_3395_);
lean_inc(v_a_3394_);
lean_dec(v___x_3393_);
v___x_3397_ = lean_box(0);
v_isShared_3398_ = v_isSharedCheck_3406_;
goto v_resetjp_3396_;
}
v_resetjp_3396_:
{
lean_object* v___x_3399_; uint8_t v___x_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; lean_object* v___x_3404_; 
v___x_3399_ = lean_unsigned_to_nat(0u);
v___x_3400_ = 0;
v___x_3401_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_3402_ = l_Lake_Job_mapM___redArg(v___x_3384_, v_a_3394_, v___f_3385_, v___x_3399_, v___x_3400_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___x_3401_);
if (v_isShared_3398_ == 0)
{
lean_ctor_set(v___x_3397_, 0, v___x_3402_);
v___x_3404_ = v___x_3397_;
goto v_reusejp_3403_;
}
else
{
lean_object* v_reuseFailAlloc_3405_; 
v_reuseFailAlloc_3405_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3405_, 0, v___x_3402_);
lean_ctor_set(v_reuseFailAlloc_3405_, 1, v_a_3395_);
v___x_3404_ = v_reuseFailAlloc_3405_;
goto v_reusejp_3403_;
}
v_reusejp_3403_:
{
return v___x_3404_;
}
}
}
else
{
lean_object* v_a_3407_; lean_object* v_a_3408_; lean_object* v___x_3410_; uint8_t v_isShared_3411_; uint8_t v_isSharedCheck_3415_; 
lean_dec_ref(v___y_3386_);
lean_dec_ref(v___f_3385_);
lean_dec(v___x_3384_);
v_a_3407_ = lean_ctor_get(v___x_3393_, 0);
v_a_3408_ = lean_ctor_get(v___x_3393_, 1);
v_isSharedCheck_3415_ = !lean_is_exclusive(v___x_3393_);
if (v_isSharedCheck_3415_ == 0)
{
v___x_3410_ = v___x_3393_;
v_isShared_3411_ = v_isSharedCheck_3415_;
goto v_resetjp_3409_;
}
else
{
lean_inc(v_a_3408_);
lean_inc(v_a_3407_);
lean_dec(v___x_3393_);
v___x_3410_ = lean_box(0);
v_isShared_3411_ = v_isSharedCheck_3415_;
goto v_resetjp_3409_;
}
v_resetjp_3409_:
{
lean_object* v___x_3413_; 
if (v_isShared_3411_ == 0)
{
v___x_3413_ = v___x_3410_;
goto v_reusejp_3412_;
}
else
{
lean_object* v_reuseFailAlloc_3414_; 
v_reuseFailAlloc_3414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3414_, 0, v_a_3407_);
lean_ctor_set(v_reuseFailAlloc_3414_, 1, v_a_3408_);
v___x_3413_ = v_reuseFailAlloc_3414_;
goto v_reusejp_3412_;
}
v_reusejp_3412_:
{
return v___x_3413_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed(lean_object* v___x_3416_, lean_object* v___x_3417_, lean_object* v___f_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_){
_start:
{
lean_object* v_res_3426_; 
v_res_3426_ = l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1(v___x_3416_, v___x_3417_, v___f_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_);
lean_dec_ref(v___y_3423_);
lean_dec_ref(v___y_3422_);
lean_dec(v___y_3421_);
lean_dec(v___y_3420_);
return v_res_3426_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2(lean_object* v_what_3427_, lean_object* v_optFacet_3428_, lean_object* v_facet_3429_, lean_object* v___x_3430_, lean_object* v_pkg_3431_, lean_object* v___y_3432_, lean_object* v___y_3433_, lean_object* v___y_3434_, lean_object* v___y_3435_, lean_object* v___y_3436_, lean_object* v___y_3437_){
_start:
{
lean_object* v_baseName_3439_; lean_object* v_keyName_3440_; lean_object* v___f_3441_; uint8_t v___x_3442_; lean_object* v___x_3443_; lean_object* v___x_3444_; lean_object* v___x_3445_; lean_object* v___x_3446_; lean_object* v___x_3447_; lean_object* v___x_3448_; lean_object* v___x_3449_; lean_object* v___x_3450_; lean_object* v___x_3451_; lean_object* v___f_3452_; uint8_t v___x_3453_; lean_object* v___x_3454_; 
v_baseName_3439_ = lean_ctor_get(v_pkg_3431_, 1);
v_keyName_3440_ = lean_ctor_get(v_pkg_3431_, 2);
lean_inc(v_optFacet_3428_);
lean_inc_n(v_baseName_3439_, 2);
v___f_3441_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_3441_, 0, v_what_3427_);
lean_closure_set(v___f_3441_, 1, v_baseName_3439_);
lean_closure_set(v___f_3441_, 2, v_optFacet_3428_);
v___x_3442_ = 1;
v___x_3443_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3439_, v___x_3442_);
v___x_3444_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3445_ = lean_string_append(v___x_3443_, v___x_3444_);
v___x_3446_ = l_Lake_Name_eraseHead(v_facet_3429_);
v___x_3447_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3446_, v___x_3442_);
v___x_3448_ = lean_string_append(v___x_3445_, v___x_3447_);
lean_dec_ref(v___x_3447_);
lean_inc(v_keyName_3440_);
v___x_3449_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3449_, 0, v_keyName_3440_);
v___x_3450_ = l_Lake_Package_keyword;
v___x_3451_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3451_, 0, v___x_3449_);
lean_ctor_set(v___x_3451_, 1, v___x_3450_);
lean_ctor_set(v___x_3451_, 2, v_pkg_3431_);
lean_ctor_set(v___x_3451_, 3, v_optFacet_3428_);
lean_inc(v___x_3430_);
v___f_3452_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3452_, 0, v___x_3451_);
lean_closure_set(v___f_3452_, 1, v___x_3430_);
lean_closure_set(v___f_3452_, 2, v___f_3441_);
v___x_3453_ = 0;
v___x_3454_ = l_Lake_ensureJob___redArg(v___x_3430_, v___f_3452_, v___y_3432_, v___y_3433_, v___y_3434_, v___y_3435_, v___y_3436_, v___y_3437_);
if (lean_ptr_tag(v___x_3454_) == 0)
{
lean_object* v_a_3455_; lean_object* v_a_3456_; lean_object* v___x_3458_; uint8_t v_isShared_3459_; uint8_t v_isSharedCheck_3479_; 
v_a_3455_ = lean_ctor_get(v___x_3454_, 0);
v_a_3456_ = lean_ctor_get(v___x_3454_, 1);
v_isSharedCheck_3479_ = !lean_is_exclusive(v___x_3454_);
if (v_isSharedCheck_3479_ == 0)
{
v___x_3458_ = v___x_3454_;
v_isShared_3459_ = v_isSharedCheck_3479_;
goto v_resetjp_3457_;
}
else
{
lean_inc(v_a_3456_);
lean_inc(v_a_3455_);
lean_dec(v___x_3454_);
v___x_3458_ = lean_box(0);
v_isShared_3459_ = v_isSharedCheck_3479_;
goto v_resetjp_3457_;
}
v_resetjp_3457_:
{
lean_object* v_task_3460_; lean_object* v_kind_3461_; lean_object* v___x_3463_; uint8_t v_isShared_3464_; uint8_t v_isSharedCheck_3477_; 
v_task_3460_ = lean_ctor_get(v_a_3455_, 0);
v_kind_3461_ = lean_ctor_get(v_a_3455_, 1);
v_isSharedCheck_3477_ = !lean_is_exclusive(v_a_3455_);
if (v_isSharedCheck_3477_ == 0)
{
lean_object* v_unused_3478_; 
v_unused_3478_ = lean_ctor_get(v_a_3455_, 2);
lean_dec(v_unused_3478_);
v___x_3463_ = v_a_3455_;
v_isShared_3464_ = v_isSharedCheck_3477_;
goto v_resetjp_3462_;
}
else
{
lean_inc(v_kind_3461_);
lean_inc(v_task_3460_);
lean_dec(v_a_3455_);
v___x_3463_ = lean_box(0);
v_isShared_3464_ = v_isSharedCheck_3477_;
goto v_resetjp_3462_;
}
v_resetjp_3462_:
{
lean_object* v_registeredJobs_3465_; lean_object* v_job_3467_; 
v_registeredJobs_3465_ = lean_ctor_get(v___y_3436_, 4);
if (v_isShared_3464_ == 0)
{
lean_ctor_set(v___x_3463_, 2, v___x_3448_);
v_job_3467_ = v___x_3463_;
goto v_reusejp_3466_;
}
else
{
lean_object* v_reuseFailAlloc_3476_; 
v_reuseFailAlloc_3476_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3476_, 0, v_task_3460_);
lean_ctor_set(v_reuseFailAlloc_3476_, 1, v_kind_3461_);
lean_ctor_set(v_reuseFailAlloc_3476_, 2, v___x_3448_);
v_job_3467_ = v_reuseFailAlloc_3476_;
goto v_reusejp_3466_;
}
v_reusejp_3466_:
{
lean_object* v___x_3468_; lean_object* v___x_3469_; lean_object* v___x_3470_; lean_object* v___x_3471_; lean_object* v___x_3472_; lean_object* v___x_3474_; 
lean_ctor_set_uint8(v_job_3467_, sizeof(void*)*3, v___x_3453_);
v___x_3468_ = lean_st_ref_take(v_registeredJobs_3465_);
lean_inc_ref(v_job_3467_);
v___x_3469_ = l_Lake_Job_toOpaque___redArg(v_job_3467_);
v___x_3470_ = lean_array_push(v___x_3468_, v___x_3469_);
v___x_3471_ = lean_st_ref_put(v_registeredJobs_3465_, v___x_3470_);
v___x_3472_ = l_Lake_Job_renew___redArg(v_job_3467_);
if (v_isShared_3459_ == 0)
{
lean_ctor_set(v___x_3458_, 0, v___x_3472_);
v___x_3474_ = v___x_3458_;
goto v_reusejp_3473_;
}
else
{
lean_object* v_reuseFailAlloc_3475_; 
v_reuseFailAlloc_3475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3475_, 0, v___x_3472_);
lean_ctor_set(v_reuseFailAlloc_3475_, 1, v_a_3456_);
v___x_3474_ = v_reuseFailAlloc_3475_;
goto v_reusejp_3473_;
}
v_reusejp_3473_:
{
return v___x_3474_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3448_);
return v___x_3454_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed(lean_object* v_what_3480_, lean_object* v_optFacet_3481_, lean_object* v_facet_3482_, lean_object* v___x_3483_, lean_object* v_pkg_3484_, lean_object* v___y_3485_, lean_object* v___y_3486_, lean_object* v___y_3487_, lean_object* v___y_3488_, lean_object* v___y_3489_, lean_object* v___y_3490_, lean_object* v___y_3491_){
_start:
{
lean_object* v_res_3492_; 
v_res_3492_ = l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2(v_what_3480_, v_optFacet_3481_, v_facet_3482_, v___x_3483_, v_pkg_3484_, v___y_3485_, v___y_3486_, v___y_3487_, v___y_3488_, v___y_3489_, v___y_3490_);
lean_dec_ref(v___y_3489_);
lean_dec_ref(v___y_3488_);
lean_dec(v___y_3487_);
lean_dec(v___y_3486_);
return v_res_3492_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg(lean_object* v_facet_3500_, lean_object* v_optFacet_3501_, lean_object* v_what_3502_){
_start:
{
lean_object* v___x_3503_; lean_object* v___f_3504_; lean_object* v___x_3505_; uint8_t v___x_3506_; lean_object* v___x_3507_; lean_object* v___x_3508_; 
v___x_3503_ = l_Lake_instDataKindUnit;
v___f_3504_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed), 12, 4);
lean_closure_set(v___f_3504_, 0, v_what_3502_);
lean_closure_set(v___f_3504_, 1, v_optFacet_3501_);
lean_closure_set(v___f_3504_, 2, v_facet_3500_);
lean_closure_set(v___f_3504_, 3, v___x_3503_);
v___x_3505_ = l_Lake_Package_keyword;
v___x_3506_ = 1;
v___x_3507_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3));
v___x_3508_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3508_, 0, v___x_3505_);
lean_ctor_set(v___x_3508_, 1, v___f_3504_);
lean_ctor_set(v___x_3508_, 2, v___x_3503_);
lean_ctor_set(v___x_3508_, 3, v___x_3507_);
lean_ctor_set_uint8(v___x_3508_, sizeof(void*)*4, v___x_3506_);
lean_ctor_set_uint8(v___x_3508_, sizeof(void*)*4 + 1, v___x_3506_);
return v___x_3508_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig(lean_object* v_facet_3509_, lean_object* v_optFacet_3510_, lean_object* v_what_3511_, lean_object* v_inst_3512_, lean_object* v_inst_3513_){
_start:
{
lean_object* v___x_3514_; lean_object* v___f_3515_; lean_object* v___x_3516_; uint8_t v___x_3517_; lean_object* v___x_3518_; lean_object* v___x_3519_; 
v___x_3514_ = l_Lake_instDataKindUnit;
v___f_3515_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed), 12, 4);
lean_closure_set(v___f_3515_, 0, v_what_3511_);
lean_closure_set(v___f_3515_, 1, v_optFacet_3510_);
lean_closure_set(v___f_3515_, 2, v_facet_3509_);
lean_closure_set(v___f_3515_, 3, v___x_3514_);
v___x_3516_ = l_Lake_Package_keyword;
v___x_3517_ = 1;
v___x_3518_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3));
v___x_3519_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3519_, 0, v___x_3516_);
lean_ctor_set(v___x_3519_, 1, v___f_3515_);
lean_ctor_set(v___x_3519_, 2, v___x_3514_);
lean_ctor_set(v___x_3519_, 3, v___x_3518_);
lean_ctor_set_uint8(v___x_3519_, sizeof(void*)*4, v___x_3517_);
lean_ctor_set_uint8(v___x_3519_, sizeof(void*)*4 + 1, v___x_3517_);
return v___x_3519_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1(lean_object* v_baseName_3521_, lean_object* v___x_3522_, uint8_t v_success_3523_, lean_object* v___y_3524_, lean_object* v___y_3525_, lean_object* v___y_3526_, lean_object* v___y_3527_, lean_object* v___y_3528_, lean_object* v___y_3529_){
_start:
{
lean_object* v_a_3532_; lean_object* v_a_3533_; 
if (v_success_3523_ == 0)
{
lean_object* v_toBuildConfig_3554_; uint8_t v_verbosity_3555_; lean_object* v___x_3556_; lean_object* v___x_3557_; lean_object* v___x_3558_; uint8_t v___x_3559_; 
v_toBuildConfig_3554_ = lean_ctor_get(v___y_3528_, 0);
v_verbosity_3555_ = lean_ctor_get_uint8(v_toBuildConfig_3554_, sizeof(void*)*6 + 4);
v___x_3556_ = lean_box(v_verbosity_3555_);
v___x_3557_ = lean_obj_tag_nat(v___x_3556_);
lean_dec(v___x_3556_);
v___x_3558_ = lean_unsigned_to_nat(2u);
v___x_3559_ = lean_nat_dec_eq(v___x_3557_, v___x_3558_);
if (v___x_3559_ == 0)
{
lean_object* v___x_3560_; 
lean_dec(v___x_3522_);
lean_dec(v_baseName_3521_);
v___x_3560_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3532_ = v___x_3560_;
v_a_3533_ = v___y_3529_;
goto v___jp_3531_;
}
else
{
lean_object* v___x_3561_; lean_object* v___x_3562_; lean_object* v___x_3563_; lean_object* v___x_3564_; lean_object* v___x_3565_; lean_object* v___x_3566_; lean_object* v___x_3567_; lean_object* v___x_3568_; lean_object* v___x_3569_; lean_object* v___x_3570_; 
v___x_3561_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3562_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3521_, v___x_3559_);
v___x_3563_ = lean_string_append(v___x_3561_, v___x_3562_);
lean_dec_ref(v___x_3562_);
v___x_3564_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3565_ = lean_string_append(v___x_3563_, v___x_3564_);
v___x_3566_ = l_Lake_Name_eraseHead(v___x_3522_);
v___x_3567_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3566_, v___x_3559_);
v___x_3568_ = lean_string_append(v___x_3565_, v___x_3567_);
lean_dec_ref(v___x_3567_);
v___x_3569_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3570_ = lean_string_append(v___x_3568_, v___x_3569_);
v_a_3532_ = v___x_3570_;
v_a_3533_ = v___y_3529_;
goto v___jp_3531_;
}
}
else
{
lean_object* v___x_3571_; lean_object* v___x_3572_; 
lean_dec(v___x_3522_);
lean_dec(v_baseName_3521_);
v___x_3571_ = lean_box(0);
v___x_3572_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3572_, 0, v___x_3571_);
lean_ctor_set(v___x_3572_, 1, v___y_3529_);
return v___x_3572_;
}
v___jp_3531_:
{
lean_object* v_log_3534_; uint8_t v_action_3535_; uint8_t v_wantsRebuild_3536_; uint8_t v_canceled_3537_; lean_object* v_trace_3538_; lean_object* v_buildTime_3539_; lean_object* v___x_3541_; uint8_t v_isShared_3542_; uint8_t v_isSharedCheck_3553_; 
v_log_3534_ = lean_ctor_get(v_a_3533_, 0);
v_action_3535_ = lean_ctor_get_uint8(v_a_3533_, sizeof(void*)*3);
v_wantsRebuild_3536_ = lean_ctor_get_uint8(v_a_3533_, sizeof(void*)*3 + 1);
v_canceled_3537_ = lean_ctor_get_uint8(v_a_3533_, sizeof(void*)*3 + 2);
v_trace_3538_ = lean_ctor_get(v_a_3533_, 1);
v_buildTime_3539_ = lean_ctor_get(v_a_3533_, 2);
v_isSharedCheck_3553_ = !lean_is_exclusive(v_a_3533_);
if (v_isSharedCheck_3553_ == 0)
{
v___x_3541_ = v_a_3533_;
v_isShared_3542_ = v_isSharedCheck_3553_;
goto v_resetjp_3540_;
}
else
{
lean_inc(v_buildTime_3539_);
lean_inc(v_trace_3538_);
lean_inc(v_log_3534_);
lean_dec(v_a_3533_);
v___x_3541_ = lean_box(0);
v_isShared_3542_ = v_isSharedCheck_3553_;
goto v_resetjp_3540_;
}
v_resetjp_3540_:
{
lean_object* v___x_3543_; lean_object* v___x_3544_; uint8_t v___x_3545_; lean_object* v___x_3546_; lean_object* v___x_3547_; lean_object* v___x_3548_; lean_object* v___x_3550_; 
v___x_3543_ = ((lean_object*)(l_Lake_Package_buildCacheFacetConfig___lam__1___closed__0));
v___x_3544_ = lean_string_append(v___x_3543_, v_a_3532_);
lean_dec_ref(v_a_3532_);
v___x_3545_ = 3;
v___x_3546_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3546_, 0, v___x_3544_);
lean_ctor_set_uint8(v___x_3546_, sizeof(void*)*1, v___x_3545_);
v___x_3547_ = lean_array_get_size(v_log_3534_);
v___x_3548_ = lean_array_push(v_log_3534_, v___x_3546_);
if (v_isShared_3542_ == 0)
{
lean_ctor_set(v___x_3541_, 0, v___x_3548_);
v___x_3550_ = v___x_3541_;
goto v_reusejp_3549_;
}
else
{
lean_object* v_reuseFailAlloc_3552_; 
v_reuseFailAlloc_3552_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3552_, 0, v___x_3548_);
lean_ctor_set(v_reuseFailAlloc_3552_, 1, v_trace_3538_);
lean_ctor_set(v_reuseFailAlloc_3552_, 2, v_buildTime_3539_);
lean_ctor_set_uint8(v_reuseFailAlloc_3552_, sizeof(void*)*3, v_action_3535_);
lean_ctor_set_uint8(v_reuseFailAlloc_3552_, sizeof(void*)*3 + 1, v_wantsRebuild_3536_);
lean_ctor_set_uint8(v_reuseFailAlloc_3552_, sizeof(void*)*3 + 2, v_canceled_3537_);
v___x_3550_ = v_reuseFailAlloc_3552_;
goto v_reusejp_3549_;
}
v_reusejp_3549_:
{
lean_object* v___x_3551_; 
v___x_3551_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3551_, 0, v___x_3547_);
lean_ctor_set(v___x_3551_, 1, v___x_3550_);
return v___x_3551_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1___boxed(lean_object* v_baseName_3573_, lean_object* v___x_3574_, lean_object* v_success_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_){
_start:
{
uint8_t v_success_boxed_3583_; lean_object* v_res_3584_; 
v_success_boxed_3583_ = lean_unbox(v_success_3575_);
v_res_3584_ = l_Lake_Package_buildCacheFacetConfig___lam__1(v_baseName_3573_, v___x_3574_, v_success_boxed_3583_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_, v___y_3581_);
lean_dec_ref(v___y_3580_);
lean_dec_ref(v___y_3579_);
lean_dec(v___y_3578_);
lean_dec(v___y_3577_);
lean_dec_ref(v___y_3576_);
return v_res_3584_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__2(lean_object* v___x_3585_, lean_object* v___x_3586_, lean_object* v___x_3587_, lean_object* v_pkg_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
lean_object* v_baseName_3596_; lean_object* v_keyName_3597_; lean_object* v___f_3598_; uint8_t v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; lean_object* v___x_3603_; lean_object* v___x_3604_; lean_object* v___x_3605_; lean_object* v___x_3606_; lean_object* v___x_3607_; lean_object* v___x_3608_; lean_object* v___f_3609_; uint8_t v___x_3610_; lean_object* v___x_3611_; 
v_baseName_3596_ = lean_ctor_get(v_pkg_3588_, 1);
v_keyName_3597_ = lean_ctor_get(v_pkg_3588_, 2);
lean_inc(v___x_3585_);
lean_inc_n(v_baseName_3596_, 2);
v___f_3598_ = lean_alloc_closure((void*)(l_Lake_Package_buildCacheFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_3598_, 0, v_baseName_3596_);
lean_closure_set(v___f_3598_, 1, v___x_3585_);
v___x_3599_ = 1;
v___x_3600_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3596_, v___x_3599_);
v___x_3601_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3602_ = lean_string_append(v___x_3600_, v___x_3601_);
v___x_3603_ = l_Lake_Name_eraseHead(v___x_3586_);
v___x_3604_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3603_, v___x_3599_);
v___x_3605_ = lean_string_append(v___x_3602_, v___x_3604_);
lean_dec_ref(v___x_3604_);
lean_inc(v_keyName_3597_);
v___x_3606_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3606_, 0, v_keyName_3597_);
v___x_3607_ = l_Lake_Package_keyword;
v___x_3608_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3608_, 0, v___x_3606_);
lean_ctor_set(v___x_3608_, 1, v___x_3607_);
lean_ctor_set(v___x_3608_, 2, v_pkg_3588_);
lean_ctor_set(v___x_3608_, 3, v___x_3585_);
lean_inc(v___x_3587_);
v___f_3609_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3609_, 0, v___x_3608_);
lean_closure_set(v___f_3609_, 1, v___x_3587_);
lean_closure_set(v___f_3609_, 2, v___f_3598_);
v___x_3610_ = 0;
v___x_3611_ = l_Lake_ensureJob___redArg(v___x_3587_, v___f_3609_, v___y_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
if (lean_ptr_tag(v___x_3611_) == 0)
{
lean_object* v_a_3612_; lean_object* v_a_3613_; lean_object* v___x_3615_; uint8_t v_isShared_3616_; uint8_t v_isSharedCheck_3636_; 
v_a_3612_ = lean_ctor_get(v___x_3611_, 0);
v_a_3613_ = lean_ctor_get(v___x_3611_, 1);
v_isSharedCheck_3636_ = !lean_is_exclusive(v___x_3611_);
if (v_isSharedCheck_3636_ == 0)
{
v___x_3615_ = v___x_3611_;
v_isShared_3616_ = v_isSharedCheck_3636_;
goto v_resetjp_3614_;
}
else
{
lean_inc(v_a_3613_);
lean_inc(v_a_3612_);
lean_dec(v___x_3611_);
v___x_3615_ = lean_box(0);
v_isShared_3616_ = v_isSharedCheck_3636_;
goto v_resetjp_3614_;
}
v_resetjp_3614_:
{
lean_object* v_task_3617_; lean_object* v_kind_3618_; lean_object* v___x_3620_; uint8_t v_isShared_3621_; uint8_t v_isSharedCheck_3634_; 
v_task_3617_ = lean_ctor_get(v_a_3612_, 0);
v_kind_3618_ = lean_ctor_get(v_a_3612_, 1);
v_isSharedCheck_3634_ = !lean_is_exclusive(v_a_3612_);
if (v_isSharedCheck_3634_ == 0)
{
lean_object* v_unused_3635_; 
v_unused_3635_ = lean_ctor_get(v_a_3612_, 2);
lean_dec(v_unused_3635_);
v___x_3620_ = v_a_3612_;
v_isShared_3621_ = v_isSharedCheck_3634_;
goto v_resetjp_3619_;
}
else
{
lean_inc(v_kind_3618_);
lean_inc(v_task_3617_);
lean_dec(v_a_3612_);
v___x_3620_ = lean_box(0);
v_isShared_3621_ = v_isSharedCheck_3634_;
goto v_resetjp_3619_;
}
v_resetjp_3619_:
{
lean_object* v_registeredJobs_3622_; lean_object* v_job_3624_; 
v_registeredJobs_3622_ = lean_ctor_get(v___y_3593_, 4);
if (v_isShared_3621_ == 0)
{
lean_ctor_set(v___x_3620_, 2, v___x_3605_);
v_job_3624_ = v___x_3620_;
goto v_reusejp_3623_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v_task_3617_);
lean_ctor_set(v_reuseFailAlloc_3633_, 1, v_kind_3618_);
lean_ctor_set(v_reuseFailAlloc_3633_, 2, v___x_3605_);
v_job_3624_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3623_;
}
v_reusejp_3623_:
{
lean_object* v___x_3625_; lean_object* v___x_3626_; lean_object* v___x_3627_; lean_object* v___x_3628_; lean_object* v___x_3629_; lean_object* v___x_3631_; 
lean_ctor_set_uint8(v_job_3624_, sizeof(void*)*3, v___x_3610_);
v___x_3625_ = lean_st_ref_take(v_registeredJobs_3622_);
lean_inc_ref(v_job_3624_);
v___x_3626_ = l_Lake_Job_toOpaque___redArg(v_job_3624_);
v___x_3627_ = lean_array_push(v___x_3625_, v___x_3626_);
v___x_3628_ = lean_st_ref_put(v_registeredJobs_3622_, v___x_3627_);
v___x_3629_ = l_Lake_Job_renew___redArg(v_job_3624_);
if (v_isShared_3616_ == 0)
{
lean_ctor_set(v___x_3615_, 0, v___x_3629_);
v___x_3631_ = v___x_3615_;
goto v_reusejp_3630_;
}
else
{
lean_object* v_reuseFailAlloc_3632_; 
v_reuseFailAlloc_3632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3632_, 0, v___x_3629_);
lean_ctor_set(v_reuseFailAlloc_3632_, 1, v_a_3613_);
v___x_3631_ = v_reuseFailAlloc_3632_;
goto v_reusejp_3630_;
}
v_reusejp_3630_:
{
return v___x_3631_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3605_);
return v___x_3611_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__2___boxed(lean_object* v___x_3637_, lean_object* v___x_3638_, lean_object* v___x_3639_, lean_object* v_pkg_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_){
_start:
{
lean_object* v_res_3648_; 
v_res_3648_ = l_Lake_Package_buildCacheFacetConfig___lam__2(v___x_3637_, v___x_3638_, v___x_3639_, v_pkg_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_);
lean_dec_ref(v___y_3645_);
lean_dec_ref(v___y_3644_);
lean_dec(v___y_3643_);
lean_dec(v___y_3642_);
return v_res_3648_;
}
}
static lean_object* _init_l_Lake_Package_buildCacheFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_3649_; lean_object* v___x_3650_; lean_object* v___x_3651_; lean_object* v___f_3652_; 
v___x_3649_ = l_Lake_instDataKindUnit;
v___x_3650_ = l_Lake_Package_buildCacheFacet;
v___x_3651_ = l_Lake_Package_optBuildCacheFacet;
v___f_3652_ = lean_alloc_closure((void*)(l_Lake_Package_buildCacheFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_3652_, 0, v___x_3651_);
lean_closure_set(v___f_3652_, 1, v___x_3650_);
lean_closure_set(v___f_3652_, 2, v___x_3649_);
return v___f_3652_;
}
}
static lean_object* _init_l_Lake_Package_buildCacheFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3653_; uint8_t v___x_3654_; lean_object* v___x_3655_; lean_object* v___f_3656_; lean_object* v___x_3657_; lean_object* v___x_3658_; 
v___f_3653_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_3654_ = 1;
v___x_3655_ = l_Lake_instDataKindUnit;
v___f_3656_ = lean_obj_once(&l_Lake_Package_buildCacheFacetConfig___closed__0, &l_Lake_Package_buildCacheFacetConfig___closed__0_once, _init_l_Lake_Package_buildCacheFacetConfig___closed__0);
v___x_3657_ = l_Lake_Package_keyword;
v___x_3658_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3658_, 0, v___x_3657_);
lean_ctor_set(v___x_3658_, 1, v___f_3656_);
lean_ctor_set(v___x_3658_, 2, v___x_3655_);
lean_ctor_set(v___x_3658_, 3, v___f_3653_);
lean_ctor_set_uint8(v___x_3658_, sizeof(void*)*4, v___x_3654_);
lean_ctor_set_uint8(v___x_3658_, sizeof(void*)*4 + 1, v___x_3654_);
return v___x_3658_;
}
}
static lean_object* _init_l_Lake_Package_buildCacheFacetConfig(void){
_start:
{
lean_object* v___x_3659_; 
v___x_3659_ = lean_obj_once(&l_Lake_Package_buildCacheFacetConfig___closed__1, &l_Lake_Package_buildCacheFacetConfig___closed__1_once, _init_l_Lake_Package_buildCacheFacetConfig___closed__1);
return v___x_3659_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1(lean_object* v_baseName_3661_, lean_object* v___x_3662_, uint8_t v_success_3663_, lean_object* v___y_3664_, lean_object* v___y_3665_, lean_object* v___y_3666_, lean_object* v___y_3667_, lean_object* v___y_3668_, lean_object* v___y_3669_){
_start:
{
lean_object* v_a_3672_; lean_object* v_a_3673_; 
if (v_success_3663_ == 0)
{
lean_object* v_toBuildConfig_3694_; uint8_t v_verbosity_3695_; lean_object* v___x_3696_; lean_object* v___x_3697_; lean_object* v___x_3698_; uint8_t v___x_3699_; 
v_toBuildConfig_3694_ = lean_ctor_get(v___y_3668_, 0);
v_verbosity_3695_ = lean_ctor_get_uint8(v_toBuildConfig_3694_, sizeof(void*)*6 + 4);
v___x_3696_ = lean_box(v_verbosity_3695_);
v___x_3697_ = lean_obj_tag_nat(v___x_3696_);
lean_dec(v___x_3696_);
v___x_3698_ = lean_unsigned_to_nat(2u);
v___x_3699_ = lean_nat_dec_eq(v___x_3697_, v___x_3698_);
if (v___x_3699_ == 0)
{
lean_object* v___x_3700_; 
lean_dec(v___x_3662_);
lean_dec(v_baseName_3661_);
v___x_3700_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3672_ = v___x_3700_;
v_a_3673_ = v___y_3669_;
goto v___jp_3671_;
}
else
{
lean_object* v___x_3701_; lean_object* v___x_3702_; lean_object* v___x_3703_; lean_object* v___x_3704_; lean_object* v___x_3705_; lean_object* v___x_3706_; lean_object* v___x_3707_; lean_object* v___x_3708_; lean_object* v___x_3709_; lean_object* v___x_3710_; 
v___x_3701_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3702_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3661_, v___x_3699_);
v___x_3703_ = lean_string_append(v___x_3701_, v___x_3702_);
lean_dec_ref(v___x_3702_);
v___x_3704_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3705_ = lean_string_append(v___x_3703_, v___x_3704_);
v___x_3706_ = l_Lake_Name_eraseHead(v___x_3662_);
v___x_3707_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3706_, v___x_3699_);
v___x_3708_ = lean_string_append(v___x_3705_, v___x_3707_);
lean_dec_ref(v___x_3707_);
v___x_3709_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3710_ = lean_string_append(v___x_3708_, v___x_3709_);
v_a_3672_ = v___x_3710_;
v_a_3673_ = v___y_3669_;
goto v___jp_3671_;
}
}
else
{
lean_object* v___x_3711_; lean_object* v___x_3712_; 
lean_dec(v___x_3662_);
lean_dec(v_baseName_3661_);
v___x_3711_ = lean_box(0);
v___x_3712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3712_, 0, v___x_3711_);
lean_ctor_set(v___x_3712_, 1, v___y_3669_);
return v___x_3712_;
}
v___jp_3671_:
{
lean_object* v_log_3674_; uint8_t v_action_3675_; uint8_t v_wantsRebuild_3676_; uint8_t v_canceled_3677_; lean_object* v_trace_3678_; lean_object* v_buildTime_3679_; lean_object* v___x_3681_; uint8_t v_isShared_3682_; uint8_t v_isSharedCheck_3693_; 
v_log_3674_ = lean_ctor_get(v_a_3673_, 0);
v_action_3675_ = lean_ctor_get_uint8(v_a_3673_, sizeof(void*)*3);
v_wantsRebuild_3676_ = lean_ctor_get_uint8(v_a_3673_, sizeof(void*)*3 + 1);
v_canceled_3677_ = lean_ctor_get_uint8(v_a_3673_, sizeof(void*)*3 + 2);
v_trace_3678_ = lean_ctor_get(v_a_3673_, 1);
v_buildTime_3679_ = lean_ctor_get(v_a_3673_, 2);
v_isSharedCheck_3693_ = !lean_is_exclusive(v_a_3673_);
if (v_isSharedCheck_3693_ == 0)
{
v___x_3681_ = v_a_3673_;
v_isShared_3682_ = v_isSharedCheck_3693_;
goto v_resetjp_3680_;
}
else
{
lean_inc(v_buildTime_3679_);
lean_inc(v_trace_3678_);
lean_inc(v_log_3674_);
lean_dec(v_a_3673_);
v___x_3681_ = lean_box(0);
v_isShared_3682_ = v_isSharedCheck_3693_;
goto v_resetjp_3680_;
}
v_resetjp_3680_:
{
lean_object* v___x_3683_; lean_object* v___x_3684_; uint8_t v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; lean_object* v___x_3688_; lean_object* v___x_3690_; 
v___x_3683_ = ((lean_object*)(l_Lake_Package_artifactCacheFacetConfig___lam__1___closed__0));
v___x_3684_ = lean_string_append(v___x_3683_, v_a_3672_);
lean_dec_ref(v_a_3672_);
v___x_3685_ = 3;
v___x_3686_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3686_, 0, v___x_3684_);
lean_ctor_set_uint8(v___x_3686_, sizeof(void*)*1, v___x_3685_);
v___x_3687_ = lean_array_get_size(v_log_3674_);
v___x_3688_ = lean_array_push(v_log_3674_, v___x_3686_);
if (v_isShared_3682_ == 0)
{
lean_ctor_set(v___x_3681_, 0, v___x_3688_);
v___x_3690_ = v___x_3681_;
goto v_reusejp_3689_;
}
else
{
lean_object* v_reuseFailAlloc_3692_; 
v_reuseFailAlloc_3692_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3692_, 0, v___x_3688_);
lean_ctor_set(v_reuseFailAlloc_3692_, 1, v_trace_3678_);
lean_ctor_set(v_reuseFailAlloc_3692_, 2, v_buildTime_3679_);
lean_ctor_set_uint8(v_reuseFailAlloc_3692_, sizeof(void*)*3, v_action_3675_);
lean_ctor_set_uint8(v_reuseFailAlloc_3692_, sizeof(void*)*3 + 1, v_wantsRebuild_3676_);
lean_ctor_set_uint8(v_reuseFailAlloc_3692_, sizeof(void*)*3 + 2, v_canceled_3677_);
v___x_3690_ = v_reuseFailAlloc_3692_;
goto v_reusejp_3689_;
}
v_reusejp_3689_:
{
lean_object* v___x_3691_; 
v___x_3691_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3691_, 0, v___x_3687_);
lean_ctor_set(v___x_3691_, 1, v___x_3690_);
return v___x_3691_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1___boxed(lean_object* v_baseName_3713_, lean_object* v___x_3714_, lean_object* v_success_3715_, lean_object* v___y_3716_, lean_object* v___y_3717_, lean_object* v___y_3718_, lean_object* v___y_3719_, lean_object* v___y_3720_, lean_object* v___y_3721_, lean_object* v___y_3722_){
_start:
{
uint8_t v_success_boxed_3723_; lean_object* v_res_3724_; 
v_success_boxed_3723_ = lean_unbox(v_success_3715_);
v_res_3724_ = l_Lake_Package_artifactCacheFacetConfig___lam__1(v_baseName_3713_, v___x_3714_, v_success_boxed_3723_, v___y_3716_, v___y_3717_, v___y_3718_, v___y_3719_, v___y_3720_, v___y_3721_);
lean_dec_ref(v___y_3720_);
lean_dec_ref(v___y_3719_);
lean_dec(v___y_3718_);
lean_dec(v___y_3717_);
lean_dec_ref(v___y_3716_);
return v_res_3724_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__2(lean_object* v___x_3725_, lean_object* v___x_3726_, lean_object* v___x_3727_, lean_object* v_pkg_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_, lean_object* v___y_3734_){
_start:
{
lean_object* v_baseName_3736_; lean_object* v_keyName_3737_; lean_object* v___f_3738_; uint8_t v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; lean_object* v___x_3743_; lean_object* v___x_3744_; lean_object* v___x_3745_; lean_object* v___x_3746_; lean_object* v___x_3747_; lean_object* v___x_3748_; lean_object* v___f_3749_; uint8_t v___x_3750_; lean_object* v___x_3751_; 
v_baseName_3736_ = lean_ctor_get(v_pkg_3728_, 1);
v_keyName_3737_ = lean_ctor_get(v_pkg_3728_, 2);
lean_inc(v___x_3725_);
lean_inc_n(v_baseName_3736_, 2);
v___f_3738_ = lean_alloc_closure((void*)(l_Lake_Package_artifactCacheFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_3738_, 0, v_baseName_3736_);
lean_closure_set(v___f_3738_, 1, v___x_3725_);
v___x_3739_ = 1;
v___x_3740_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3736_, v___x_3739_);
v___x_3741_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3742_ = lean_string_append(v___x_3740_, v___x_3741_);
v___x_3743_ = l_Lake_Name_eraseHead(v___x_3726_);
v___x_3744_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3743_, v___x_3739_);
v___x_3745_ = lean_string_append(v___x_3742_, v___x_3744_);
lean_dec_ref(v___x_3744_);
lean_inc(v_keyName_3737_);
v___x_3746_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3746_, 0, v_keyName_3737_);
v___x_3747_ = l_Lake_Package_keyword;
v___x_3748_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3748_, 0, v___x_3746_);
lean_ctor_set(v___x_3748_, 1, v___x_3747_);
lean_ctor_set(v___x_3748_, 2, v_pkg_3728_);
lean_ctor_set(v___x_3748_, 3, v___x_3725_);
lean_inc(v___x_3727_);
v___f_3749_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3749_, 0, v___x_3748_);
lean_closure_set(v___f_3749_, 1, v___x_3727_);
lean_closure_set(v___f_3749_, 2, v___f_3738_);
v___x_3750_ = 0;
v___x_3751_ = l_Lake_ensureJob___redArg(v___x_3727_, v___f_3749_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_);
if (lean_ptr_tag(v___x_3751_) == 0)
{
lean_object* v_a_3752_; lean_object* v_a_3753_; lean_object* v___x_3755_; uint8_t v_isShared_3756_; uint8_t v_isSharedCheck_3776_; 
v_a_3752_ = lean_ctor_get(v___x_3751_, 0);
v_a_3753_ = lean_ctor_get(v___x_3751_, 1);
v_isSharedCheck_3776_ = !lean_is_exclusive(v___x_3751_);
if (v_isSharedCheck_3776_ == 0)
{
v___x_3755_ = v___x_3751_;
v_isShared_3756_ = v_isSharedCheck_3776_;
goto v_resetjp_3754_;
}
else
{
lean_inc(v_a_3753_);
lean_inc(v_a_3752_);
lean_dec(v___x_3751_);
v___x_3755_ = lean_box(0);
v_isShared_3756_ = v_isSharedCheck_3776_;
goto v_resetjp_3754_;
}
v_resetjp_3754_:
{
lean_object* v_task_3757_; lean_object* v_kind_3758_; lean_object* v___x_3760_; uint8_t v_isShared_3761_; uint8_t v_isSharedCheck_3774_; 
v_task_3757_ = lean_ctor_get(v_a_3752_, 0);
v_kind_3758_ = lean_ctor_get(v_a_3752_, 1);
v_isSharedCheck_3774_ = !lean_is_exclusive(v_a_3752_);
if (v_isSharedCheck_3774_ == 0)
{
lean_object* v_unused_3775_; 
v_unused_3775_ = lean_ctor_get(v_a_3752_, 2);
lean_dec(v_unused_3775_);
v___x_3760_ = v_a_3752_;
v_isShared_3761_ = v_isSharedCheck_3774_;
goto v_resetjp_3759_;
}
else
{
lean_inc(v_kind_3758_);
lean_inc(v_task_3757_);
lean_dec(v_a_3752_);
v___x_3760_ = lean_box(0);
v_isShared_3761_ = v_isSharedCheck_3774_;
goto v_resetjp_3759_;
}
v_resetjp_3759_:
{
lean_object* v_registeredJobs_3762_; lean_object* v_job_3764_; 
v_registeredJobs_3762_ = lean_ctor_get(v___y_3733_, 4);
if (v_isShared_3761_ == 0)
{
lean_ctor_set(v___x_3760_, 2, v___x_3745_);
v_job_3764_ = v___x_3760_;
goto v_reusejp_3763_;
}
else
{
lean_object* v_reuseFailAlloc_3773_; 
v_reuseFailAlloc_3773_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3773_, 0, v_task_3757_);
lean_ctor_set(v_reuseFailAlloc_3773_, 1, v_kind_3758_);
lean_ctor_set(v_reuseFailAlloc_3773_, 2, v___x_3745_);
v_job_3764_ = v_reuseFailAlloc_3773_;
goto v_reusejp_3763_;
}
v_reusejp_3763_:
{
lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; lean_object* v___x_3771_; 
lean_ctor_set_uint8(v_job_3764_, sizeof(void*)*3, v___x_3750_);
v___x_3765_ = lean_st_ref_take(v_registeredJobs_3762_);
lean_inc_ref(v_job_3764_);
v___x_3766_ = l_Lake_Job_toOpaque___redArg(v_job_3764_);
v___x_3767_ = lean_array_push(v___x_3765_, v___x_3766_);
v___x_3768_ = lean_st_ref_put(v_registeredJobs_3762_, v___x_3767_);
v___x_3769_ = l_Lake_Job_renew___redArg(v_job_3764_);
if (v_isShared_3756_ == 0)
{
lean_ctor_set(v___x_3755_, 0, v___x_3769_);
v___x_3771_ = v___x_3755_;
goto v_reusejp_3770_;
}
else
{
lean_object* v_reuseFailAlloc_3772_; 
v_reuseFailAlloc_3772_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3772_, 0, v___x_3769_);
lean_ctor_set(v_reuseFailAlloc_3772_, 1, v_a_3753_);
v___x_3771_ = v_reuseFailAlloc_3772_;
goto v_reusejp_3770_;
}
v_reusejp_3770_:
{
return v___x_3771_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3745_);
return v___x_3751_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__2___boxed(lean_object* v___x_3777_, lean_object* v___x_3778_, lean_object* v___x_3779_, lean_object* v_pkg_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_){
_start:
{
lean_object* v_res_3788_; 
v_res_3788_ = l_Lake_Package_artifactCacheFacetConfig___lam__2(v___x_3777_, v___x_3778_, v___x_3779_, v_pkg_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_, v___y_3786_);
lean_dec_ref(v___y_3785_);
lean_dec_ref(v___y_3784_);
lean_dec(v___y_3783_);
lean_dec(v___y_3782_);
return v_res_3788_;
}
}
static lean_object* _init_l_Lake_Package_artifactCacheFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_3789_; lean_object* v___x_3790_; lean_object* v___x_3791_; lean_object* v___f_3792_; 
v___x_3789_ = l_Lake_instDataKindUnit;
v___x_3790_ = l_Lake_Package_artifactCacheFacet;
v___x_3791_ = l_Lake_Package_optArtifactCacheFacet;
v___f_3792_ = lean_alloc_closure((void*)(l_Lake_Package_artifactCacheFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_3792_, 0, v___x_3791_);
lean_closure_set(v___f_3792_, 1, v___x_3790_);
lean_closure_set(v___f_3792_, 2, v___x_3789_);
return v___f_3792_;
}
}
static lean_object* _init_l_Lake_Package_artifactCacheFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3793_; uint8_t v___x_3794_; lean_object* v___x_3795_; lean_object* v___f_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; 
v___f_3793_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_3794_ = 1;
v___x_3795_ = l_Lake_instDataKindUnit;
v___f_3796_ = lean_obj_once(&l_Lake_Package_artifactCacheFacetConfig___closed__0, &l_Lake_Package_artifactCacheFacetConfig___closed__0_once, _init_l_Lake_Package_artifactCacheFacetConfig___closed__0);
v___x_3797_ = l_Lake_Package_keyword;
v___x_3798_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3798_, 0, v___x_3797_);
lean_ctor_set(v___x_3798_, 1, v___f_3796_);
lean_ctor_set(v___x_3798_, 2, v___x_3795_);
lean_ctor_set(v___x_3798_, 3, v___f_3793_);
lean_ctor_set_uint8(v___x_3798_, sizeof(void*)*4, v___x_3794_);
lean_ctor_set_uint8(v___x_3798_, sizeof(void*)*4 + 1, v___x_3794_);
return v___x_3798_;
}
}
static lean_object* _init_l_Lake_Package_artifactCacheFacetConfig(void){
_start:
{
lean_object* v___x_3799_; 
v___x_3799_ = lean_obj_once(&l_Lake_Package_artifactCacheFacetConfig___closed__1, &l_Lake_Package_artifactCacheFacetConfig___closed__1_once, _init_l_Lake_Package_artifactCacheFacetConfig___closed__1);
return v___x_3799_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0(lean_object* v_pkg_3801_, lean_object* v_dir_3802_, lean_object* v___x_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_, lean_object* v___y_3806_, lean_object* v___y_3807_, lean_object* v___y_3808_, lean_object* v___y_3809_){
_start:
{
uint8_t v_r_3812_; lean_object* v___y_3813_; lean_object* v_a_3817_; lean_object* v___x_3834_; 
lean_inc_ref(v_pkg_3801_);
v___x_3834_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(v_pkg_3801_, v___y_3808_, v___y_3809_);
if (lean_ptr_tag(v___x_3834_) == 0)
{
lean_object* v_a_3835_; lean_object* v_a_3836_; lean_object* v___x_3837_; lean_object* v___x_3838_; lean_object* v___x_3839_; lean_object* v___x_3840_; lean_object* v___x_3841_; 
v_a_3835_ = lean_ctor_get(v___x_3834_, 0);
lean_inc(v_a_3835_);
v_a_3836_ = lean_ctor_get(v___x_3834_, 1);
lean_inc(v_a_3836_);
lean_dec_ref_known(v___x_3834_, 2);
v___x_3837_ = l_Lake_defaultLakeDir;
v___x_3838_ = l_Lake_joinRelative(v_dir_3802_, v___x_3837_);
v___x_3839_ = ((lean_object*)(l_Lake_Package_optBarrelFacetConfig___lam__0___closed__0));
v___x_3840_ = l_Lake_joinRelative(v___x_3838_, v___x_3839_);
v___x_3841_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_pkg_3801_, v_a_3835_, v___x_3840_, v___x_3803_, v___y_3804_, v___y_3805_, v___y_3806_, v___y_3807_, v___y_3808_, v_a_3836_);
if (lean_ptr_tag(v___x_3841_) == 0)
{
lean_object* v_a_3842_; uint8_t v___x_3843_; 
v_a_3842_ = lean_ctor_get(v___x_3841_, 1);
lean_inc(v_a_3842_);
lean_dec_ref_known(v___x_3841_, 2);
v___x_3843_ = 1;
v_r_3812_ = v___x_3843_;
v___y_3813_ = v_a_3842_;
goto v___jp_3811_;
}
else
{
lean_object* v_a_3844_; 
v_a_3844_ = lean_ctor_get(v___x_3841_, 1);
lean_inc(v_a_3844_);
lean_dec_ref_known(v___x_3841_, 2);
v_a_3817_ = v_a_3844_;
goto v___jp_3816_;
}
}
else
{
lean_object* v_a_3845_; 
lean_dec_ref(v_dir_3802_);
lean_dec_ref(v_pkg_3801_);
v_a_3845_ = lean_ctor_get(v___x_3834_, 1);
lean_inc(v_a_3845_);
lean_dec_ref_known(v___x_3834_, 2);
v_a_3817_ = v_a_3845_;
goto v___jp_3816_;
}
v___jp_3811_:
{
lean_object* v___x_3814_; lean_object* v___x_3815_; 
v___x_3814_ = lean_box(v_r_3812_);
v___x_3815_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3814_);
lean_ctor_set(v___x_3815_, 1, v___y_3813_);
return v___x_3815_;
}
v___jp_3816_:
{
lean_object* v_log_3818_; uint8_t v_action_3819_; uint8_t v_wantsRebuild_3820_; uint8_t v_canceled_3821_; lean_object* v_trace_3822_; lean_object* v_buildTime_3823_; lean_object* v___x_3825_; uint8_t v_isShared_3826_; uint8_t v_isSharedCheck_3833_; 
v_log_3818_ = lean_ctor_get(v_a_3817_, 0);
v_action_3819_ = lean_ctor_get_uint8(v_a_3817_, sizeof(void*)*3);
v_wantsRebuild_3820_ = lean_ctor_get_uint8(v_a_3817_, sizeof(void*)*3 + 1);
v_canceled_3821_ = lean_ctor_get_uint8(v_a_3817_, sizeof(void*)*3 + 2);
v_trace_3822_ = lean_ctor_get(v_a_3817_, 1);
v_buildTime_3823_ = lean_ctor_get(v_a_3817_, 2);
v_isSharedCheck_3833_ = !lean_is_exclusive(v_a_3817_);
if (v_isSharedCheck_3833_ == 0)
{
v___x_3825_ = v_a_3817_;
v_isShared_3826_ = v_isSharedCheck_3833_;
goto v_resetjp_3824_;
}
else
{
lean_inc(v_buildTime_3823_);
lean_inc(v_trace_3822_);
lean_inc(v_log_3818_);
lean_dec(v_a_3817_);
v___x_3825_ = lean_box(0);
v_isShared_3826_ = v_isSharedCheck_3833_;
goto v_resetjp_3824_;
}
v_resetjp_3824_:
{
uint8_t v___x_3827_; uint8_t v___x_3828_; lean_object* v___x_3830_; 
v___x_3827_ = 4;
v___x_3828_ = l_Lake_JobAction_merge(v_action_3819_, v___x_3827_);
if (v_isShared_3826_ == 0)
{
v___x_3830_ = v___x_3825_;
goto v_reusejp_3829_;
}
else
{
lean_object* v_reuseFailAlloc_3832_; 
v_reuseFailAlloc_3832_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3832_, 0, v_log_3818_);
lean_ctor_set(v_reuseFailAlloc_3832_, 1, v_trace_3822_);
lean_ctor_set(v_reuseFailAlloc_3832_, 2, v_buildTime_3823_);
lean_ctor_set_uint8(v_reuseFailAlloc_3832_, sizeof(void*)*3 + 1, v_wantsRebuild_3820_);
lean_ctor_set_uint8(v_reuseFailAlloc_3832_, sizeof(void*)*3 + 2, v_canceled_3821_);
v___x_3830_ = v_reuseFailAlloc_3832_;
goto v_reusejp_3829_;
}
v_reusejp_3829_:
{
uint8_t v___x_3831_; 
lean_ctor_set_uint8(v___x_3830_, sizeof(void*)*3, v___x_3828_);
v___x_3831_ = 0;
v_r_3812_ = v___x_3831_;
v___y_3813_ = v___x_3830_;
goto v___jp_3811_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0___boxed(lean_object* v_pkg_3846_, lean_object* v_dir_3847_, lean_object* v___x_3848_, lean_object* v___y_3849_, lean_object* v___y_3850_, lean_object* v___y_3851_, lean_object* v___y_3852_, lean_object* v___y_3853_, lean_object* v___y_3854_, lean_object* v___y_3855_){
_start:
{
lean_object* v_res_3856_; 
v_res_3856_ = l_Lake_Package_optBarrelFacetConfig___lam__0(v_pkg_3846_, v_dir_3847_, v___x_3848_, v___y_3849_, v___y_3850_, v___y_3851_, v___y_3852_, v___y_3853_, v___y_3854_);
lean_dec_ref(v___y_3853_);
lean_dec_ref(v___y_3852_);
lean_dec(v___y_3851_);
lean_dec(v___y_3850_);
lean_dec_ref(v___y_3849_);
lean_dec_ref(v___x_3848_);
return v_res_3856_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__2(lean_object* v___x_3857_, lean_object* v___x_3858_, lean_object* v___x_3859_, lean_object* v_pkg_3860_, lean_object* v___y_3861_, lean_object* v___y_3862_, lean_object* v___y_3863_, lean_object* v___y_3864_, lean_object* v___y_3865_, lean_object* v___y_3866_){
_start:
{
lean_object* v_baseName_3868_; lean_object* v_dir_3869_; lean_object* v___f_3870_; uint8_t v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; lean_object* v___x_3874_; lean_object* v___x_3875_; lean_object* v___x_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; lean_object* v___x_3879_; lean_object* v___f_3880_; lean_object* v___x_3881_; 
v_baseName_3868_ = lean_ctor_get(v_pkg_3860_, 1);
lean_inc(v_baseName_3868_);
v_dir_3869_ = lean_ctor_get(v_pkg_3860_, 4);
lean_inc_ref(v_dir_3869_);
v___f_3870_ = lean_alloc_closure((void*)(l_Lake_Package_optBarrelFacetConfig___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3870_, 0, v_pkg_3860_);
lean_closure_set(v___f_3870_, 1, v_dir_3869_);
lean_closure_set(v___f_3870_, 2, v___x_3857_);
v___x_3871_ = 1;
v___x_3872_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3868_, v___x_3871_);
v___x_3873_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3874_ = lean_string_append(v___x_3872_, v___x_3873_);
v___x_3875_ = l_Lake_Name_eraseHead(v___x_3858_);
v___x_3876_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3875_, v___x_3871_);
v___x_3877_ = lean_string_append(v___x_3874_, v___x_3876_);
lean_dec_ref(v___x_3876_);
v___x_3878_ = lean_unsigned_to_nat(0u);
v___x_3879_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_3859_);
v___f_3880_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed), 11, 4);
lean_closure_set(v___f_3880_, 0, v___x_3859_);
lean_closure_set(v___f_3880_, 1, v___f_3870_);
lean_closure_set(v___f_3880_, 2, v___x_3878_);
lean_closure_set(v___f_3880_, 3, v___x_3879_);
v___x_3881_ = l_Lake_ensureJob___redArg(v___x_3859_, v___f_3880_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_);
if (lean_ptr_tag(v___x_3881_) == 0)
{
lean_object* v_a_3882_; lean_object* v_a_3883_; lean_object* v___x_3885_; uint8_t v_isShared_3886_; uint8_t v_isSharedCheck_3906_; 
v_a_3882_ = lean_ctor_get(v___x_3881_, 0);
v_a_3883_ = lean_ctor_get(v___x_3881_, 1);
v_isSharedCheck_3906_ = !lean_is_exclusive(v___x_3881_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3885_ = v___x_3881_;
v_isShared_3886_ = v_isSharedCheck_3906_;
goto v_resetjp_3884_;
}
else
{
lean_inc(v_a_3883_);
lean_inc(v_a_3882_);
lean_dec(v___x_3881_);
v___x_3885_ = lean_box(0);
v_isShared_3886_ = v_isSharedCheck_3906_;
goto v_resetjp_3884_;
}
v_resetjp_3884_:
{
lean_object* v_task_3887_; lean_object* v_kind_3888_; lean_object* v___x_3890_; uint8_t v_isShared_3891_; uint8_t v_isSharedCheck_3904_; 
v_task_3887_ = lean_ctor_get(v_a_3882_, 0);
v_kind_3888_ = lean_ctor_get(v_a_3882_, 1);
v_isSharedCheck_3904_ = !lean_is_exclusive(v_a_3882_);
if (v_isSharedCheck_3904_ == 0)
{
lean_object* v_unused_3905_; 
v_unused_3905_ = lean_ctor_get(v_a_3882_, 2);
lean_dec(v_unused_3905_);
v___x_3890_ = v_a_3882_;
v_isShared_3891_ = v_isSharedCheck_3904_;
goto v_resetjp_3889_;
}
else
{
lean_inc(v_kind_3888_);
lean_inc(v_task_3887_);
lean_dec(v_a_3882_);
v___x_3890_ = lean_box(0);
v_isShared_3891_ = v_isSharedCheck_3904_;
goto v_resetjp_3889_;
}
v_resetjp_3889_:
{
lean_object* v_registeredJobs_3892_; lean_object* v_job_3894_; 
v_registeredJobs_3892_ = lean_ctor_get(v___y_3865_, 4);
if (v_isShared_3891_ == 0)
{
lean_ctor_set(v___x_3890_, 2, v___x_3877_);
v_job_3894_ = v___x_3890_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3903_; 
v_reuseFailAlloc_3903_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3903_, 0, v_task_3887_);
lean_ctor_set(v_reuseFailAlloc_3903_, 1, v_kind_3888_);
lean_ctor_set(v_reuseFailAlloc_3903_, 2, v___x_3877_);
v_job_3894_ = v_reuseFailAlloc_3903_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
lean_object* v___x_3895_; lean_object* v___x_3896_; lean_object* v___x_3897_; lean_object* v___x_3898_; lean_object* v___x_3899_; lean_object* v___x_3901_; 
lean_ctor_set_uint8(v_job_3894_, sizeof(void*)*3, v___x_3871_);
v___x_3895_ = lean_st_ref_take(v_registeredJobs_3892_);
lean_inc_ref(v_job_3894_);
v___x_3896_ = l_Lake_Job_toOpaque___redArg(v_job_3894_);
v___x_3897_ = lean_array_push(v___x_3895_, v___x_3896_);
v___x_3898_ = lean_st_ref_put(v_registeredJobs_3892_, v___x_3897_);
v___x_3899_ = l_Lake_Job_renew___redArg(v_job_3894_);
if (v_isShared_3886_ == 0)
{
lean_ctor_set(v___x_3885_, 0, v___x_3899_);
v___x_3901_ = v___x_3885_;
goto v_reusejp_3900_;
}
else
{
lean_object* v_reuseFailAlloc_3902_; 
v_reuseFailAlloc_3902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3902_, 0, v___x_3899_);
lean_ctor_set(v_reuseFailAlloc_3902_, 1, v_a_3883_);
v___x_3901_ = v_reuseFailAlloc_3902_;
goto v_reusejp_3900_;
}
v_reusejp_3900_:
{
return v___x_3901_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3877_);
return v___x_3881_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__2___boxed(lean_object* v___x_3907_, lean_object* v___x_3908_, lean_object* v___x_3909_, lean_object* v_pkg_3910_, lean_object* v___y_3911_, lean_object* v___y_3912_, lean_object* v___y_3913_, lean_object* v___y_3914_, lean_object* v___y_3915_, lean_object* v___y_3916_, lean_object* v___y_3917_){
_start:
{
lean_object* v_res_3918_; 
v_res_3918_ = l_Lake_Package_optBarrelFacetConfig___lam__2(v___x_3907_, v___x_3908_, v___x_3909_, v_pkg_3910_, v___y_3911_, v___y_3912_, v___y_3913_, v___y_3914_, v___y_3915_, v___y_3916_);
lean_dec_ref(v___y_3915_);
lean_dec_ref(v___y_3914_);
lean_dec(v___y_3913_);
lean_dec(v___y_3912_);
return v_res_3918_;
}
}
static lean_object* _init_l_Lake_Package_optBarrelFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_3919_; lean_object* v___x_3920_; lean_object* v___x_3921_; lean_object* v___f_3922_; 
v___x_3919_ = l_Lake_instDataKindBool;
v___x_3920_ = l_Lake_Package_optReservoirBarrelFacet;
v___x_3921_ = l_Lake_Reservoir_lakeHeaders;
v___f_3922_ = lean_alloc_closure((void*)(l_Lake_Package_optBarrelFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_3922_, 0, v___x_3921_);
lean_closure_set(v___f_3922_, 1, v___x_3920_);
lean_closure_set(v___f_3922_, 2, v___x_3919_);
return v___f_3922_;
}
}
static lean_object* _init_l_Lake_Package_optBarrelFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3923_; uint8_t v___x_3924_; lean_object* v___x_3925_; lean_object* v___f_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; 
v___f_3923_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_3924_ = 1;
v___x_3925_ = l_Lake_instDataKindBool;
v___f_3926_ = lean_obj_once(&l_Lake_Package_optBarrelFacetConfig___closed__0, &l_Lake_Package_optBarrelFacetConfig___closed__0_once, _init_l_Lake_Package_optBarrelFacetConfig___closed__0);
v___x_3927_ = l_Lake_Package_keyword;
v___x_3928_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3928_, 0, v___x_3927_);
lean_ctor_set(v___x_3928_, 1, v___f_3926_);
lean_ctor_set(v___x_3928_, 2, v___x_3925_);
lean_ctor_set(v___x_3928_, 3, v___f_3923_);
lean_ctor_set_uint8(v___x_3928_, sizeof(void*)*4, v___x_3924_);
lean_ctor_set_uint8(v___x_3928_, sizeof(void*)*4 + 1, v___x_3924_);
return v___x_3928_;
}
}
static lean_object* _init_l_Lake_Package_optBarrelFacetConfig(void){
_start:
{
lean_object* v___x_3929_; 
v___x_3929_ = lean_obj_once(&l_Lake_Package_optBarrelFacetConfig___closed__1, &l_Lake_Package_optBarrelFacetConfig___closed__1_once, _init_l_Lake_Package_optBarrelFacetConfig___closed__1);
return v___x_3929_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__1(lean_object* v_baseName_3931_, lean_object* v___x_3932_, uint8_t v_success_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_){
_start:
{
lean_object* v_a_3942_; lean_object* v_a_3943_; 
if (v_success_3933_ == 0)
{
lean_object* v_toBuildConfig_3964_; uint8_t v_verbosity_3965_; lean_object* v___x_3966_; lean_object* v___x_3967_; lean_object* v___x_3968_; uint8_t v___x_3969_; 
v_toBuildConfig_3964_ = lean_ctor_get(v___y_3938_, 0);
v_verbosity_3965_ = lean_ctor_get_uint8(v_toBuildConfig_3964_, sizeof(void*)*6 + 4);
v___x_3966_ = lean_box(v_verbosity_3965_);
v___x_3967_ = lean_obj_tag_nat(v___x_3966_);
lean_dec(v___x_3966_);
v___x_3968_ = lean_unsigned_to_nat(2u);
v___x_3969_ = lean_nat_dec_eq(v___x_3967_, v___x_3968_);
if (v___x_3969_ == 0)
{
lean_object* v___x_3970_; 
lean_dec(v___x_3932_);
lean_dec(v_baseName_3931_);
v___x_3970_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3942_ = v___x_3970_;
v_a_3943_ = v___y_3939_;
goto v___jp_3941_;
}
else
{
lean_object* v___x_3971_; lean_object* v___x_3972_; lean_object* v___x_3973_; lean_object* v___x_3974_; lean_object* v___x_3975_; lean_object* v___x_3976_; lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; 
v___x_3971_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3972_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3931_, v___x_3969_);
v___x_3973_ = lean_string_append(v___x_3971_, v___x_3972_);
lean_dec_ref(v___x_3972_);
v___x_3974_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3975_ = lean_string_append(v___x_3973_, v___x_3974_);
v___x_3976_ = l_Lake_Name_eraseHead(v___x_3932_);
v___x_3977_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3976_, v___x_3969_);
v___x_3978_ = lean_string_append(v___x_3975_, v___x_3977_);
lean_dec_ref(v___x_3977_);
v___x_3979_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3980_ = lean_string_append(v___x_3978_, v___x_3979_);
v_a_3942_ = v___x_3980_;
v_a_3943_ = v___y_3939_;
goto v___jp_3941_;
}
}
else
{
lean_object* v___x_3981_; lean_object* v___x_3982_; 
lean_dec(v___x_3932_);
lean_dec(v_baseName_3931_);
v___x_3981_ = lean_box(0);
v___x_3982_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3982_, 0, v___x_3981_);
lean_ctor_set(v___x_3982_, 1, v___y_3939_);
return v___x_3982_;
}
v___jp_3941_:
{
lean_object* v_log_3944_; uint8_t v_action_3945_; uint8_t v_wantsRebuild_3946_; uint8_t v_canceled_3947_; lean_object* v_trace_3948_; lean_object* v_buildTime_3949_; lean_object* v___x_3951_; uint8_t v_isShared_3952_; uint8_t v_isSharedCheck_3963_; 
v_log_3944_ = lean_ctor_get(v_a_3943_, 0);
v_action_3945_ = lean_ctor_get_uint8(v_a_3943_, sizeof(void*)*3);
v_wantsRebuild_3946_ = lean_ctor_get_uint8(v_a_3943_, sizeof(void*)*3 + 1);
v_canceled_3947_ = lean_ctor_get_uint8(v_a_3943_, sizeof(void*)*3 + 2);
v_trace_3948_ = lean_ctor_get(v_a_3943_, 1);
v_buildTime_3949_ = lean_ctor_get(v_a_3943_, 2);
v_isSharedCheck_3963_ = !lean_is_exclusive(v_a_3943_);
if (v_isSharedCheck_3963_ == 0)
{
v___x_3951_ = v_a_3943_;
v_isShared_3952_ = v_isSharedCheck_3963_;
goto v_resetjp_3950_;
}
else
{
lean_inc(v_buildTime_3949_);
lean_inc(v_trace_3948_);
lean_inc(v_log_3944_);
lean_dec(v_a_3943_);
v___x_3951_ = lean_box(0);
v_isShared_3952_ = v_isSharedCheck_3963_;
goto v_resetjp_3950_;
}
v_resetjp_3950_:
{
lean_object* v___x_3953_; lean_object* v___x_3954_; uint8_t v___x_3955_; lean_object* v___x_3956_; lean_object* v___x_3957_; lean_object* v___x_3958_; lean_object* v___x_3960_; 
v___x_3953_ = ((lean_object*)(l_Lake_Package_barrelFacetConfig___lam__1___closed__0));
v___x_3954_ = lean_string_append(v___x_3953_, v_a_3942_);
lean_dec_ref(v_a_3942_);
v___x_3955_ = 3;
v___x_3956_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3956_, 0, v___x_3954_);
lean_ctor_set_uint8(v___x_3956_, sizeof(void*)*1, v___x_3955_);
v___x_3957_ = lean_array_get_size(v_log_3944_);
v___x_3958_ = lean_array_push(v_log_3944_, v___x_3956_);
if (v_isShared_3952_ == 0)
{
lean_ctor_set(v___x_3951_, 0, v___x_3958_);
v___x_3960_ = v___x_3951_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3962_; 
v_reuseFailAlloc_3962_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3962_, 0, v___x_3958_);
lean_ctor_set(v_reuseFailAlloc_3962_, 1, v_trace_3948_);
lean_ctor_set(v_reuseFailAlloc_3962_, 2, v_buildTime_3949_);
lean_ctor_set_uint8(v_reuseFailAlloc_3962_, sizeof(void*)*3, v_action_3945_);
lean_ctor_set_uint8(v_reuseFailAlloc_3962_, sizeof(void*)*3 + 1, v_wantsRebuild_3946_);
lean_ctor_set_uint8(v_reuseFailAlloc_3962_, sizeof(void*)*3 + 2, v_canceled_3947_);
v___x_3960_ = v_reuseFailAlloc_3962_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3961_; 
v___x_3961_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3961_, 0, v___x_3957_);
lean_ctor_set(v___x_3961_, 1, v___x_3960_);
return v___x_3961_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__1___boxed(lean_object* v_baseName_3983_, lean_object* v___x_3984_, lean_object* v_success_3985_, lean_object* v___y_3986_, lean_object* v___y_3987_, lean_object* v___y_3988_, lean_object* v___y_3989_, lean_object* v___y_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_){
_start:
{
uint8_t v_success_boxed_3993_; lean_object* v_res_3994_; 
v_success_boxed_3993_ = lean_unbox(v_success_3985_);
v_res_3994_ = l_Lake_Package_barrelFacetConfig___lam__1(v_baseName_3983_, v___x_3984_, v_success_boxed_3993_, v___y_3986_, v___y_3987_, v___y_3988_, v___y_3989_, v___y_3990_, v___y_3991_);
lean_dec_ref(v___y_3990_);
lean_dec_ref(v___y_3989_);
lean_dec(v___y_3988_);
lean_dec(v___y_3987_);
lean_dec_ref(v___y_3986_);
return v_res_3994_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__2(lean_object* v___x_3995_, lean_object* v___x_3996_, lean_object* v___x_3997_, lean_object* v_pkg_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_){
_start:
{
lean_object* v_baseName_4006_; lean_object* v_keyName_4007_; lean_object* v___f_4008_; uint8_t v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; lean_object* v___x_4013_; lean_object* v___x_4014_; lean_object* v___x_4015_; lean_object* v___x_4016_; lean_object* v___x_4017_; lean_object* v___x_4018_; lean_object* v___f_4019_; uint8_t v___x_4020_; lean_object* v___x_4021_; 
v_baseName_4006_ = lean_ctor_get(v_pkg_3998_, 1);
v_keyName_4007_ = lean_ctor_get(v_pkg_3998_, 2);
lean_inc(v___x_3995_);
lean_inc_n(v_baseName_4006_, 2);
v___f_4008_ = lean_alloc_closure((void*)(l_Lake_Package_barrelFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_4008_, 0, v_baseName_4006_);
lean_closure_set(v___f_4008_, 1, v___x_3995_);
v___x_4009_ = 1;
v___x_4010_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4006_, v___x_4009_);
v___x_4011_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4012_ = lean_string_append(v___x_4010_, v___x_4011_);
v___x_4013_ = l_Lake_Name_eraseHead(v___x_3996_);
v___x_4014_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4013_, v___x_4009_);
v___x_4015_ = lean_string_append(v___x_4012_, v___x_4014_);
lean_dec_ref(v___x_4014_);
lean_inc(v_keyName_4007_);
v___x_4016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4016_, 0, v_keyName_4007_);
v___x_4017_ = l_Lake_Package_keyword;
v___x_4018_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_4018_, 0, v___x_4016_);
lean_ctor_set(v___x_4018_, 1, v___x_4017_);
lean_ctor_set(v___x_4018_, 2, v_pkg_3998_);
lean_ctor_set(v___x_4018_, 3, v___x_3995_);
lean_inc(v___x_3997_);
v___f_4019_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_4019_, 0, v___x_4018_);
lean_closure_set(v___f_4019_, 1, v___x_3997_);
lean_closure_set(v___f_4019_, 2, v___f_4008_);
v___x_4020_ = 0;
v___x_4021_ = l_Lake_ensureJob___redArg(v___x_3997_, v___f_4019_, v___y_3999_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_);
if (lean_ptr_tag(v___x_4021_) == 0)
{
lean_object* v_a_4022_; lean_object* v_a_4023_; lean_object* v___x_4025_; uint8_t v_isShared_4026_; uint8_t v_isSharedCheck_4046_; 
v_a_4022_ = lean_ctor_get(v___x_4021_, 0);
v_a_4023_ = lean_ctor_get(v___x_4021_, 1);
v_isSharedCheck_4046_ = !lean_is_exclusive(v___x_4021_);
if (v_isSharedCheck_4046_ == 0)
{
v___x_4025_ = v___x_4021_;
v_isShared_4026_ = v_isSharedCheck_4046_;
goto v_resetjp_4024_;
}
else
{
lean_inc(v_a_4023_);
lean_inc(v_a_4022_);
lean_dec(v___x_4021_);
v___x_4025_ = lean_box(0);
v_isShared_4026_ = v_isSharedCheck_4046_;
goto v_resetjp_4024_;
}
v_resetjp_4024_:
{
lean_object* v_task_4027_; lean_object* v_kind_4028_; lean_object* v___x_4030_; uint8_t v_isShared_4031_; uint8_t v_isSharedCheck_4044_; 
v_task_4027_ = lean_ctor_get(v_a_4022_, 0);
v_kind_4028_ = lean_ctor_get(v_a_4022_, 1);
v_isSharedCheck_4044_ = !lean_is_exclusive(v_a_4022_);
if (v_isSharedCheck_4044_ == 0)
{
lean_object* v_unused_4045_; 
v_unused_4045_ = lean_ctor_get(v_a_4022_, 2);
lean_dec(v_unused_4045_);
v___x_4030_ = v_a_4022_;
v_isShared_4031_ = v_isSharedCheck_4044_;
goto v_resetjp_4029_;
}
else
{
lean_inc(v_kind_4028_);
lean_inc(v_task_4027_);
lean_dec(v_a_4022_);
v___x_4030_ = lean_box(0);
v_isShared_4031_ = v_isSharedCheck_4044_;
goto v_resetjp_4029_;
}
v_resetjp_4029_:
{
lean_object* v_registeredJobs_4032_; lean_object* v_job_4034_; 
v_registeredJobs_4032_ = lean_ctor_get(v___y_4003_, 4);
if (v_isShared_4031_ == 0)
{
lean_ctor_set(v___x_4030_, 2, v___x_4015_);
v_job_4034_ = v___x_4030_;
goto v_reusejp_4033_;
}
else
{
lean_object* v_reuseFailAlloc_4043_; 
v_reuseFailAlloc_4043_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4043_, 0, v_task_4027_);
lean_ctor_set(v_reuseFailAlloc_4043_, 1, v_kind_4028_);
lean_ctor_set(v_reuseFailAlloc_4043_, 2, v___x_4015_);
v_job_4034_ = v_reuseFailAlloc_4043_;
goto v_reusejp_4033_;
}
v_reusejp_4033_:
{
lean_object* v___x_4035_; lean_object* v___x_4036_; lean_object* v___x_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; lean_object* v___x_4041_; 
lean_ctor_set_uint8(v_job_4034_, sizeof(void*)*3, v___x_4020_);
v___x_4035_ = lean_st_ref_take(v_registeredJobs_4032_);
lean_inc_ref(v_job_4034_);
v___x_4036_ = l_Lake_Job_toOpaque___redArg(v_job_4034_);
v___x_4037_ = lean_array_push(v___x_4035_, v___x_4036_);
v___x_4038_ = lean_st_ref_put(v_registeredJobs_4032_, v___x_4037_);
v___x_4039_ = l_Lake_Job_renew___redArg(v_job_4034_);
if (v_isShared_4026_ == 0)
{
lean_ctor_set(v___x_4025_, 0, v___x_4039_);
v___x_4041_ = v___x_4025_;
goto v_reusejp_4040_;
}
else
{
lean_object* v_reuseFailAlloc_4042_; 
v_reuseFailAlloc_4042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4042_, 0, v___x_4039_);
lean_ctor_set(v_reuseFailAlloc_4042_, 1, v_a_4023_);
v___x_4041_ = v_reuseFailAlloc_4042_;
goto v_reusejp_4040_;
}
v_reusejp_4040_:
{
return v___x_4041_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_4015_);
return v___x_4021_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__2___boxed(lean_object* v___x_4047_, lean_object* v___x_4048_, lean_object* v___x_4049_, lean_object* v_pkg_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_, lean_object* v___y_4054_, lean_object* v___y_4055_, lean_object* v___y_4056_, lean_object* v___y_4057_){
_start:
{
lean_object* v_res_4058_; 
v_res_4058_ = l_Lake_Package_barrelFacetConfig___lam__2(v___x_4047_, v___x_4048_, v___x_4049_, v_pkg_4050_, v___y_4051_, v___y_4052_, v___y_4053_, v___y_4054_, v___y_4055_, v___y_4056_);
lean_dec_ref(v___y_4055_);
lean_dec_ref(v___y_4054_);
lean_dec(v___y_4053_);
lean_dec(v___y_4052_);
return v_res_4058_;
}
}
static lean_object* _init_l_Lake_Package_barrelFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_4059_; lean_object* v___x_4060_; lean_object* v___x_4061_; lean_object* v___f_4062_; 
v___x_4059_ = l_Lake_instDataKindUnit;
v___x_4060_ = l_Lake_Package_reservoirBarrelFacet;
v___x_4061_ = l_Lake_Package_optReservoirBarrelFacet;
v___f_4062_ = lean_alloc_closure((void*)(l_Lake_Package_barrelFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_4062_, 0, v___x_4061_);
lean_closure_set(v___f_4062_, 1, v___x_4060_);
lean_closure_set(v___f_4062_, 2, v___x_4059_);
return v___f_4062_;
}
}
static lean_object* _init_l_Lake_Package_barrelFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_4063_; uint8_t v___x_4064_; lean_object* v___x_4065_; lean_object* v___f_4066_; lean_object* v___x_4067_; lean_object* v___x_4068_; 
v___f_4063_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_4064_ = 1;
v___x_4065_ = l_Lake_instDataKindUnit;
v___f_4066_ = lean_obj_once(&l_Lake_Package_barrelFacetConfig___closed__0, &l_Lake_Package_barrelFacetConfig___closed__0_once, _init_l_Lake_Package_barrelFacetConfig___closed__0);
v___x_4067_ = l_Lake_Package_keyword;
v___x_4068_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_4068_, 0, v___x_4067_);
lean_ctor_set(v___x_4068_, 1, v___f_4066_);
lean_ctor_set(v___x_4068_, 2, v___x_4065_);
lean_ctor_set(v___x_4068_, 3, v___f_4063_);
lean_ctor_set_uint8(v___x_4068_, sizeof(void*)*4, v___x_4064_);
lean_ctor_set_uint8(v___x_4068_, sizeof(void*)*4 + 1, v___x_4064_);
return v___x_4068_;
}
}
static lean_object* _init_l_Lake_Package_barrelFacetConfig(void){
_start:
{
lean_object* v___x_4069_; 
v___x_4069_ = lean_obj_once(&l_Lake_Package_barrelFacetConfig___closed__1, &l_Lake_Package_barrelFacetConfig___closed__1_once, _init_l_Lake_Package_barrelFacetConfig___closed__1);
return v___x_4069_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__0(lean_object* v_pkg_4070_, lean_object* v_dir_4071_, lean_object* v_buildArchive_4072_, lean_object* v___x_4073_, lean_object* v___y_4074_, lean_object* v___y_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_, lean_object* v___y_4078_, lean_object* v___y_4079_){
_start:
{
uint8_t v_r_4082_; lean_object* v___y_4083_; lean_object* v_a_4087_; lean_object* v___x_4104_; 
lean_inc_ref(v_pkg_4070_);
v___x_4104_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(v_pkg_4070_, v___y_4079_);
if (lean_ptr_tag(v___x_4104_) == 0)
{
lean_object* v_a_4105_; lean_object* v_a_4106_; lean_object* v___x_4107_; lean_object* v___x_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; 
v_a_4105_ = lean_ctor_get(v___x_4104_, 0);
lean_inc(v_a_4105_);
v_a_4106_ = lean_ctor_get(v___x_4104_, 1);
lean_inc(v_a_4106_);
lean_dec_ref_known(v___x_4104_, 2);
v___x_4107_ = l_Lake_defaultLakeDir;
v___x_4108_ = l_Lake_joinRelative(v_dir_4071_, v___x_4107_);
v___x_4109_ = l_Lake_joinRelative(v___x_4108_, v_buildArchive_4072_);
v___x_4110_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_pkg_4070_, v_a_4105_, v___x_4109_, v___x_4073_, v___y_4074_, v___y_4075_, v___y_4076_, v___y_4077_, v___y_4078_, v_a_4106_);
if (lean_ptr_tag(v___x_4110_) == 0)
{
lean_object* v_a_4111_; uint8_t v___x_4112_; 
v_a_4111_ = lean_ctor_get(v___x_4110_, 1);
lean_inc(v_a_4111_);
lean_dec_ref_known(v___x_4110_, 2);
v___x_4112_ = 1;
v_r_4082_ = v___x_4112_;
v___y_4083_ = v_a_4111_;
goto v___jp_4081_;
}
else
{
lean_object* v_a_4113_; 
v_a_4113_ = lean_ctor_get(v___x_4110_, 1);
lean_inc(v_a_4113_);
lean_dec_ref_known(v___x_4110_, 2);
v_a_4087_ = v_a_4113_;
goto v___jp_4086_;
}
}
else
{
lean_object* v_a_4114_; 
lean_dec_ref(v_buildArchive_4072_);
lean_dec_ref(v_dir_4071_);
lean_dec_ref(v_pkg_4070_);
v_a_4114_ = lean_ctor_get(v___x_4104_, 1);
lean_inc(v_a_4114_);
lean_dec_ref_known(v___x_4104_, 2);
v_a_4087_ = v_a_4114_;
goto v___jp_4086_;
}
v___jp_4081_:
{
lean_object* v___x_4084_; lean_object* v___x_4085_; 
v___x_4084_ = lean_box(v_r_4082_);
v___x_4085_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4085_, 0, v___x_4084_);
lean_ctor_set(v___x_4085_, 1, v___y_4083_);
return v___x_4085_;
}
v___jp_4086_:
{
lean_object* v_log_4088_; uint8_t v_action_4089_; uint8_t v_wantsRebuild_4090_; uint8_t v_canceled_4091_; lean_object* v_trace_4092_; lean_object* v_buildTime_4093_; lean_object* v___x_4095_; uint8_t v_isShared_4096_; uint8_t v_isSharedCheck_4103_; 
v_log_4088_ = lean_ctor_get(v_a_4087_, 0);
v_action_4089_ = lean_ctor_get_uint8(v_a_4087_, sizeof(void*)*3);
v_wantsRebuild_4090_ = lean_ctor_get_uint8(v_a_4087_, sizeof(void*)*3 + 1);
v_canceled_4091_ = lean_ctor_get_uint8(v_a_4087_, sizeof(void*)*3 + 2);
v_trace_4092_ = lean_ctor_get(v_a_4087_, 1);
v_buildTime_4093_ = lean_ctor_get(v_a_4087_, 2);
v_isSharedCheck_4103_ = !lean_is_exclusive(v_a_4087_);
if (v_isSharedCheck_4103_ == 0)
{
v___x_4095_ = v_a_4087_;
v_isShared_4096_ = v_isSharedCheck_4103_;
goto v_resetjp_4094_;
}
else
{
lean_inc(v_buildTime_4093_);
lean_inc(v_trace_4092_);
lean_inc(v_log_4088_);
lean_dec(v_a_4087_);
v___x_4095_ = lean_box(0);
v_isShared_4096_ = v_isSharedCheck_4103_;
goto v_resetjp_4094_;
}
v_resetjp_4094_:
{
uint8_t v___x_4097_; uint8_t v___x_4098_; lean_object* v___x_4100_; 
v___x_4097_ = 4;
v___x_4098_ = l_Lake_JobAction_merge(v_action_4089_, v___x_4097_);
if (v_isShared_4096_ == 0)
{
v___x_4100_ = v___x_4095_;
goto v_reusejp_4099_;
}
else
{
lean_object* v_reuseFailAlloc_4102_; 
v_reuseFailAlloc_4102_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4102_, 0, v_log_4088_);
lean_ctor_set(v_reuseFailAlloc_4102_, 1, v_trace_4092_);
lean_ctor_set(v_reuseFailAlloc_4102_, 2, v_buildTime_4093_);
lean_ctor_set_uint8(v_reuseFailAlloc_4102_, sizeof(void*)*3 + 1, v_wantsRebuild_4090_);
lean_ctor_set_uint8(v_reuseFailAlloc_4102_, sizeof(void*)*3 + 2, v_canceled_4091_);
v___x_4100_ = v_reuseFailAlloc_4102_;
goto v_reusejp_4099_;
}
v_reusejp_4099_:
{
uint8_t v___x_4101_; 
lean_ctor_set_uint8(v___x_4100_, sizeof(void*)*3, v___x_4098_);
v___x_4101_ = 0;
v_r_4082_ = v___x_4101_;
v___y_4083_ = v___x_4100_;
goto v___jp_4081_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__0___boxed(lean_object* v_pkg_4115_, lean_object* v_dir_4116_, lean_object* v_buildArchive_4117_, lean_object* v___x_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_, lean_object* v___y_4125_){
_start:
{
lean_object* v_res_4126_; 
v_res_4126_ = l_Lake_Package_optGitHubReleaseFacetConfig___lam__0(v_pkg_4115_, v_dir_4116_, v_buildArchive_4117_, v___x_4118_, v___y_4119_, v___y_4120_, v___y_4121_, v___y_4122_, v___y_4123_, v___y_4124_);
lean_dec_ref(v___y_4123_);
lean_dec_ref(v___y_4122_);
lean_dec(v___y_4121_);
lean_dec(v___y_4120_);
lean_dec_ref(v___y_4119_);
lean_dec_ref(v___x_4118_);
return v_res_4126_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__2(lean_object* v___x_4127_, lean_object* v___x_4128_, lean_object* v___x_4129_, lean_object* v___x_4130_, lean_object* v_pkg_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_){
_start:
{
lean_object* v_baseName_4139_; lean_object* v_dir_4140_; lean_object* v_buildArchive_4141_; lean_object* v___f_4142_; uint8_t v___x_4143_; lean_object* v___x_4144_; lean_object* v___x_4145_; lean_object* v___x_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; lean_object* v___f_4151_; lean_object* v___x_4152_; 
v_baseName_4139_ = lean_ctor_get(v_pkg_4131_, 1);
lean_inc(v_baseName_4139_);
v_dir_4140_ = lean_ctor_get(v_pkg_4131_, 4);
lean_inc_ref(v_dir_4140_);
v_buildArchive_4141_ = lean_ctor_get(v_pkg_4131_, 22);
lean_inc_ref(v_buildArchive_4141_);
v___f_4142_ = lean_alloc_closure((void*)(l_Lake_Package_optGitHubReleaseFacetConfig___lam__0___boxed), 11, 4);
lean_closure_set(v___f_4142_, 0, v_pkg_4131_);
lean_closure_set(v___f_4142_, 1, v_dir_4140_);
lean_closure_set(v___f_4142_, 2, v_buildArchive_4141_);
lean_closure_set(v___f_4142_, 3, v___x_4127_);
v___x_4143_ = 1;
v___x_4144_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4139_, v___x_4143_);
v___x_4145_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4146_ = lean_string_append(v___x_4144_, v___x_4145_);
v___x_4147_ = l_Lake_Name_eraseHead(v___x_4128_);
v___x_4148_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4147_, v___x_4143_);
v___x_4149_ = lean_string_append(v___x_4146_, v___x_4148_);
lean_dec_ref(v___x_4148_);
v___x_4150_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_4129_);
v___f_4151_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed), 11, 4);
lean_closure_set(v___f_4151_, 0, v___x_4129_);
lean_closure_set(v___f_4151_, 1, v___f_4142_);
lean_closure_set(v___f_4151_, 2, v___x_4130_);
lean_closure_set(v___f_4151_, 3, v___x_4150_);
v___x_4152_ = l_Lake_ensureJob___redArg(v___x_4129_, v___f_4151_, v___y_4132_, v___y_4133_, v___y_4134_, v___y_4135_, v___y_4136_, v___y_4137_);
if (lean_ptr_tag(v___x_4152_) == 0)
{
lean_object* v_a_4153_; lean_object* v_a_4154_; lean_object* v___x_4156_; uint8_t v_isShared_4157_; uint8_t v_isSharedCheck_4177_; 
v_a_4153_ = lean_ctor_get(v___x_4152_, 0);
v_a_4154_ = lean_ctor_get(v___x_4152_, 1);
v_isSharedCheck_4177_ = !lean_is_exclusive(v___x_4152_);
if (v_isSharedCheck_4177_ == 0)
{
v___x_4156_ = v___x_4152_;
v_isShared_4157_ = v_isSharedCheck_4177_;
goto v_resetjp_4155_;
}
else
{
lean_inc(v_a_4154_);
lean_inc(v_a_4153_);
lean_dec(v___x_4152_);
v___x_4156_ = lean_box(0);
v_isShared_4157_ = v_isSharedCheck_4177_;
goto v_resetjp_4155_;
}
v_resetjp_4155_:
{
lean_object* v_task_4158_; lean_object* v_kind_4159_; lean_object* v___x_4161_; uint8_t v_isShared_4162_; uint8_t v_isSharedCheck_4175_; 
v_task_4158_ = lean_ctor_get(v_a_4153_, 0);
v_kind_4159_ = lean_ctor_get(v_a_4153_, 1);
v_isSharedCheck_4175_ = !lean_is_exclusive(v_a_4153_);
if (v_isSharedCheck_4175_ == 0)
{
lean_object* v_unused_4176_; 
v_unused_4176_ = lean_ctor_get(v_a_4153_, 2);
lean_dec(v_unused_4176_);
v___x_4161_ = v_a_4153_;
v_isShared_4162_ = v_isSharedCheck_4175_;
goto v_resetjp_4160_;
}
else
{
lean_inc(v_kind_4159_);
lean_inc(v_task_4158_);
lean_dec(v_a_4153_);
v___x_4161_ = lean_box(0);
v_isShared_4162_ = v_isSharedCheck_4175_;
goto v_resetjp_4160_;
}
v_resetjp_4160_:
{
lean_object* v_registeredJobs_4163_; lean_object* v_job_4165_; 
v_registeredJobs_4163_ = lean_ctor_get(v___y_4136_, 4);
if (v_isShared_4162_ == 0)
{
lean_ctor_set(v___x_4161_, 2, v___x_4149_);
v_job_4165_ = v___x_4161_;
goto v_reusejp_4164_;
}
else
{
lean_object* v_reuseFailAlloc_4174_; 
v_reuseFailAlloc_4174_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4174_, 0, v_task_4158_);
lean_ctor_set(v_reuseFailAlloc_4174_, 1, v_kind_4159_);
lean_ctor_set(v_reuseFailAlloc_4174_, 2, v___x_4149_);
v_job_4165_ = v_reuseFailAlloc_4174_;
goto v_reusejp_4164_;
}
v_reusejp_4164_:
{
lean_object* v___x_4166_; lean_object* v___x_4167_; lean_object* v___x_4168_; lean_object* v___x_4169_; lean_object* v___x_4170_; lean_object* v___x_4172_; 
lean_ctor_set_uint8(v_job_4165_, sizeof(void*)*3, v___x_4143_);
v___x_4166_ = lean_st_ref_take(v_registeredJobs_4163_);
lean_inc_ref(v_job_4165_);
v___x_4167_ = l_Lake_Job_toOpaque___redArg(v_job_4165_);
v___x_4168_ = lean_array_push(v___x_4166_, v___x_4167_);
v___x_4169_ = lean_st_ref_put(v_registeredJobs_4163_, v___x_4168_);
v___x_4170_ = l_Lake_Job_renew___redArg(v_job_4165_);
if (v_isShared_4157_ == 0)
{
lean_ctor_set(v___x_4156_, 0, v___x_4170_);
v___x_4172_ = v___x_4156_;
goto v_reusejp_4171_;
}
else
{
lean_object* v_reuseFailAlloc_4173_; 
v_reuseFailAlloc_4173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4173_, 0, v___x_4170_);
lean_ctor_set(v_reuseFailAlloc_4173_, 1, v_a_4154_);
v___x_4172_ = v_reuseFailAlloc_4173_;
goto v_reusejp_4171_;
}
v_reusejp_4171_:
{
return v___x_4172_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_4149_);
return v___x_4152_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__2___boxed(lean_object* v___x_4178_, lean_object* v___x_4179_, lean_object* v___x_4180_, lean_object* v___x_4181_, lean_object* v_pkg_4182_, lean_object* v___y_4183_, lean_object* v___y_4184_, lean_object* v___y_4185_, lean_object* v___y_4186_, lean_object* v___y_4187_, lean_object* v___y_4188_, lean_object* v___y_4189_){
_start:
{
lean_object* v_res_4190_; 
v_res_4190_ = l_Lake_Package_optGitHubReleaseFacetConfig___lam__2(v___x_4178_, v___x_4179_, v___x_4180_, v___x_4181_, v_pkg_4182_, v___y_4183_, v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_);
lean_dec_ref(v___y_4187_);
lean_dec_ref(v___y_4186_);
lean_dec(v___y_4185_);
lean_dec(v___y_4184_);
return v_res_4190_;
}
}
static lean_object* _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__1(void){
_start:
{
lean_object* v___x_4193_; lean_object* v___x_4194_; lean_object* v___x_4195_; lean_object* v___x_4196_; lean_object* v___f_4197_; 
v___x_4193_ = lean_unsigned_to_nat(0u);
v___x_4194_ = l_Lake_instDataKindBool;
v___x_4195_ = l_Lake_Package_optGitHubReleaseFacet;
v___x_4196_ = ((lean_object*)(l_Lake_Package_optGitHubReleaseFacetConfig___closed__0));
v___f_4197_ = lean_alloc_closure((void*)(l_Lake_Package_optGitHubReleaseFacetConfig___lam__2___boxed), 12, 4);
lean_closure_set(v___f_4197_, 0, v___x_4196_);
lean_closure_set(v___f_4197_, 1, v___x_4195_);
lean_closure_set(v___f_4197_, 2, v___x_4194_);
lean_closure_set(v___f_4197_, 3, v___x_4193_);
return v___f_4197_;
}
}
static lean_object* _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_4198_; uint8_t v___x_4199_; lean_object* v___x_4200_; lean_object* v___f_4201_; lean_object* v___x_4202_; lean_object* v___x_4203_; 
v___f_4198_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_4199_ = 1;
v___x_4200_ = l_Lake_instDataKindBool;
v___f_4201_ = lean_obj_once(&l_Lake_Package_optGitHubReleaseFacetConfig___closed__1, &l_Lake_Package_optGitHubReleaseFacetConfig___closed__1_once, _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__1);
v___x_4202_ = l_Lake_Package_keyword;
v___x_4203_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_4203_, 0, v___x_4202_);
lean_ctor_set(v___x_4203_, 1, v___f_4201_);
lean_ctor_set(v___x_4203_, 2, v___x_4200_);
lean_ctor_set(v___x_4203_, 3, v___f_4198_);
lean_ctor_set_uint8(v___x_4203_, sizeof(void*)*4, v___x_4199_);
lean_ctor_set_uint8(v___x_4203_, sizeof(void*)*4 + 1, v___x_4199_);
return v___x_4203_;
}
}
static lean_object* _init_l_Lake_Package_optGitHubReleaseFacetConfig(void){
_start:
{
lean_object* v___x_4204_; 
v___x_4204_ = lean_obj_once(&l_Lake_Package_optGitHubReleaseFacetConfig___closed__2, &l_Lake_Package_optGitHubReleaseFacetConfig___closed__2_once, _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__2);
return v___x_4204_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1(lean_object* v_baseName_4206_, lean_object* v___x_4207_, uint8_t v_success_4208_, lean_object* v___y_4209_, lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_){
_start:
{
lean_object* v_a_4217_; lean_object* v_a_4218_; 
if (v_success_4208_ == 0)
{
lean_object* v_toBuildConfig_4239_; uint8_t v_verbosity_4240_; lean_object* v___x_4241_; lean_object* v___x_4242_; lean_object* v___x_4243_; uint8_t v___x_4244_; 
v_toBuildConfig_4239_ = lean_ctor_get(v___y_4213_, 0);
v_verbosity_4240_ = lean_ctor_get_uint8(v_toBuildConfig_4239_, sizeof(void*)*6 + 4);
v___x_4241_ = lean_box(v_verbosity_4240_);
v___x_4242_ = lean_obj_tag_nat(v___x_4241_);
lean_dec(v___x_4241_);
v___x_4243_ = lean_unsigned_to_nat(2u);
v___x_4244_ = lean_nat_dec_eq(v___x_4242_, v___x_4243_);
if (v___x_4244_ == 0)
{
lean_object* v___x_4245_; 
lean_dec(v___x_4207_);
lean_dec(v_baseName_4206_);
v___x_4245_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_4217_ = v___x_4245_;
v_a_4218_ = v___y_4214_;
goto v___jp_4216_;
}
else
{
lean_object* v___x_4246_; lean_object* v___x_4247_; lean_object* v___x_4248_; lean_object* v___x_4249_; lean_object* v___x_4250_; lean_object* v___x_4251_; lean_object* v___x_4252_; lean_object* v___x_4253_; lean_object* v___x_4254_; lean_object* v___x_4255_; 
v___x_4246_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_4247_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4206_, v___x_4244_);
v___x_4248_ = lean_string_append(v___x_4246_, v___x_4247_);
lean_dec_ref(v___x_4247_);
v___x_4249_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4250_ = lean_string_append(v___x_4248_, v___x_4249_);
v___x_4251_ = l_Lake_Name_eraseHead(v___x_4207_);
v___x_4252_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4251_, v___x_4244_);
v___x_4253_ = lean_string_append(v___x_4250_, v___x_4252_);
lean_dec_ref(v___x_4252_);
v___x_4254_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_4255_ = lean_string_append(v___x_4253_, v___x_4254_);
v_a_4217_ = v___x_4255_;
v_a_4218_ = v___y_4214_;
goto v___jp_4216_;
}
}
else
{
lean_object* v___x_4256_; lean_object* v___x_4257_; 
lean_dec(v___x_4207_);
lean_dec(v_baseName_4206_);
v___x_4256_ = lean_box(0);
v___x_4257_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4257_, 0, v___x_4256_);
lean_ctor_set(v___x_4257_, 1, v___y_4214_);
return v___x_4257_;
}
v___jp_4216_:
{
lean_object* v_log_4219_; uint8_t v_action_4220_; uint8_t v_wantsRebuild_4221_; uint8_t v_canceled_4222_; lean_object* v_trace_4223_; lean_object* v_buildTime_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4238_; 
v_log_4219_ = lean_ctor_get(v_a_4218_, 0);
v_action_4220_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*3);
v_wantsRebuild_4221_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*3 + 1);
v_canceled_4222_ = lean_ctor_get_uint8(v_a_4218_, sizeof(void*)*3 + 2);
v_trace_4223_ = lean_ctor_get(v_a_4218_, 1);
v_buildTime_4224_ = lean_ctor_get(v_a_4218_, 2);
v_isSharedCheck_4238_ = !lean_is_exclusive(v_a_4218_);
if (v_isSharedCheck_4238_ == 0)
{
v___x_4226_ = v_a_4218_;
v_isShared_4227_ = v_isSharedCheck_4238_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_buildTime_4224_);
lean_inc(v_trace_4223_);
lean_inc(v_log_4219_);
lean_dec(v_a_4218_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4238_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4228_; lean_object* v___x_4229_; uint8_t v___x_4230_; lean_object* v___x_4231_; lean_object* v___x_4232_; lean_object* v___x_4233_; lean_object* v___x_4235_; 
v___x_4228_ = ((lean_object*)(l_Lake_Package_gitHubReleaseFacetConfig___lam__1___closed__0));
v___x_4229_ = lean_string_append(v___x_4228_, v_a_4217_);
lean_dec_ref(v_a_4217_);
v___x_4230_ = 3;
v___x_4231_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4231_, 0, v___x_4229_);
lean_ctor_set_uint8(v___x_4231_, sizeof(void*)*1, v___x_4230_);
v___x_4232_ = lean_array_get_size(v_log_4219_);
v___x_4233_ = lean_array_push(v_log_4219_, v___x_4231_);
if (v_isShared_4227_ == 0)
{
lean_ctor_set(v___x_4226_, 0, v___x_4233_);
v___x_4235_ = v___x_4226_;
goto v_reusejp_4234_;
}
else
{
lean_object* v_reuseFailAlloc_4237_; 
v_reuseFailAlloc_4237_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4237_, 0, v___x_4233_);
lean_ctor_set(v_reuseFailAlloc_4237_, 1, v_trace_4223_);
lean_ctor_set(v_reuseFailAlloc_4237_, 2, v_buildTime_4224_);
lean_ctor_set_uint8(v_reuseFailAlloc_4237_, sizeof(void*)*3, v_action_4220_);
lean_ctor_set_uint8(v_reuseFailAlloc_4237_, sizeof(void*)*3 + 1, v_wantsRebuild_4221_);
lean_ctor_set_uint8(v_reuseFailAlloc_4237_, sizeof(void*)*3 + 2, v_canceled_4222_);
v___x_4235_ = v_reuseFailAlloc_4237_;
goto v_reusejp_4234_;
}
v_reusejp_4234_:
{
lean_object* v___x_4236_; 
v___x_4236_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4236_, 0, v___x_4232_);
lean_ctor_set(v___x_4236_, 1, v___x_4235_);
return v___x_4236_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1___boxed(lean_object* v_baseName_4258_, lean_object* v___x_4259_, lean_object* v_success_4260_, lean_object* v___y_4261_, lean_object* v___y_4262_, lean_object* v___y_4263_, lean_object* v___y_4264_, lean_object* v___y_4265_, lean_object* v___y_4266_, lean_object* v___y_4267_){
_start:
{
uint8_t v_success_boxed_4268_; lean_object* v_res_4269_; 
v_success_boxed_4268_ = lean_unbox(v_success_4260_);
v_res_4269_ = l_Lake_Package_gitHubReleaseFacetConfig___lam__1(v_baseName_4258_, v___x_4259_, v_success_boxed_4268_, v___y_4261_, v___y_4262_, v___y_4263_, v___y_4264_, v___y_4265_, v___y_4266_);
lean_dec_ref(v___y_4265_);
lean_dec_ref(v___y_4264_);
lean_dec(v___y_4263_);
lean_dec(v___y_4262_);
lean_dec_ref(v___y_4261_);
return v_res_4269_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__2(lean_object* v___x_4270_, lean_object* v___x_4271_, lean_object* v___x_4272_, lean_object* v_pkg_4273_, lean_object* v___y_4274_, lean_object* v___y_4275_, lean_object* v___y_4276_, lean_object* v___y_4277_, lean_object* v___y_4278_, lean_object* v___y_4279_){
_start:
{
lean_object* v_baseName_4281_; lean_object* v_keyName_4282_; lean_object* v___f_4283_; uint8_t v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; lean_object* v___x_4288_; lean_object* v___x_4289_; lean_object* v___x_4290_; lean_object* v___x_4291_; lean_object* v___x_4292_; lean_object* v___x_4293_; lean_object* v___f_4294_; uint8_t v___x_4295_; lean_object* v___x_4296_; 
v_baseName_4281_ = lean_ctor_get(v_pkg_4273_, 1);
v_keyName_4282_ = lean_ctor_get(v_pkg_4273_, 2);
lean_inc(v___x_4270_);
lean_inc_n(v_baseName_4281_, 2);
v___f_4283_ = lean_alloc_closure((void*)(l_Lake_Package_gitHubReleaseFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_4283_, 0, v_baseName_4281_);
lean_closure_set(v___f_4283_, 1, v___x_4270_);
v___x_4284_ = 1;
v___x_4285_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4281_, v___x_4284_);
v___x_4286_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4287_ = lean_string_append(v___x_4285_, v___x_4286_);
v___x_4288_ = l_Lake_Name_eraseHead(v___x_4271_);
v___x_4289_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4288_, v___x_4284_);
v___x_4290_ = lean_string_append(v___x_4287_, v___x_4289_);
lean_dec_ref(v___x_4289_);
lean_inc(v_keyName_4282_);
v___x_4291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4291_, 0, v_keyName_4282_);
v___x_4292_ = l_Lake_Package_keyword;
v___x_4293_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_4293_, 0, v___x_4291_);
lean_ctor_set(v___x_4293_, 1, v___x_4292_);
lean_ctor_set(v___x_4293_, 2, v_pkg_4273_);
lean_ctor_set(v___x_4293_, 3, v___x_4270_);
lean_inc(v___x_4272_);
v___f_4294_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_4294_, 0, v___x_4293_);
lean_closure_set(v___f_4294_, 1, v___x_4272_);
lean_closure_set(v___f_4294_, 2, v___f_4283_);
v___x_4295_ = 0;
v___x_4296_ = l_Lake_ensureJob___redArg(v___x_4272_, v___f_4294_, v___y_4274_, v___y_4275_, v___y_4276_, v___y_4277_, v___y_4278_, v___y_4279_);
if (lean_ptr_tag(v___x_4296_) == 0)
{
lean_object* v_a_4297_; lean_object* v_a_4298_; lean_object* v___x_4300_; uint8_t v_isShared_4301_; uint8_t v_isSharedCheck_4321_; 
v_a_4297_ = lean_ctor_get(v___x_4296_, 0);
v_a_4298_ = lean_ctor_get(v___x_4296_, 1);
v_isSharedCheck_4321_ = !lean_is_exclusive(v___x_4296_);
if (v_isSharedCheck_4321_ == 0)
{
v___x_4300_ = v___x_4296_;
v_isShared_4301_ = v_isSharedCheck_4321_;
goto v_resetjp_4299_;
}
else
{
lean_inc(v_a_4298_);
lean_inc(v_a_4297_);
lean_dec(v___x_4296_);
v___x_4300_ = lean_box(0);
v_isShared_4301_ = v_isSharedCheck_4321_;
goto v_resetjp_4299_;
}
v_resetjp_4299_:
{
lean_object* v_task_4302_; lean_object* v_kind_4303_; lean_object* v___x_4305_; uint8_t v_isShared_4306_; uint8_t v_isSharedCheck_4319_; 
v_task_4302_ = lean_ctor_get(v_a_4297_, 0);
v_kind_4303_ = lean_ctor_get(v_a_4297_, 1);
v_isSharedCheck_4319_ = !lean_is_exclusive(v_a_4297_);
if (v_isSharedCheck_4319_ == 0)
{
lean_object* v_unused_4320_; 
v_unused_4320_ = lean_ctor_get(v_a_4297_, 2);
lean_dec(v_unused_4320_);
v___x_4305_ = v_a_4297_;
v_isShared_4306_ = v_isSharedCheck_4319_;
goto v_resetjp_4304_;
}
else
{
lean_inc(v_kind_4303_);
lean_inc(v_task_4302_);
lean_dec(v_a_4297_);
v___x_4305_ = lean_box(0);
v_isShared_4306_ = v_isSharedCheck_4319_;
goto v_resetjp_4304_;
}
v_resetjp_4304_:
{
lean_object* v_registeredJobs_4307_; lean_object* v_job_4309_; 
v_registeredJobs_4307_ = lean_ctor_get(v___y_4278_, 4);
if (v_isShared_4306_ == 0)
{
lean_ctor_set(v___x_4305_, 2, v___x_4290_);
v_job_4309_ = v___x_4305_;
goto v_reusejp_4308_;
}
else
{
lean_object* v_reuseFailAlloc_4318_; 
v_reuseFailAlloc_4318_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4318_, 0, v_task_4302_);
lean_ctor_set(v_reuseFailAlloc_4318_, 1, v_kind_4303_);
lean_ctor_set(v_reuseFailAlloc_4318_, 2, v___x_4290_);
v_job_4309_ = v_reuseFailAlloc_4318_;
goto v_reusejp_4308_;
}
v_reusejp_4308_:
{
lean_object* v___x_4310_; lean_object* v___x_4311_; lean_object* v___x_4312_; lean_object* v___x_4313_; lean_object* v___x_4314_; lean_object* v___x_4316_; 
lean_ctor_set_uint8(v_job_4309_, sizeof(void*)*3, v___x_4295_);
v___x_4310_ = lean_st_ref_take(v_registeredJobs_4307_);
lean_inc_ref(v_job_4309_);
v___x_4311_ = l_Lake_Job_toOpaque___redArg(v_job_4309_);
v___x_4312_ = lean_array_push(v___x_4310_, v___x_4311_);
v___x_4313_ = lean_st_ref_put(v_registeredJobs_4307_, v___x_4312_);
v___x_4314_ = l_Lake_Job_renew___redArg(v_job_4309_);
if (v_isShared_4301_ == 0)
{
lean_ctor_set(v___x_4300_, 0, v___x_4314_);
v___x_4316_ = v___x_4300_;
goto v_reusejp_4315_;
}
else
{
lean_object* v_reuseFailAlloc_4317_; 
v_reuseFailAlloc_4317_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4317_, 0, v___x_4314_);
lean_ctor_set(v_reuseFailAlloc_4317_, 1, v_a_4298_);
v___x_4316_ = v_reuseFailAlloc_4317_;
goto v_reusejp_4315_;
}
v_reusejp_4315_:
{
return v___x_4316_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_4290_);
return v___x_4296_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__2___boxed(lean_object* v___x_4322_, lean_object* v___x_4323_, lean_object* v___x_4324_, lean_object* v_pkg_4325_, lean_object* v___y_4326_, lean_object* v___y_4327_, lean_object* v___y_4328_, lean_object* v___y_4329_, lean_object* v___y_4330_, lean_object* v___y_4331_, lean_object* v___y_4332_){
_start:
{
lean_object* v_res_4333_; 
v_res_4333_ = l_Lake_Package_gitHubReleaseFacetConfig___lam__2(v___x_4322_, v___x_4323_, v___x_4324_, v_pkg_4325_, v___y_4326_, v___y_4327_, v___y_4328_, v___y_4329_, v___y_4330_, v___y_4331_);
lean_dec_ref(v___y_4330_);
lean_dec_ref(v___y_4329_);
lean_dec(v___y_4328_);
lean_dec(v___y_4327_);
return v_res_4333_;
}
}
static lean_object* _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_4334_; lean_object* v___x_4335_; lean_object* v___x_4336_; lean_object* v___f_4337_; 
v___x_4334_ = l_Lake_instDataKindUnit;
v___x_4335_ = l_Lake_Package_gitHubReleaseFacet;
v___x_4336_ = l_Lake_Package_optGitHubReleaseFacet;
v___f_4337_ = lean_alloc_closure((void*)(l_Lake_Package_gitHubReleaseFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_4337_, 0, v___x_4336_);
lean_closure_set(v___f_4337_, 1, v___x_4335_);
lean_closure_set(v___f_4337_, 2, v___x_4334_);
return v___f_4337_;
}
}
static lean_object* _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_4338_; uint8_t v___x_4339_; lean_object* v___x_4340_; lean_object* v___f_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; 
v___f_4338_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_4339_ = 1;
v___x_4340_ = l_Lake_instDataKindUnit;
v___f_4341_ = lean_obj_once(&l_Lake_Package_gitHubReleaseFacetConfig___closed__0, &l_Lake_Package_gitHubReleaseFacetConfig___closed__0_once, _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__0);
v___x_4342_ = l_Lake_Package_keyword;
v___x_4343_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_4343_, 0, v___x_4342_);
lean_ctor_set(v___x_4343_, 1, v___f_4341_);
lean_ctor_set(v___x_4343_, 2, v___x_4340_);
lean_ctor_set(v___x_4343_, 3, v___f_4338_);
lean_ctor_set_uint8(v___x_4343_, sizeof(void*)*4, v___x_4339_);
lean_ctor_set_uint8(v___x_4343_, sizeof(void*)*4 + 1, v___x_4339_);
return v___x_4343_;
}
}
static lean_object* _init_l_Lake_Package_gitHubReleaseFacetConfig(void){
_start:
{
lean_object* v___x_4344_; 
v___x_4344_ = lean_obj_once(&l_Lake_Package_gitHubReleaseFacetConfig___closed__1, &l_Lake_Package_gitHubReleaseFacetConfig___closed__1_once, _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__1);
return v___x_4344_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___lam__0(lean_object* v_build_4345_, uint8_t v_x_4346_, lean_object* v___y_4347_, lean_object* v___y_4348_, lean_object* v___y_4349_, lean_object* v___y_4350_, lean_object* v___y_4351_, lean_object* v___y_4352_){
_start:
{
lean_object* v_log_4354_; uint8_t v_action_4355_; uint8_t v_wantsRebuild_4356_; uint8_t v_canceled_4357_; lean_object* v_buildTime_4358_; lean_object* v___x_4360_; uint8_t v_isShared_4361_; uint8_t v_isSharedCheck_4367_; 
v_log_4354_ = lean_ctor_get(v___y_4352_, 0);
v_action_4355_ = lean_ctor_get_uint8(v___y_4352_, sizeof(void*)*3);
v_wantsRebuild_4356_ = lean_ctor_get_uint8(v___y_4352_, sizeof(void*)*3 + 1);
v_canceled_4357_ = lean_ctor_get_uint8(v___y_4352_, sizeof(void*)*3 + 2);
v_buildTime_4358_ = lean_ctor_get(v___y_4352_, 2);
v_isSharedCheck_4367_ = !lean_is_exclusive(v___y_4352_);
if (v_isSharedCheck_4367_ == 0)
{
lean_object* v_unused_4368_; 
v_unused_4368_ = lean_ctor_get(v___y_4352_, 1);
lean_dec(v_unused_4368_);
v___x_4360_ = v___y_4352_;
v_isShared_4361_ = v_isSharedCheck_4367_;
goto v_resetjp_4359_;
}
else
{
lean_inc(v_buildTime_4358_);
lean_inc(v_log_4354_);
lean_dec(v___y_4352_);
v___x_4360_ = lean_box(0);
v_isShared_4361_ = v_isSharedCheck_4367_;
goto v_resetjp_4359_;
}
v_resetjp_4359_:
{
lean_object* v___x_4362_; lean_object* v___x_4364_; 
v___x_4362_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
if (v_isShared_4361_ == 0)
{
lean_ctor_set(v___x_4360_, 1, v___x_4362_);
v___x_4364_ = v___x_4360_;
goto v_reusejp_4363_;
}
else
{
lean_object* v_reuseFailAlloc_4366_; 
v_reuseFailAlloc_4366_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4366_, 0, v_log_4354_);
lean_ctor_set(v_reuseFailAlloc_4366_, 1, v___x_4362_);
lean_ctor_set(v_reuseFailAlloc_4366_, 2, v_buildTime_4358_);
lean_ctor_set_uint8(v_reuseFailAlloc_4366_, sizeof(void*)*3, v_action_4355_);
lean_ctor_set_uint8(v_reuseFailAlloc_4366_, sizeof(void*)*3 + 1, v_wantsRebuild_4356_);
lean_ctor_set_uint8(v_reuseFailAlloc_4366_, sizeof(void*)*3 + 2, v_canceled_4357_);
v___x_4364_ = v_reuseFailAlloc_4366_;
goto v_reusejp_4363_;
}
v_reusejp_4363_:
{
lean_object* v___x_4365_; 
lean_inc_ref(v___y_4351_);
lean_inc_ref(v___y_4350_);
lean_inc(v___y_4349_);
lean_inc(v___y_4348_);
v___x_4365_ = lean_apply_7(v_build_4345_, v___y_4347_, v___y_4348_, v___y_4349_, v___y_4350_, v___y_4351_, v___x_4364_, lean_box(0));
return v___x_4365_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___lam__0___boxed(lean_object* v_build_4369_, lean_object* v_x_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_, lean_object* v___y_4377_){
_start:
{
uint8_t v_x_1349__boxed_4378_; lean_object* v_res_4379_; 
v_x_1349__boxed_4378_ = lean_unbox(v_x_4370_);
v_res_4379_ = l_Lake_Package_afterBuildCacheAsync___redArg___lam__0(v_build_4369_, v_x_1349__boxed_4378_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_, v___y_4376_);
lean_dec_ref(v___y_4375_);
lean_dec_ref(v___y_4374_);
lean_dec(v___y_4373_);
lean_dec(v___y_4372_);
return v_res_4379_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg(lean_object* v_self_4380_, lean_object* v_build_4381_, lean_object* v_a_4382_, lean_object* v_a_4383_, lean_object* v_a_4384_, lean_object* v_a_4385_, lean_object* v_a_4386_, lean_object* v_a_4387_){
_start:
{
lean_object* v_wsIdx_4389_; lean_object* v___x_4390_; uint8_t v___x_4391_; 
v_wsIdx_4389_ = lean_ctor_get(v_self_4380_, 0);
v___x_4390_ = lean_unsigned_to_nat(0u);
v___x_4391_ = lean_nat_dec_eq(v_wsIdx_4389_, v___x_4390_);
if (v___x_4391_ == 0)
{
lean_object* v___f_4392_; lean_object* v___x_4393_; lean_object* v___x_4394_; 
v___f_4392_ = lean_alloc_closure((void*)(l_Lake_Package_afterBuildCacheAsync___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4392_, 0, v_build_4381_);
v___x_4393_ = lean_box(0);
lean_inc_ref(v_a_4382_);
v___x_4394_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_4380_, v_a_4382_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v_a_4387_);
if (lean_ptr_tag(v___x_4394_) == 0)
{
lean_object* v_a_4395_; lean_object* v_a_4396_; lean_object* v___x_4398_; uint8_t v_isShared_4399_; uint8_t v_isSharedCheck_4405_; 
v_a_4395_ = lean_ctor_get(v___x_4394_, 0);
v_a_4396_ = lean_ctor_get(v___x_4394_, 1);
v_isSharedCheck_4405_ = !lean_is_exclusive(v___x_4394_);
if (v_isSharedCheck_4405_ == 0)
{
v___x_4398_ = v___x_4394_;
v_isShared_4399_ = v_isSharedCheck_4405_;
goto v_resetjp_4397_;
}
else
{
lean_inc(v_a_4396_);
lean_inc(v_a_4395_);
lean_dec(v___x_4394_);
v___x_4398_ = lean_box(0);
v_isShared_4399_ = v_isSharedCheck_4405_;
goto v_resetjp_4397_;
}
v_resetjp_4397_:
{
lean_object* v___x_4400_; lean_object* v___x_4401_; lean_object* v___x_4403_; 
v___x_4400_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_4401_ = l_Lake_Job_bindM___redArg(v___x_4393_, v_a_4395_, v___f_4392_, v___x_4390_, v___x_4391_, v_a_4382_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v___x_4400_);
if (v_isShared_4399_ == 0)
{
lean_ctor_set(v___x_4398_, 0, v___x_4401_);
v___x_4403_ = v___x_4398_;
goto v_reusejp_4402_;
}
else
{
lean_object* v_reuseFailAlloc_4404_; 
v_reuseFailAlloc_4404_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4404_, 0, v___x_4401_);
lean_ctor_set(v_reuseFailAlloc_4404_, 1, v_a_4396_);
v___x_4403_ = v_reuseFailAlloc_4404_;
goto v_reusejp_4402_;
}
v_reusejp_4402_:
{
return v___x_4403_;
}
}
}
else
{
lean_object* v_a_4406_; lean_object* v_a_4407_; lean_object* v___x_4409_; uint8_t v_isShared_4410_; uint8_t v_isSharedCheck_4414_; 
lean_dec_ref(v___f_4392_);
lean_dec_ref(v_a_4382_);
v_a_4406_ = lean_ctor_get(v___x_4394_, 0);
v_a_4407_ = lean_ctor_get(v___x_4394_, 1);
v_isSharedCheck_4414_ = !lean_is_exclusive(v___x_4394_);
if (v_isSharedCheck_4414_ == 0)
{
v___x_4409_ = v___x_4394_;
v_isShared_4410_ = v_isSharedCheck_4414_;
goto v_resetjp_4408_;
}
else
{
lean_inc(v_a_4407_);
lean_inc(v_a_4406_);
lean_dec(v___x_4394_);
v___x_4409_ = lean_box(0);
v_isShared_4410_ = v_isSharedCheck_4414_;
goto v_resetjp_4408_;
}
v_resetjp_4408_:
{
lean_object* v___x_4412_; 
if (v_isShared_4410_ == 0)
{
v___x_4412_ = v___x_4409_;
goto v_reusejp_4411_;
}
else
{
lean_object* v_reuseFailAlloc_4413_; 
v_reuseFailAlloc_4413_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4413_, 0, v_a_4406_);
lean_ctor_set(v_reuseFailAlloc_4413_, 1, v_a_4407_);
v___x_4412_ = v_reuseFailAlloc_4413_;
goto v_reusejp_4411_;
}
v_reusejp_4411_:
{
return v___x_4412_;
}
}
}
}
else
{
uint8_t v___x_4415_; uint8_t v___x_4416_; lean_object* v___x_4417_; lean_object* v___x_4418_; lean_object* v___x_4419_; 
lean_dec_ref(v_self_4380_);
v___x_4415_ = 0;
v___x_4416_ = 0;
v___x_4417_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_4418_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_4418_, 0, v_a_4387_);
lean_ctor_set(v___x_4418_, 1, v___x_4417_);
lean_ctor_set(v___x_4418_, 2, v___x_4390_);
lean_ctor_set_uint8(v___x_4418_, sizeof(void*)*3, v___x_4415_);
lean_ctor_set_uint8(v___x_4418_, sizeof(void*)*3 + 1, v___x_4416_);
lean_ctor_set_uint8(v___x_4418_, sizeof(void*)*3 + 2, v___x_4416_);
lean_inc_ref(v_a_4386_);
lean_inc_ref(v_a_4385_);
lean_inc(v_a_4384_);
lean_inc(v_a_4383_);
v___x_4419_ = lean_apply_7(v_build_4381_, v_a_4382_, v_a_4383_, v_a_4384_, v_a_4385_, v_a_4386_, v___x_4418_, lean_box(0));
if (lean_ptr_tag(v___x_4419_) == 0)
{
lean_object* v_a_4420_; lean_object* v_a_4421_; lean_object* v___x_4423_; uint8_t v_isShared_4424_; uint8_t v_isSharedCheck_4429_; 
v_a_4420_ = lean_ctor_get(v___x_4419_, 1);
v_a_4421_ = lean_ctor_get(v___x_4419_, 0);
v_isSharedCheck_4429_ = !lean_is_exclusive(v___x_4419_);
if (v_isSharedCheck_4429_ == 0)
{
v___x_4423_ = v___x_4419_;
v_isShared_4424_ = v_isSharedCheck_4429_;
goto v_resetjp_4422_;
}
else
{
lean_inc(v_a_4420_);
lean_inc(v_a_4421_);
lean_dec(v___x_4419_);
v___x_4423_ = lean_box(0);
v_isShared_4424_ = v_isSharedCheck_4429_;
goto v_resetjp_4422_;
}
v_resetjp_4422_:
{
lean_object* v_log_4425_; lean_object* v___x_4427_; 
v_log_4425_ = lean_ctor_get(v_a_4420_, 0);
lean_inc_ref(v_log_4425_);
lean_dec(v_a_4420_);
if (v_isShared_4424_ == 0)
{
lean_ctor_set(v___x_4423_, 1, v_log_4425_);
v___x_4427_ = v___x_4423_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4428_; 
v_reuseFailAlloc_4428_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4428_, 0, v_a_4421_);
lean_ctor_set(v_reuseFailAlloc_4428_, 1, v_log_4425_);
v___x_4427_ = v_reuseFailAlloc_4428_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
return v___x_4427_;
}
}
}
else
{
lean_object* v_a_4430_; lean_object* v_a_4431_; lean_object* v___x_4433_; uint8_t v_isShared_4434_; uint8_t v_isSharedCheck_4439_; 
v_a_4430_ = lean_ctor_get(v___x_4419_, 1);
v_a_4431_ = lean_ctor_get(v___x_4419_, 0);
v_isSharedCheck_4439_ = !lean_is_exclusive(v___x_4419_);
if (v_isSharedCheck_4439_ == 0)
{
v___x_4433_ = v___x_4419_;
v_isShared_4434_ = v_isSharedCheck_4439_;
goto v_resetjp_4432_;
}
else
{
lean_inc(v_a_4430_);
lean_inc(v_a_4431_);
lean_dec(v___x_4419_);
v___x_4433_ = lean_box(0);
v_isShared_4434_ = v_isSharedCheck_4439_;
goto v_resetjp_4432_;
}
v_resetjp_4432_:
{
lean_object* v_log_4435_; lean_object* v___x_4437_; 
v_log_4435_ = lean_ctor_get(v_a_4430_, 0);
lean_inc_ref(v_log_4435_);
lean_dec(v_a_4430_);
if (v_isShared_4434_ == 0)
{
lean_ctor_set(v___x_4433_, 1, v_log_4435_);
v___x_4437_ = v___x_4433_;
goto v_reusejp_4436_;
}
else
{
lean_object* v_reuseFailAlloc_4438_; 
v_reuseFailAlloc_4438_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4438_, 0, v_a_4431_);
lean_ctor_set(v_reuseFailAlloc_4438_, 1, v_log_4435_);
v___x_4437_ = v_reuseFailAlloc_4438_;
goto v_reusejp_4436_;
}
v_reusejp_4436_:
{
return v___x_4437_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___boxed(lean_object* v_self_4440_, lean_object* v_build_4441_, lean_object* v_a_4442_, lean_object* v_a_4443_, lean_object* v_a_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_, lean_object* v_a_4448_){
_start:
{
lean_object* v_res_4449_; 
v_res_4449_ = l_Lake_Package_afterBuildCacheAsync___redArg(v_self_4440_, v_build_4441_, v_a_4442_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_);
lean_dec_ref(v_a_4446_);
lean_dec_ref(v_a_4445_);
lean_dec(v_a_4444_);
lean_dec(v_a_4443_);
return v_res_4449_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync(lean_object* v_00_u03b1_4450_, lean_object* v_self_4451_, lean_object* v_build_4452_, lean_object* v_a_4453_, lean_object* v_a_4454_, lean_object* v_a_4455_, lean_object* v_a_4456_, lean_object* v_a_4457_, lean_object* v_a_4458_){
_start:
{
lean_object* v___x_4460_; 
v___x_4460_ = l_Lake_Package_afterBuildCacheAsync___redArg(v_self_4451_, v_build_4452_, v_a_4453_, v_a_4454_, v_a_4455_, v_a_4456_, v_a_4457_, v_a_4458_);
return v___x_4460_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___boxed(lean_object* v_00_u03b1_4461_, lean_object* v_self_4462_, lean_object* v_build_4463_, lean_object* v_a_4464_, lean_object* v_a_4465_, lean_object* v_a_4466_, lean_object* v_a_4467_, lean_object* v_a_4468_, lean_object* v_a_4469_, lean_object* v_a_4470_){
_start:
{
lean_object* v_res_4471_; 
v_res_4471_ = l_Lake_Package_afterBuildCacheAsync(v_00_u03b1_4461_, v_self_4462_, v_build_4463_, v_a_4464_, v_a_4465_, v_a_4466_, v_a_4467_, v_a_4468_, v_a_4469_);
lean_dec_ref(v_a_4468_);
lean_dec_ref(v_a_4467_);
lean_dec(v_a_4466_);
lean_dec(v_a_4465_);
return v_res_4471_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___lam__0(lean_object* v_build_4472_, uint8_t v_x_4473_, lean_object* v___y_4474_, lean_object* v___y_4475_, lean_object* v___y_4476_, lean_object* v___y_4477_, lean_object* v___y_4478_, lean_object* v___y_4479_){
_start:
{
lean_object* v_log_4481_; uint8_t v_action_4482_; uint8_t v_wantsRebuild_4483_; uint8_t v_canceled_4484_; lean_object* v_buildTime_4485_; lean_object* v___x_4487_; uint8_t v_isShared_4488_; uint8_t v_isSharedCheck_4494_; 
v_log_4481_ = lean_ctor_get(v___y_4479_, 0);
v_action_4482_ = lean_ctor_get_uint8(v___y_4479_, sizeof(void*)*3);
v_wantsRebuild_4483_ = lean_ctor_get_uint8(v___y_4479_, sizeof(void*)*3 + 1);
v_canceled_4484_ = lean_ctor_get_uint8(v___y_4479_, sizeof(void*)*3 + 2);
v_buildTime_4485_ = lean_ctor_get(v___y_4479_, 2);
v_isSharedCheck_4494_ = !lean_is_exclusive(v___y_4479_);
if (v_isSharedCheck_4494_ == 0)
{
lean_object* v_unused_4495_; 
v_unused_4495_ = lean_ctor_get(v___y_4479_, 1);
lean_dec(v_unused_4495_);
v___x_4487_ = v___y_4479_;
v_isShared_4488_ = v_isSharedCheck_4494_;
goto v_resetjp_4486_;
}
else
{
lean_inc(v_buildTime_4485_);
lean_inc(v_log_4481_);
lean_dec(v___y_4479_);
v___x_4487_ = lean_box(0);
v_isShared_4488_ = v_isSharedCheck_4494_;
goto v_resetjp_4486_;
}
v_resetjp_4486_:
{
lean_object* v___x_4489_; lean_object* v___x_4491_; 
v___x_4489_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
if (v_isShared_4488_ == 0)
{
lean_ctor_set(v___x_4487_, 1, v___x_4489_);
v___x_4491_ = v___x_4487_;
goto v_reusejp_4490_;
}
else
{
lean_object* v_reuseFailAlloc_4493_; 
v_reuseFailAlloc_4493_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4493_, 0, v_log_4481_);
lean_ctor_set(v_reuseFailAlloc_4493_, 1, v___x_4489_);
lean_ctor_set(v_reuseFailAlloc_4493_, 2, v_buildTime_4485_);
lean_ctor_set_uint8(v_reuseFailAlloc_4493_, sizeof(void*)*3, v_action_4482_);
lean_ctor_set_uint8(v_reuseFailAlloc_4493_, sizeof(void*)*3 + 1, v_wantsRebuild_4483_);
lean_ctor_set_uint8(v_reuseFailAlloc_4493_, sizeof(void*)*3 + 2, v_canceled_4484_);
v___x_4491_ = v_reuseFailAlloc_4493_;
goto v_reusejp_4490_;
}
v_reusejp_4490_:
{
lean_object* v___x_4492_; 
lean_inc_ref(v___y_4478_);
lean_inc_ref(v___y_4477_);
lean_inc(v___y_4476_);
lean_inc(v___y_4475_);
v___x_4492_ = lean_apply_7(v_build_4472_, v___y_4474_, v___y_4475_, v___y_4476_, v___y_4477_, v___y_4478_, v___x_4491_, lean_box(0));
return v___x_4492_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___lam__0___boxed(lean_object* v_build_4496_, lean_object* v_x_4497_, lean_object* v___y_4498_, lean_object* v___y_4499_, lean_object* v___y_4500_, lean_object* v___y_4501_, lean_object* v___y_4502_, lean_object* v___y_4503_, lean_object* v___y_4504_){
_start:
{
uint8_t v_x_1379__boxed_4505_; lean_object* v_res_4506_; 
v_x_1379__boxed_4505_ = lean_unbox(v_x_4497_);
v_res_4506_ = l_Lake_Package_afterBuildCacheSync___redArg___lam__0(v_build_4496_, v_x_1379__boxed_4505_, v___y_4498_, v___y_4499_, v___y_4500_, v___y_4501_, v___y_4502_, v___y_4503_);
lean_dec_ref(v___y_4502_);
lean_dec_ref(v___y_4501_);
lean_dec(v___y_4500_);
lean_dec(v___y_4499_);
return v_res_4506_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg(lean_object* v_self_4507_, lean_object* v_build_4508_, lean_object* v_a_4509_, lean_object* v_a_4510_, lean_object* v_a_4511_, lean_object* v_a_4512_, lean_object* v_a_4513_, lean_object* v_a_4514_){
_start:
{
lean_object* v_wsIdx_4516_; lean_object* v___x_4517_; uint8_t v___x_4518_; lean_object* v___x_4519_; 
v_wsIdx_4516_ = lean_ctor_get(v_self_4507_, 0);
v___x_4517_ = lean_unsigned_to_nat(0u);
v___x_4518_ = lean_nat_dec_eq(v_wsIdx_4516_, v___x_4517_);
v___x_4519_ = lean_box(0);
if (v___x_4518_ == 0)
{
lean_object* v___f_4520_; lean_object* v___x_4521_; 
v___f_4520_ = lean_alloc_closure((void*)(l_Lake_Package_afterBuildCacheSync___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4520_, 0, v_build_4508_);
lean_inc_ref(v_a_4509_);
v___x_4521_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_4507_, v_a_4509_, v_a_4510_, v_a_4511_, v_a_4512_, v_a_4513_, v_a_4514_);
if (lean_ptr_tag(v___x_4521_) == 0)
{
lean_object* v_a_4522_; lean_object* v_a_4523_; lean_object* v___x_4525_; uint8_t v_isShared_4526_; uint8_t v_isSharedCheck_4532_; 
v_a_4522_ = lean_ctor_get(v___x_4521_, 0);
v_a_4523_ = lean_ctor_get(v___x_4521_, 1);
v_isSharedCheck_4532_ = !lean_is_exclusive(v___x_4521_);
if (v_isSharedCheck_4532_ == 0)
{
v___x_4525_ = v___x_4521_;
v_isShared_4526_ = v_isSharedCheck_4532_;
goto v_resetjp_4524_;
}
else
{
lean_inc(v_a_4523_);
lean_inc(v_a_4522_);
lean_dec(v___x_4521_);
v___x_4525_ = lean_box(0);
v_isShared_4526_ = v_isSharedCheck_4532_;
goto v_resetjp_4524_;
}
v_resetjp_4524_:
{
lean_object* v___x_4527_; lean_object* v___x_4528_; lean_object* v___x_4530_; 
v___x_4527_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_4528_ = l_Lake_Job_mapM___redArg(v___x_4519_, v_a_4522_, v___f_4520_, v___x_4517_, v___x_4518_, v_a_4509_, v_a_4510_, v_a_4511_, v_a_4512_, v_a_4513_, v___x_4527_);
if (v_isShared_4526_ == 0)
{
lean_ctor_set(v___x_4525_, 0, v___x_4528_);
v___x_4530_ = v___x_4525_;
goto v_reusejp_4529_;
}
else
{
lean_object* v_reuseFailAlloc_4531_; 
v_reuseFailAlloc_4531_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4531_, 0, v___x_4528_);
lean_ctor_set(v_reuseFailAlloc_4531_, 1, v_a_4523_);
v___x_4530_ = v_reuseFailAlloc_4531_;
goto v_reusejp_4529_;
}
v_reusejp_4529_:
{
return v___x_4530_;
}
}
}
else
{
lean_object* v_a_4533_; lean_object* v_a_4534_; lean_object* v___x_4536_; uint8_t v_isShared_4537_; uint8_t v_isSharedCheck_4541_; 
lean_dec_ref(v___f_4520_);
lean_dec_ref(v_a_4509_);
v_a_4533_ = lean_ctor_get(v___x_4521_, 0);
v_a_4534_ = lean_ctor_get(v___x_4521_, 1);
v_isSharedCheck_4541_ = !lean_is_exclusive(v___x_4521_);
if (v_isSharedCheck_4541_ == 0)
{
v___x_4536_ = v___x_4521_;
v_isShared_4537_ = v_isSharedCheck_4541_;
goto v_resetjp_4535_;
}
else
{
lean_inc(v_a_4534_);
lean_inc(v_a_4533_);
lean_dec(v___x_4521_);
v___x_4536_ = lean_box(0);
v_isShared_4537_ = v_isSharedCheck_4541_;
goto v_resetjp_4535_;
}
v_resetjp_4535_:
{
lean_object* v___x_4539_; 
if (v_isShared_4537_ == 0)
{
v___x_4539_ = v___x_4536_;
goto v_reusejp_4538_;
}
else
{
lean_object* v_reuseFailAlloc_4540_; 
v_reuseFailAlloc_4540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4540_, 0, v_a_4533_);
lean_ctor_set(v_reuseFailAlloc_4540_, 1, v_a_4534_);
v___x_4539_ = v_reuseFailAlloc_4540_;
goto v_reusejp_4538_;
}
v_reusejp_4538_:
{
return v___x_4539_;
}
}
}
}
else
{
lean_object* v___x_4542_; lean_object* v___x_4543_; lean_object* v___x_4544_; 
lean_dec_ref(v_self_4507_);
v___x_4542_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_4543_ = l_Lake_Job_async___redArg(v___x_4519_, v_build_4508_, v___x_4517_, v___x_4542_, v_a_4509_, v_a_4510_, v_a_4511_, v_a_4512_, v_a_4513_);
v___x_4544_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4544_, 0, v___x_4543_);
lean_ctor_set(v___x_4544_, 1, v_a_4514_);
return v___x_4544_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___boxed(lean_object* v_self_4545_, lean_object* v_build_4546_, lean_object* v_a_4547_, lean_object* v_a_4548_, lean_object* v_a_4549_, lean_object* v_a_4550_, lean_object* v_a_4551_, lean_object* v_a_4552_, lean_object* v_a_4553_){
_start:
{
lean_object* v_res_4554_; 
v_res_4554_ = l_Lake_Package_afterBuildCacheSync___redArg(v_self_4545_, v_build_4546_, v_a_4547_, v_a_4548_, v_a_4549_, v_a_4550_, v_a_4551_, v_a_4552_);
lean_dec_ref(v_a_4551_);
lean_dec_ref(v_a_4550_);
lean_dec(v_a_4549_);
lean_dec(v_a_4548_);
return v_res_4554_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync(lean_object* v_00_u03b1_4555_, lean_object* v_self_4556_, lean_object* v_build_4557_, lean_object* v_a_4558_, lean_object* v_a_4559_, lean_object* v_a_4560_, lean_object* v_a_4561_, lean_object* v_a_4562_, lean_object* v_a_4563_){
_start:
{
lean_object* v___x_4565_; 
v___x_4565_ = l_Lake_Package_afterBuildCacheSync___redArg(v_self_4556_, v_build_4557_, v_a_4558_, v_a_4559_, v_a_4560_, v_a_4561_, v_a_4562_, v_a_4563_);
return v___x_4565_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___boxed(lean_object* v_00_u03b1_4566_, lean_object* v_self_4567_, lean_object* v_build_4568_, lean_object* v_a_4569_, lean_object* v_a_4570_, lean_object* v_a_4571_, lean_object* v_a_4572_, lean_object* v_a_4573_, lean_object* v_a_4574_, lean_object* v_a_4575_){
_start:
{
lean_object* v_res_4576_; 
v_res_4576_ = l_Lake_Package_afterBuildCacheSync(v_00_u03b1_4566_, v_self_4567_, v_build_4568_, v_a_4569_, v_a_4570_, v_a_4571_, v_a_4572_, v_a_4573_, v_a_4574_);
lean_dec_ref(v_a_4573_);
lean_dec_ref(v_a_4572_);
lean_dec(v_a_4571_);
lean_dec(v_a_4570_);
return v_res_4576_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(lean_object* v_k_4577_, lean_object* v_v_4578_, lean_object* v_t_4579_){
_start:
{
if (!lean_is_scalar(v_t_4579_))
{
lean_object* v_size_4580_; lean_object* v_k_4581_; lean_object* v_v_4582_; lean_object* v_l_4583_; lean_object* v_r_4584_; lean_object* v___x_4586_; uint8_t v_isShared_4587_; uint8_t v_isSharedCheck_4846_; 
v_size_4580_ = lean_ctor_get(v_t_4579_, 0);
v_k_4581_ = lean_ctor_get(v_t_4579_, 1);
v_v_4582_ = lean_ctor_get(v_t_4579_, 2);
v_l_4583_ = lean_ctor_get(v_t_4579_, 3);
v_r_4584_ = lean_ctor_get(v_t_4579_, 4);
v_isSharedCheck_4846_ = !lean_is_exclusive(v_t_4579_);
if (v_isSharedCheck_4846_ == 0)
{
v___x_4586_ = v_t_4579_;
v_isShared_4587_ = v_isSharedCheck_4846_;
goto v_resetjp_4585_;
}
else
{
lean_inc(v_r_4584_);
lean_inc(v_l_4583_);
lean_inc(v_v_4582_);
lean_inc(v_k_4581_);
lean_inc(v_size_4580_);
lean_dec(v_t_4579_);
v___x_4586_ = lean_box(0);
v_isShared_4587_ = v_isSharedCheck_4846_;
goto v_resetjp_4585_;
}
v_resetjp_4585_:
{
uint8_t v___x_4588_; 
v___x_4588_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4577_, v_k_4581_);
switch(v___x_4588_)
{
case 0:
{
lean_object* v_impl_4589_; lean_object* v___x_4590_; 
lean_dec(v_size_4580_);
v_impl_4589_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v_k_4577_, v_v_4578_, v_l_4583_);
v___x_4590_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_r_4584_))
{
lean_object* v_size_4591_; lean_object* v_size_4592_; lean_object* v_k_4593_; lean_object* v_v_4594_; lean_object* v_l_4595_; lean_object* v_r_4596_; lean_object* v___x_4597_; lean_object* v___x_4598_; uint8_t v___x_4599_; 
v_size_4591_ = lean_ctor_get(v_r_4584_, 0);
v_size_4592_ = lean_ctor_get(v_impl_4589_, 0);
v_k_4593_ = lean_ctor_get(v_impl_4589_, 1);
v_v_4594_ = lean_ctor_get(v_impl_4589_, 2);
v_l_4595_ = lean_ctor_get(v_impl_4589_, 3);
v_r_4596_ = lean_ctor_get(v_impl_4589_, 4);
lean_inc(v_r_4596_);
v___x_4597_ = lean_unsigned_to_nat(3u);
v___x_4598_ = lean_nat_mul(v___x_4597_, v_size_4591_);
v___x_4599_ = lean_nat_dec_lt(v___x_4598_, v_size_4592_);
lean_dec(v___x_4598_);
if (v___x_4599_ == 0)
{
lean_object* v___x_4600_; lean_object* v___x_4601_; lean_object* v___x_4603_; 
lean_dec(v_r_4596_);
v___x_4600_ = lean_nat_add(v___x_4590_, v_size_4592_);
v___x_4601_ = lean_nat_add(v___x_4600_, v_size_4591_);
lean_dec(v___x_4600_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 3, v_impl_4589_);
lean_ctor_set(v___x_4586_, 0, v___x_4601_);
v___x_4603_ = v___x_4586_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4604_; 
v_reuseFailAlloc_4604_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4604_, 0, v___x_4601_);
lean_ctor_set(v_reuseFailAlloc_4604_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4604_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4604_, 3, v_impl_4589_);
lean_ctor_set(v_reuseFailAlloc_4604_, 4, v_r_4584_);
v___x_4603_ = v_reuseFailAlloc_4604_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
return v___x_4603_;
}
}
else
{
lean_object* v___x_4606_; uint8_t v_isShared_4607_; uint8_t v_isSharedCheck_4661_; 
lean_inc(v_l_4595_);
lean_inc(v_v_4594_);
lean_inc(v_k_4593_);
lean_inc(v_size_4592_);
v_isSharedCheck_4661_ = !lean_is_exclusive(v_impl_4589_);
if (v_isSharedCheck_4661_ == 0)
{
lean_object* v_unused_4662_; lean_object* v_unused_4663_; lean_object* v_unused_4664_; lean_object* v_unused_4665_; lean_object* v_unused_4666_; 
v_unused_4662_ = lean_ctor_get(v_impl_4589_, 4);
lean_dec(v_unused_4662_);
v_unused_4663_ = lean_ctor_get(v_impl_4589_, 3);
lean_dec(v_unused_4663_);
v_unused_4664_ = lean_ctor_get(v_impl_4589_, 2);
lean_dec(v_unused_4664_);
v_unused_4665_ = lean_ctor_get(v_impl_4589_, 1);
lean_dec(v_unused_4665_);
v_unused_4666_ = lean_ctor_get(v_impl_4589_, 0);
lean_dec(v_unused_4666_);
v___x_4606_ = v_impl_4589_;
v_isShared_4607_ = v_isSharedCheck_4661_;
goto v_resetjp_4605_;
}
else
{
lean_dec(v_impl_4589_);
v___x_4606_ = lean_box(0);
v_isShared_4607_ = v_isSharedCheck_4661_;
goto v_resetjp_4605_;
}
v_resetjp_4605_:
{
lean_object* v_size_4608_; lean_object* v_size_4609_; lean_object* v_k_4610_; lean_object* v_v_4611_; lean_object* v_l_4612_; lean_object* v_r_4613_; lean_object* v___x_4614_; lean_object* v___x_4615_; uint8_t v___x_4616_; 
v_size_4608_ = lean_ctor_get(v_l_4595_, 0);
v_size_4609_ = lean_ctor_get(v_r_4596_, 0);
v_k_4610_ = lean_ctor_get(v_r_4596_, 1);
v_v_4611_ = lean_ctor_get(v_r_4596_, 2);
v_l_4612_ = lean_ctor_get(v_r_4596_, 3);
v_r_4613_ = lean_ctor_get(v_r_4596_, 4);
v___x_4614_ = lean_unsigned_to_nat(2u);
v___x_4615_ = lean_nat_mul(v___x_4614_, v_size_4608_);
v___x_4616_ = lean_nat_dec_lt(v_size_4609_, v___x_4615_);
lean_dec(v___x_4615_);
if (v___x_4616_ == 0)
{
lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4645_; 
lean_inc(v_r_4613_);
lean_inc(v_l_4612_);
lean_inc(v_v_4611_);
lean_inc(v_k_4610_);
v_isSharedCheck_4645_ = !lean_is_exclusive(v_r_4596_);
if (v_isSharedCheck_4645_ == 0)
{
lean_object* v_unused_4646_; lean_object* v_unused_4647_; lean_object* v_unused_4648_; lean_object* v_unused_4649_; lean_object* v_unused_4650_; 
v_unused_4646_ = lean_ctor_get(v_r_4596_, 4);
lean_dec(v_unused_4646_);
v_unused_4647_ = lean_ctor_get(v_r_4596_, 3);
lean_dec(v_unused_4647_);
v_unused_4648_ = lean_ctor_get(v_r_4596_, 2);
lean_dec(v_unused_4648_);
v_unused_4649_ = lean_ctor_get(v_r_4596_, 1);
lean_dec(v_unused_4649_);
v_unused_4650_ = lean_ctor_get(v_r_4596_, 0);
lean_dec(v_unused_4650_);
v___x_4618_ = v_r_4596_;
v_isShared_4619_ = v_isSharedCheck_4645_;
goto v_resetjp_4617_;
}
else
{
lean_dec(v_r_4596_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4645_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___y_4623_; lean_object* v___y_4624_; lean_object* v___y_4625_; lean_object* v___x_4633_; lean_object* v___y_4635_; 
v___x_4620_ = lean_nat_add(v___x_4590_, v_size_4592_);
lean_dec(v_size_4592_);
v___x_4621_ = lean_nat_add(v___x_4620_, v_size_4591_);
lean_dec(v___x_4620_);
v___x_4633_ = lean_nat_add(v___x_4590_, v_size_4608_);
if (!lean_is_scalar(v_l_4612_))
{
lean_object* v_size_4643_; 
v_size_4643_ = lean_ctor_get(v_l_4612_, 0);
lean_inc(v_size_4643_);
v___y_4635_ = v_size_4643_;
goto v___jp_4634_;
}
else
{
lean_object* v___x_4644_; 
v___x_4644_ = lean_unsigned_to_nat(0u);
v___y_4635_ = v___x_4644_;
goto v___jp_4634_;
}
v___jp_4622_:
{
lean_object* v___x_4626_; lean_object* v___x_4628_; 
v___x_4626_ = lean_nat_add(v___y_4623_, v___y_4625_);
lean_dec(v___y_4625_);
lean_dec(v___y_4623_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_r_4584_);
lean_ctor_set(v___x_4618_, 3, v_r_4613_);
lean_ctor_set(v___x_4618_, 2, v_v_4582_);
lean_ctor_set(v___x_4618_, 1, v_k_4581_);
lean_ctor_set(v___x_4618_, 0, v___x_4626_);
v___x_4628_ = v___x_4618_;
goto v_reusejp_4627_;
}
else
{
lean_object* v_reuseFailAlloc_4632_; 
v_reuseFailAlloc_4632_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4632_, 0, v___x_4626_);
lean_ctor_set(v_reuseFailAlloc_4632_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4632_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4632_, 3, v_r_4613_);
lean_ctor_set(v_reuseFailAlloc_4632_, 4, v_r_4584_);
v___x_4628_ = v_reuseFailAlloc_4632_;
goto v_reusejp_4627_;
}
v_reusejp_4627_:
{
lean_object* v___x_4630_; 
if (v_isShared_4607_ == 0)
{
lean_ctor_set(v___x_4606_, 4, v___x_4628_);
lean_ctor_set(v___x_4606_, 3, v___y_4624_);
lean_ctor_set(v___x_4606_, 2, v_v_4611_);
lean_ctor_set(v___x_4606_, 1, v_k_4610_);
lean_ctor_set(v___x_4606_, 0, v___x_4621_);
v___x_4630_ = v___x_4606_;
goto v_reusejp_4629_;
}
else
{
lean_object* v_reuseFailAlloc_4631_; 
v_reuseFailAlloc_4631_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4631_, 0, v___x_4621_);
lean_ctor_set(v_reuseFailAlloc_4631_, 1, v_k_4610_);
lean_ctor_set(v_reuseFailAlloc_4631_, 2, v_v_4611_);
lean_ctor_set(v_reuseFailAlloc_4631_, 3, v___y_4624_);
lean_ctor_set(v_reuseFailAlloc_4631_, 4, v___x_4628_);
v___x_4630_ = v_reuseFailAlloc_4631_;
goto v_reusejp_4629_;
}
v_reusejp_4629_:
{
return v___x_4630_;
}
}
}
v___jp_4634_:
{
lean_object* v___x_4636_; lean_object* v___x_4638_; 
v___x_4636_ = lean_nat_add(v___x_4633_, v___y_4635_);
lean_dec(v___y_4635_);
lean_dec(v___x_4633_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_l_4612_);
lean_ctor_set(v___x_4586_, 3, v_l_4595_);
lean_ctor_set(v___x_4586_, 2, v_v_4594_);
lean_ctor_set(v___x_4586_, 1, v_k_4593_);
lean_ctor_set(v___x_4586_, 0, v___x_4636_);
v___x_4638_ = v___x_4586_;
goto v_reusejp_4637_;
}
else
{
lean_object* v_reuseFailAlloc_4642_; 
v_reuseFailAlloc_4642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4642_, 0, v___x_4636_);
lean_ctor_set(v_reuseFailAlloc_4642_, 1, v_k_4593_);
lean_ctor_set(v_reuseFailAlloc_4642_, 2, v_v_4594_);
lean_ctor_set(v_reuseFailAlloc_4642_, 3, v_l_4595_);
lean_ctor_set(v_reuseFailAlloc_4642_, 4, v_l_4612_);
v___x_4638_ = v_reuseFailAlloc_4642_;
goto v_reusejp_4637_;
}
v_reusejp_4637_:
{
lean_object* v___x_4639_; 
v___x_4639_ = lean_nat_add(v___x_4590_, v_size_4591_);
if (!lean_is_scalar(v_r_4613_))
{
lean_object* v_size_4640_; 
v_size_4640_ = lean_ctor_get(v_r_4613_, 0);
lean_inc(v_size_4640_);
v___y_4623_ = v___x_4639_;
v___y_4624_ = v___x_4638_;
v___y_4625_ = v_size_4640_;
goto v___jp_4622_;
}
else
{
lean_object* v___x_4641_; 
v___x_4641_ = lean_unsigned_to_nat(0u);
v___y_4623_ = v___x_4639_;
v___y_4624_ = v___x_4638_;
v___y_4625_ = v___x_4641_;
goto v___jp_4622_;
}
}
}
}
}
else
{
lean_object* v___x_4651_; lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___x_4654_; lean_object* v___x_4656_; 
v___x_4651_ = lean_nat_add(v___x_4590_, v_size_4592_);
lean_dec(v_size_4592_);
v___x_4652_ = lean_nat_add(v___x_4651_, v_size_4591_);
lean_dec(v___x_4651_);
v___x_4653_ = lean_nat_add(v___x_4590_, v_size_4591_);
v___x_4654_ = lean_nat_add(v___x_4653_, v_size_4609_);
lean_dec(v___x_4653_);
if (v_isShared_4607_ == 0)
{
lean_ctor_set(v___x_4606_, 4, v_r_4584_);
lean_ctor_set(v___x_4606_, 3, v_r_4596_);
lean_ctor_set(v___x_4606_, 2, v_v_4582_);
lean_ctor_set(v___x_4606_, 1, v_k_4581_);
lean_ctor_set(v___x_4606_, 0, v___x_4654_);
v___x_4656_ = v___x_4606_;
goto v_reusejp_4655_;
}
else
{
lean_object* v_reuseFailAlloc_4660_; 
v_reuseFailAlloc_4660_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4660_, 0, v___x_4654_);
lean_ctor_set(v_reuseFailAlloc_4660_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4660_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4660_, 3, v_r_4596_);
lean_ctor_set(v_reuseFailAlloc_4660_, 4, v_r_4584_);
v___x_4656_ = v_reuseFailAlloc_4660_;
goto v_reusejp_4655_;
}
v_reusejp_4655_:
{
lean_object* v___x_4658_; 
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v___x_4656_);
lean_ctor_set(v___x_4586_, 3, v_l_4595_);
lean_ctor_set(v___x_4586_, 2, v_v_4594_);
lean_ctor_set(v___x_4586_, 1, v_k_4593_);
lean_ctor_set(v___x_4586_, 0, v___x_4652_);
v___x_4658_ = v___x_4586_;
goto v_reusejp_4657_;
}
else
{
lean_object* v_reuseFailAlloc_4659_; 
v_reuseFailAlloc_4659_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4659_, 0, v___x_4652_);
lean_ctor_set(v_reuseFailAlloc_4659_, 1, v_k_4593_);
lean_ctor_set(v_reuseFailAlloc_4659_, 2, v_v_4594_);
lean_ctor_set(v_reuseFailAlloc_4659_, 3, v_l_4595_);
lean_ctor_set(v_reuseFailAlloc_4659_, 4, v___x_4656_);
v___x_4658_ = v_reuseFailAlloc_4659_;
goto v_reusejp_4657_;
}
v_reusejp_4657_:
{
return v___x_4658_;
}
}
}
}
}
}
else
{
lean_object* v_l_4667_; 
v_l_4667_ = lean_ctor_get(v_impl_4589_, 3);
if (!lean_is_scalar(v_l_4667_))
{
lean_object* v_r_4668_; lean_object* v_k_4669_; lean_object* v_v_4670_; lean_object* v___x_4672_; uint8_t v_isShared_4673_; uint8_t v_isSharedCheck_4681_; 
lean_inc_ref(v_l_4667_);
v_r_4668_ = lean_ctor_get(v_impl_4589_, 4);
v_k_4669_ = lean_ctor_get(v_impl_4589_, 1);
v_v_4670_ = lean_ctor_get(v_impl_4589_, 2);
v_isSharedCheck_4681_ = !lean_is_exclusive(v_impl_4589_);
if (v_isSharedCheck_4681_ == 0)
{
lean_object* v_unused_4682_; lean_object* v_unused_4683_; 
v_unused_4682_ = lean_ctor_get(v_impl_4589_, 3);
lean_dec(v_unused_4682_);
v_unused_4683_ = lean_ctor_get(v_impl_4589_, 0);
lean_dec(v_unused_4683_);
v___x_4672_ = v_impl_4589_;
v_isShared_4673_ = v_isSharedCheck_4681_;
goto v_resetjp_4671_;
}
else
{
lean_inc(v_r_4668_);
lean_inc(v_v_4670_);
lean_inc(v_k_4669_);
lean_dec(v_impl_4589_);
v___x_4672_ = lean_box(0);
v_isShared_4673_ = v_isSharedCheck_4681_;
goto v_resetjp_4671_;
}
v_resetjp_4671_:
{
lean_object* v___x_4674_; lean_object* v___x_4676_; 
v___x_4674_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4668_);
if (v_isShared_4673_ == 0)
{
lean_ctor_set(v___x_4672_, 3, v_r_4668_);
lean_ctor_set(v___x_4672_, 2, v_v_4582_);
lean_ctor_set(v___x_4672_, 1, v_k_4581_);
lean_ctor_set(v___x_4672_, 0, v___x_4590_);
v___x_4676_ = v___x_4672_;
goto v_reusejp_4675_;
}
else
{
lean_object* v_reuseFailAlloc_4680_; 
v_reuseFailAlloc_4680_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4680_, 0, v___x_4590_);
lean_ctor_set(v_reuseFailAlloc_4680_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4680_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4680_, 3, v_r_4668_);
lean_ctor_set(v_reuseFailAlloc_4680_, 4, v_r_4668_);
v___x_4676_ = v_reuseFailAlloc_4680_;
goto v_reusejp_4675_;
}
v_reusejp_4675_:
{
lean_object* v___x_4678_; 
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v___x_4676_);
lean_ctor_set(v___x_4586_, 3, v_l_4667_);
lean_ctor_set(v___x_4586_, 2, v_v_4670_);
lean_ctor_set(v___x_4586_, 1, v_k_4669_);
lean_ctor_set(v___x_4586_, 0, v___x_4674_);
v___x_4678_ = v___x_4586_;
goto v_reusejp_4677_;
}
else
{
lean_object* v_reuseFailAlloc_4679_; 
v_reuseFailAlloc_4679_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4679_, 0, v___x_4674_);
lean_ctor_set(v_reuseFailAlloc_4679_, 1, v_k_4669_);
lean_ctor_set(v_reuseFailAlloc_4679_, 2, v_v_4670_);
lean_ctor_set(v_reuseFailAlloc_4679_, 3, v_l_4667_);
lean_ctor_set(v_reuseFailAlloc_4679_, 4, v___x_4676_);
v___x_4678_ = v_reuseFailAlloc_4679_;
goto v_reusejp_4677_;
}
v_reusejp_4677_:
{
return v___x_4678_;
}
}
}
}
else
{
lean_object* v_r_4684_; 
v_r_4684_ = lean_ctor_get(v_impl_4589_, 4);
lean_inc(v_r_4684_);
if (!lean_is_scalar(v_r_4684_))
{
lean_object* v_k_4685_; lean_object* v_v_4686_; lean_object* v___x_4688_; uint8_t v_isShared_4689_; uint8_t v_isSharedCheck_4709_; 
lean_inc(v_l_4667_);
v_k_4685_ = lean_ctor_get(v_impl_4589_, 1);
v_v_4686_ = lean_ctor_get(v_impl_4589_, 2);
v_isSharedCheck_4709_ = !lean_is_exclusive(v_impl_4589_);
if (v_isSharedCheck_4709_ == 0)
{
lean_object* v_unused_4710_; lean_object* v_unused_4711_; lean_object* v_unused_4712_; 
v_unused_4710_ = lean_ctor_get(v_impl_4589_, 4);
lean_dec(v_unused_4710_);
v_unused_4711_ = lean_ctor_get(v_impl_4589_, 3);
lean_dec(v_unused_4711_);
v_unused_4712_ = lean_ctor_get(v_impl_4589_, 0);
lean_dec(v_unused_4712_);
v___x_4688_ = v_impl_4589_;
v_isShared_4689_ = v_isSharedCheck_4709_;
goto v_resetjp_4687_;
}
else
{
lean_inc(v_v_4686_);
lean_inc(v_k_4685_);
lean_dec(v_impl_4589_);
v___x_4688_ = lean_box(0);
v_isShared_4689_ = v_isSharedCheck_4709_;
goto v_resetjp_4687_;
}
v_resetjp_4687_:
{
lean_object* v_k_4690_; lean_object* v_v_4691_; lean_object* v___x_4693_; uint8_t v_isShared_4694_; uint8_t v_isSharedCheck_4705_; 
v_k_4690_ = lean_ctor_get(v_r_4684_, 1);
v_v_4691_ = lean_ctor_get(v_r_4684_, 2);
v_isSharedCheck_4705_ = !lean_is_exclusive(v_r_4684_);
if (v_isSharedCheck_4705_ == 0)
{
lean_object* v_unused_4706_; lean_object* v_unused_4707_; lean_object* v_unused_4708_; 
v_unused_4706_ = lean_ctor_get(v_r_4684_, 4);
lean_dec(v_unused_4706_);
v_unused_4707_ = lean_ctor_get(v_r_4684_, 3);
lean_dec(v_unused_4707_);
v_unused_4708_ = lean_ctor_get(v_r_4684_, 0);
lean_dec(v_unused_4708_);
v___x_4693_ = v_r_4684_;
v_isShared_4694_ = v_isSharedCheck_4705_;
goto v_resetjp_4692_;
}
else
{
lean_inc(v_v_4691_);
lean_inc(v_k_4690_);
lean_dec(v_r_4684_);
v___x_4693_ = lean_box(0);
v_isShared_4694_ = v_isSharedCheck_4705_;
goto v_resetjp_4692_;
}
v_resetjp_4692_:
{
lean_object* v___x_4695_; lean_object* v___x_4697_; 
v___x_4695_ = lean_unsigned_to_nat(3u);
if (v_isShared_4694_ == 0)
{
lean_ctor_set(v___x_4693_, 4, v_l_4667_);
lean_ctor_set(v___x_4693_, 3, v_l_4667_);
lean_ctor_set(v___x_4693_, 2, v_v_4686_);
lean_ctor_set(v___x_4693_, 1, v_k_4685_);
lean_ctor_set(v___x_4693_, 0, v___x_4590_);
v___x_4697_ = v___x_4693_;
goto v_reusejp_4696_;
}
else
{
lean_object* v_reuseFailAlloc_4704_; 
v_reuseFailAlloc_4704_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4704_, 0, v___x_4590_);
lean_ctor_set(v_reuseFailAlloc_4704_, 1, v_k_4685_);
lean_ctor_set(v_reuseFailAlloc_4704_, 2, v_v_4686_);
lean_ctor_set(v_reuseFailAlloc_4704_, 3, v_l_4667_);
lean_ctor_set(v_reuseFailAlloc_4704_, 4, v_l_4667_);
v___x_4697_ = v_reuseFailAlloc_4704_;
goto v_reusejp_4696_;
}
v_reusejp_4696_:
{
lean_object* v___x_4699_; 
if (v_isShared_4689_ == 0)
{
lean_ctor_set(v___x_4688_, 4, v_l_4667_);
lean_ctor_set(v___x_4688_, 2, v_v_4582_);
lean_ctor_set(v___x_4688_, 1, v_k_4581_);
lean_ctor_set(v___x_4688_, 0, v___x_4590_);
v___x_4699_ = v___x_4688_;
goto v_reusejp_4698_;
}
else
{
lean_object* v_reuseFailAlloc_4703_; 
v_reuseFailAlloc_4703_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4703_, 0, v___x_4590_);
lean_ctor_set(v_reuseFailAlloc_4703_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4703_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4703_, 3, v_l_4667_);
lean_ctor_set(v_reuseFailAlloc_4703_, 4, v_l_4667_);
v___x_4699_ = v_reuseFailAlloc_4703_;
goto v_reusejp_4698_;
}
v_reusejp_4698_:
{
lean_object* v___x_4701_; 
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v___x_4699_);
lean_ctor_set(v___x_4586_, 3, v___x_4697_);
lean_ctor_set(v___x_4586_, 2, v_v_4691_);
lean_ctor_set(v___x_4586_, 1, v_k_4690_);
lean_ctor_set(v___x_4586_, 0, v___x_4695_);
v___x_4701_ = v___x_4586_;
goto v_reusejp_4700_;
}
else
{
lean_object* v_reuseFailAlloc_4702_; 
v_reuseFailAlloc_4702_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4702_, 0, v___x_4695_);
lean_ctor_set(v_reuseFailAlloc_4702_, 1, v_k_4690_);
lean_ctor_set(v_reuseFailAlloc_4702_, 2, v_v_4691_);
lean_ctor_set(v_reuseFailAlloc_4702_, 3, v___x_4697_);
lean_ctor_set(v_reuseFailAlloc_4702_, 4, v___x_4699_);
v___x_4701_ = v_reuseFailAlloc_4702_;
goto v_reusejp_4700_;
}
v_reusejp_4700_:
{
return v___x_4701_;
}
}
}
}
}
}
else
{
lean_object* v___x_4713_; lean_object* v___x_4715_; 
v___x_4713_ = lean_unsigned_to_nat(2u);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_r_4684_);
lean_ctor_set(v___x_4586_, 3, v_impl_4589_);
lean_ctor_set(v___x_4586_, 0, v___x_4713_);
v___x_4715_ = v___x_4586_;
goto v_reusejp_4714_;
}
else
{
lean_object* v_reuseFailAlloc_4716_; 
v_reuseFailAlloc_4716_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4716_, 0, v___x_4713_);
lean_ctor_set(v_reuseFailAlloc_4716_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4716_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4716_, 3, v_impl_4589_);
lean_ctor_set(v_reuseFailAlloc_4716_, 4, v_r_4684_);
v___x_4715_ = v_reuseFailAlloc_4716_;
goto v_reusejp_4714_;
}
v_reusejp_4714_:
{
return v___x_4715_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4718_; 
lean_dec(v_v_4582_);
lean_dec(v_k_4581_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 2, v_v_4578_);
lean_ctor_set(v___x_4586_, 1, v_k_4577_);
v___x_4718_ = v___x_4586_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4719_; 
v_reuseFailAlloc_4719_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4719_, 0, v_size_4580_);
lean_ctor_set(v_reuseFailAlloc_4719_, 1, v_k_4577_);
lean_ctor_set(v_reuseFailAlloc_4719_, 2, v_v_4578_);
lean_ctor_set(v_reuseFailAlloc_4719_, 3, v_l_4583_);
lean_ctor_set(v_reuseFailAlloc_4719_, 4, v_r_4584_);
v___x_4718_ = v_reuseFailAlloc_4719_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
return v___x_4718_;
}
}
case 2:
{
lean_object* v_impl_4720_; lean_object* v___x_4721_; 
lean_dec(v_size_4580_);
v_impl_4720_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v_k_4577_, v_v_4578_, v_r_4584_);
v___x_4721_ = lean_unsigned_to_nat(1u);
if (!lean_is_scalar(v_l_4583_))
{
lean_object* v_size_4722_; lean_object* v_size_4723_; lean_object* v_k_4724_; lean_object* v_v_4725_; lean_object* v_l_4726_; lean_object* v_r_4727_; lean_object* v___x_4728_; lean_object* v___x_4729_; uint8_t v___x_4730_; 
v_size_4722_ = lean_ctor_get(v_l_4583_, 0);
v_size_4723_ = lean_ctor_get(v_impl_4720_, 0);
v_k_4724_ = lean_ctor_get(v_impl_4720_, 1);
v_v_4725_ = lean_ctor_get(v_impl_4720_, 2);
v_l_4726_ = lean_ctor_get(v_impl_4720_, 3);
lean_inc(v_l_4726_);
v_r_4727_ = lean_ctor_get(v_impl_4720_, 4);
v___x_4728_ = lean_unsigned_to_nat(3u);
v___x_4729_ = lean_nat_mul(v___x_4728_, v_size_4722_);
v___x_4730_ = lean_nat_dec_lt(v___x_4729_, v_size_4723_);
lean_dec(v___x_4729_);
if (v___x_4730_ == 0)
{
lean_object* v___x_4731_; lean_object* v___x_4732_; lean_object* v___x_4734_; 
lean_dec(v_l_4726_);
v___x_4731_ = lean_nat_add(v___x_4721_, v_size_4722_);
v___x_4732_ = lean_nat_add(v___x_4731_, v_size_4723_);
lean_dec(v___x_4731_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_impl_4720_);
lean_ctor_set(v___x_4586_, 0, v___x_4732_);
v___x_4734_ = v___x_4586_;
goto v_reusejp_4733_;
}
else
{
lean_object* v_reuseFailAlloc_4735_; 
v_reuseFailAlloc_4735_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4735_, 0, v___x_4732_);
lean_ctor_set(v_reuseFailAlloc_4735_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4735_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4735_, 3, v_l_4583_);
lean_ctor_set(v_reuseFailAlloc_4735_, 4, v_impl_4720_);
v___x_4734_ = v_reuseFailAlloc_4735_;
goto v_reusejp_4733_;
}
v_reusejp_4733_:
{
return v___x_4734_;
}
}
else
{
lean_object* v___x_4737_; uint8_t v_isShared_4738_; uint8_t v_isSharedCheck_4790_; 
lean_inc(v_r_4727_);
lean_inc(v_v_4725_);
lean_inc(v_k_4724_);
lean_inc(v_size_4723_);
v_isSharedCheck_4790_ = !lean_is_exclusive(v_impl_4720_);
if (v_isSharedCheck_4790_ == 0)
{
lean_object* v_unused_4791_; lean_object* v_unused_4792_; lean_object* v_unused_4793_; lean_object* v_unused_4794_; lean_object* v_unused_4795_; 
v_unused_4791_ = lean_ctor_get(v_impl_4720_, 4);
lean_dec(v_unused_4791_);
v_unused_4792_ = lean_ctor_get(v_impl_4720_, 3);
lean_dec(v_unused_4792_);
v_unused_4793_ = lean_ctor_get(v_impl_4720_, 2);
lean_dec(v_unused_4793_);
v_unused_4794_ = lean_ctor_get(v_impl_4720_, 1);
lean_dec(v_unused_4794_);
v_unused_4795_ = lean_ctor_get(v_impl_4720_, 0);
lean_dec(v_unused_4795_);
v___x_4737_ = v_impl_4720_;
v_isShared_4738_ = v_isSharedCheck_4790_;
goto v_resetjp_4736_;
}
else
{
lean_dec(v_impl_4720_);
v___x_4737_ = lean_box(0);
v_isShared_4738_ = v_isSharedCheck_4790_;
goto v_resetjp_4736_;
}
v_resetjp_4736_:
{
lean_object* v_size_4739_; lean_object* v_k_4740_; lean_object* v_v_4741_; lean_object* v_l_4742_; lean_object* v_r_4743_; lean_object* v_size_4744_; lean_object* v___x_4745_; lean_object* v___x_4746_; uint8_t v___x_4747_; 
v_size_4739_ = lean_ctor_get(v_l_4726_, 0);
v_k_4740_ = lean_ctor_get(v_l_4726_, 1);
v_v_4741_ = lean_ctor_get(v_l_4726_, 2);
v_l_4742_ = lean_ctor_get(v_l_4726_, 3);
v_r_4743_ = lean_ctor_get(v_l_4726_, 4);
v_size_4744_ = lean_ctor_get(v_r_4727_, 0);
v___x_4745_ = lean_unsigned_to_nat(2u);
v___x_4746_ = lean_nat_mul(v___x_4745_, v_size_4744_);
v___x_4747_ = lean_nat_dec_lt(v_size_4739_, v___x_4746_);
lean_dec(v___x_4746_);
if (v___x_4747_ == 0)
{
lean_object* v___x_4749_; uint8_t v_isShared_4750_; uint8_t v_isSharedCheck_4775_; 
lean_inc(v_r_4743_);
lean_inc(v_l_4742_);
lean_inc(v_v_4741_);
lean_inc(v_k_4740_);
v_isSharedCheck_4775_ = !lean_is_exclusive(v_l_4726_);
if (v_isSharedCheck_4775_ == 0)
{
lean_object* v_unused_4776_; lean_object* v_unused_4777_; lean_object* v_unused_4778_; lean_object* v_unused_4779_; lean_object* v_unused_4780_; 
v_unused_4776_ = lean_ctor_get(v_l_4726_, 4);
lean_dec(v_unused_4776_);
v_unused_4777_ = lean_ctor_get(v_l_4726_, 3);
lean_dec(v_unused_4777_);
v_unused_4778_ = lean_ctor_get(v_l_4726_, 2);
lean_dec(v_unused_4778_);
v_unused_4779_ = lean_ctor_get(v_l_4726_, 1);
lean_dec(v_unused_4779_);
v_unused_4780_ = lean_ctor_get(v_l_4726_, 0);
lean_dec(v_unused_4780_);
v___x_4749_ = v_l_4726_;
v_isShared_4750_ = v_isSharedCheck_4775_;
goto v_resetjp_4748_;
}
else
{
lean_dec(v_l_4726_);
v___x_4749_ = lean_box(0);
v_isShared_4750_ = v_isSharedCheck_4775_;
goto v_resetjp_4748_;
}
v_resetjp_4748_:
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___y_4754_; lean_object* v___y_4755_; lean_object* v___y_4756_; lean_object* v___y_4765_; 
v___x_4751_ = lean_nat_add(v___x_4721_, v_size_4722_);
v___x_4752_ = lean_nat_add(v___x_4751_, v_size_4723_);
lean_dec(v_size_4723_);
if (!lean_is_scalar(v_l_4742_))
{
lean_object* v_size_4773_; 
v_size_4773_ = lean_ctor_get(v_l_4742_, 0);
lean_inc(v_size_4773_);
v___y_4765_ = v_size_4773_;
goto v___jp_4764_;
}
else
{
lean_object* v___x_4774_; 
v___x_4774_ = lean_unsigned_to_nat(0u);
v___y_4765_ = v___x_4774_;
goto v___jp_4764_;
}
v___jp_4753_:
{
lean_object* v___x_4757_; lean_object* v___x_4759_; 
v___x_4757_ = lean_nat_add(v___y_4755_, v___y_4756_);
lean_dec(v___y_4756_);
lean_dec(v___y_4755_);
if (v_isShared_4750_ == 0)
{
lean_ctor_set(v___x_4749_, 4, v_r_4727_);
lean_ctor_set(v___x_4749_, 3, v_r_4743_);
lean_ctor_set(v___x_4749_, 2, v_v_4725_);
lean_ctor_set(v___x_4749_, 1, v_k_4724_);
lean_ctor_set(v___x_4749_, 0, v___x_4757_);
v___x_4759_ = v___x_4749_;
goto v_reusejp_4758_;
}
else
{
lean_object* v_reuseFailAlloc_4763_; 
v_reuseFailAlloc_4763_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4763_, 0, v___x_4757_);
lean_ctor_set(v_reuseFailAlloc_4763_, 1, v_k_4724_);
lean_ctor_set(v_reuseFailAlloc_4763_, 2, v_v_4725_);
lean_ctor_set(v_reuseFailAlloc_4763_, 3, v_r_4743_);
lean_ctor_set(v_reuseFailAlloc_4763_, 4, v_r_4727_);
v___x_4759_ = v_reuseFailAlloc_4763_;
goto v_reusejp_4758_;
}
v_reusejp_4758_:
{
lean_object* v___x_4761_; 
if (v_isShared_4738_ == 0)
{
lean_ctor_set(v___x_4737_, 4, v___x_4759_);
lean_ctor_set(v___x_4737_, 3, v___y_4754_);
lean_ctor_set(v___x_4737_, 2, v_v_4741_);
lean_ctor_set(v___x_4737_, 1, v_k_4740_);
lean_ctor_set(v___x_4737_, 0, v___x_4752_);
v___x_4761_ = v___x_4737_;
goto v_reusejp_4760_;
}
else
{
lean_object* v_reuseFailAlloc_4762_; 
v_reuseFailAlloc_4762_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4762_, 0, v___x_4752_);
lean_ctor_set(v_reuseFailAlloc_4762_, 1, v_k_4740_);
lean_ctor_set(v_reuseFailAlloc_4762_, 2, v_v_4741_);
lean_ctor_set(v_reuseFailAlloc_4762_, 3, v___y_4754_);
lean_ctor_set(v_reuseFailAlloc_4762_, 4, v___x_4759_);
v___x_4761_ = v_reuseFailAlloc_4762_;
goto v_reusejp_4760_;
}
v_reusejp_4760_:
{
return v___x_4761_;
}
}
}
v___jp_4764_:
{
lean_object* v___x_4766_; lean_object* v___x_4768_; 
v___x_4766_ = lean_nat_add(v___x_4751_, v___y_4765_);
lean_dec(v___y_4765_);
lean_dec(v___x_4751_);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_l_4742_);
lean_ctor_set(v___x_4586_, 0, v___x_4766_);
v___x_4768_ = v___x_4586_;
goto v_reusejp_4767_;
}
else
{
lean_object* v_reuseFailAlloc_4772_; 
v_reuseFailAlloc_4772_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4772_, 0, v___x_4766_);
lean_ctor_set(v_reuseFailAlloc_4772_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4772_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4772_, 3, v_l_4583_);
lean_ctor_set(v_reuseFailAlloc_4772_, 4, v_l_4742_);
v___x_4768_ = v_reuseFailAlloc_4772_;
goto v_reusejp_4767_;
}
v_reusejp_4767_:
{
lean_object* v___x_4769_; 
v___x_4769_ = lean_nat_add(v___x_4721_, v_size_4744_);
if (!lean_is_scalar(v_r_4743_))
{
lean_object* v_size_4770_; 
v_size_4770_ = lean_ctor_get(v_r_4743_, 0);
lean_inc(v_size_4770_);
v___y_4754_ = v___x_4768_;
v___y_4755_ = v___x_4769_;
v___y_4756_ = v_size_4770_;
goto v___jp_4753_;
}
else
{
lean_object* v___x_4771_; 
v___x_4771_ = lean_unsigned_to_nat(0u);
v___y_4754_ = v___x_4768_;
v___y_4755_ = v___x_4769_;
v___y_4756_ = v___x_4771_;
goto v___jp_4753_;
}
}
}
}
}
else
{
lean_object* v___x_4781_; lean_object* v___x_4782_; lean_object* v___x_4783_; lean_object* v___x_4785_; 
v___x_4781_ = lean_nat_add(v___x_4721_, v_size_4722_);
v___x_4782_ = lean_nat_add(v___x_4781_, v_size_4723_);
lean_dec(v_size_4723_);
v___x_4783_ = lean_nat_add(v___x_4781_, v_size_4739_);
lean_dec(v___x_4781_);
if (v_isShared_4738_ == 0)
{
lean_ctor_set(v___x_4737_, 4, v_l_4726_);
lean_ctor_set(v___x_4737_, 3, v_l_4583_);
lean_ctor_set(v___x_4737_, 2, v_v_4582_);
lean_ctor_set(v___x_4737_, 1, v_k_4581_);
lean_ctor_set(v___x_4737_, 0, v___x_4783_);
v___x_4785_ = v___x_4737_;
goto v_reusejp_4784_;
}
else
{
lean_object* v_reuseFailAlloc_4789_; 
v_reuseFailAlloc_4789_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4789_, 0, v___x_4783_);
lean_ctor_set(v_reuseFailAlloc_4789_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4789_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4789_, 3, v_l_4583_);
lean_ctor_set(v_reuseFailAlloc_4789_, 4, v_l_4726_);
v___x_4785_ = v_reuseFailAlloc_4789_;
goto v_reusejp_4784_;
}
v_reusejp_4784_:
{
lean_object* v___x_4787_; 
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_r_4727_);
lean_ctor_set(v___x_4586_, 3, v___x_4785_);
lean_ctor_set(v___x_4586_, 2, v_v_4725_);
lean_ctor_set(v___x_4586_, 1, v_k_4724_);
lean_ctor_set(v___x_4586_, 0, v___x_4782_);
v___x_4787_ = v___x_4586_;
goto v_reusejp_4786_;
}
else
{
lean_object* v_reuseFailAlloc_4788_; 
v_reuseFailAlloc_4788_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4788_, 0, v___x_4782_);
lean_ctor_set(v_reuseFailAlloc_4788_, 1, v_k_4724_);
lean_ctor_set(v_reuseFailAlloc_4788_, 2, v_v_4725_);
lean_ctor_set(v_reuseFailAlloc_4788_, 3, v___x_4785_);
lean_ctor_set(v_reuseFailAlloc_4788_, 4, v_r_4727_);
v___x_4787_ = v_reuseFailAlloc_4788_;
goto v_reusejp_4786_;
}
v_reusejp_4786_:
{
return v___x_4787_;
}
}
}
}
}
}
else
{
lean_object* v_l_4796_; 
v_l_4796_ = lean_ctor_get(v_impl_4720_, 3);
lean_inc(v_l_4796_);
if (!lean_is_scalar(v_l_4796_))
{
lean_object* v_r_4797_; lean_object* v_k_4798_; lean_object* v_v_4799_; lean_object* v___x_4801_; uint8_t v_isShared_4802_; uint8_t v_isSharedCheck_4822_; 
v_r_4797_ = lean_ctor_get(v_impl_4720_, 4);
v_k_4798_ = lean_ctor_get(v_impl_4720_, 1);
v_v_4799_ = lean_ctor_get(v_impl_4720_, 2);
v_isSharedCheck_4822_ = !lean_is_exclusive(v_impl_4720_);
if (v_isSharedCheck_4822_ == 0)
{
lean_object* v_unused_4823_; lean_object* v_unused_4824_; 
v_unused_4823_ = lean_ctor_get(v_impl_4720_, 3);
lean_dec(v_unused_4823_);
v_unused_4824_ = lean_ctor_get(v_impl_4720_, 0);
lean_dec(v_unused_4824_);
v___x_4801_ = v_impl_4720_;
v_isShared_4802_ = v_isSharedCheck_4822_;
goto v_resetjp_4800_;
}
else
{
lean_inc(v_r_4797_);
lean_inc(v_v_4799_);
lean_inc(v_k_4798_);
lean_dec(v_impl_4720_);
v___x_4801_ = lean_box(0);
v_isShared_4802_ = v_isSharedCheck_4822_;
goto v_resetjp_4800_;
}
v_resetjp_4800_:
{
lean_object* v_k_4803_; lean_object* v_v_4804_; lean_object* v___x_4806_; uint8_t v_isShared_4807_; uint8_t v_isSharedCheck_4818_; 
v_k_4803_ = lean_ctor_get(v_l_4796_, 1);
v_v_4804_ = lean_ctor_get(v_l_4796_, 2);
v_isSharedCheck_4818_ = !lean_is_exclusive(v_l_4796_);
if (v_isSharedCheck_4818_ == 0)
{
lean_object* v_unused_4819_; lean_object* v_unused_4820_; lean_object* v_unused_4821_; 
v_unused_4819_ = lean_ctor_get(v_l_4796_, 4);
lean_dec(v_unused_4819_);
v_unused_4820_ = lean_ctor_get(v_l_4796_, 3);
lean_dec(v_unused_4820_);
v_unused_4821_ = lean_ctor_get(v_l_4796_, 0);
lean_dec(v_unused_4821_);
v___x_4806_ = v_l_4796_;
v_isShared_4807_ = v_isSharedCheck_4818_;
goto v_resetjp_4805_;
}
else
{
lean_inc(v_v_4804_);
lean_inc(v_k_4803_);
lean_dec(v_l_4796_);
v___x_4806_ = lean_box(0);
v_isShared_4807_ = v_isSharedCheck_4818_;
goto v_resetjp_4805_;
}
v_resetjp_4805_:
{
lean_object* v___x_4808_; lean_object* v___x_4810_; 
v___x_4808_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4797_, 2);
if (v_isShared_4807_ == 0)
{
lean_ctor_set(v___x_4806_, 4, v_r_4797_);
lean_ctor_set(v___x_4806_, 3, v_r_4797_);
lean_ctor_set(v___x_4806_, 2, v_v_4582_);
lean_ctor_set(v___x_4806_, 1, v_k_4581_);
lean_ctor_set(v___x_4806_, 0, v___x_4721_);
v___x_4810_ = v___x_4806_;
goto v_reusejp_4809_;
}
else
{
lean_object* v_reuseFailAlloc_4817_; 
v_reuseFailAlloc_4817_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4817_, 0, v___x_4721_);
lean_ctor_set(v_reuseFailAlloc_4817_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4817_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4817_, 3, v_r_4797_);
lean_ctor_set(v_reuseFailAlloc_4817_, 4, v_r_4797_);
v___x_4810_ = v_reuseFailAlloc_4817_;
goto v_reusejp_4809_;
}
v_reusejp_4809_:
{
lean_object* v___x_4812_; 
lean_inc(v_r_4797_);
if (v_isShared_4802_ == 0)
{
lean_ctor_set(v___x_4801_, 3, v_r_4797_);
lean_ctor_set(v___x_4801_, 0, v___x_4721_);
v___x_4812_ = v___x_4801_;
goto v_reusejp_4811_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v___x_4721_);
lean_ctor_set(v_reuseFailAlloc_4816_, 1, v_k_4798_);
lean_ctor_set(v_reuseFailAlloc_4816_, 2, v_v_4799_);
lean_ctor_set(v_reuseFailAlloc_4816_, 3, v_r_4797_);
lean_ctor_set(v_reuseFailAlloc_4816_, 4, v_r_4797_);
v___x_4812_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4811_;
}
v_reusejp_4811_:
{
lean_object* v___x_4814_; 
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v___x_4812_);
lean_ctor_set(v___x_4586_, 3, v___x_4810_);
lean_ctor_set(v___x_4586_, 2, v_v_4804_);
lean_ctor_set(v___x_4586_, 1, v_k_4803_);
lean_ctor_set(v___x_4586_, 0, v___x_4808_);
v___x_4814_ = v___x_4586_;
goto v_reusejp_4813_;
}
else
{
lean_object* v_reuseFailAlloc_4815_; 
v_reuseFailAlloc_4815_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4815_, 0, v___x_4808_);
lean_ctor_set(v_reuseFailAlloc_4815_, 1, v_k_4803_);
lean_ctor_set(v_reuseFailAlloc_4815_, 2, v_v_4804_);
lean_ctor_set(v_reuseFailAlloc_4815_, 3, v___x_4810_);
lean_ctor_set(v_reuseFailAlloc_4815_, 4, v___x_4812_);
v___x_4814_ = v_reuseFailAlloc_4815_;
goto v_reusejp_4813_;
}
v_reusejp_4813_:
{
return v___x_4814_;
}
}
}
}
}
}
else
{
lean_object* v_r_4825_; 
v_r_4825_ = lean_ctor_get(v_impl_4720_, 4);
lean_inc(v_r_4825_);
if (!lean_is_scalar(v_r_4825_))
{
lean_object* v_k_4826_; lean_object* v_v_4827_; lean_object* v___x_4829_; uint8_t v_isShared_4830_; uint8_t v_isSharedCheck_4838_; 
v_k_4826_ = lean_ctor_get(v_impl_4720_, 1);
v_v_4827_ = lean_ctor_get(v_impl_4720_, 2);
v_isSharedCheck_4838_ = !lean_is_exclusive(v_impl_4720_);
if (v_isSharedCheck_4838_ == 0)
{
lean_object* v_unused_4839_; lean_object* v_unused_4840_; lean_object* v_unused_4841_; 
v_unused_4839_ = lean_ctor_get(v_impl_4720_, 4);
lean_dec(v_unused_4839_);
v_unused_4840_ = lean_ctor_get(v_impl_4720_, 3);
lean_dec(v_unused_4840_);
v_unused_4841_ = lean_ctor_get(v_impl_4720_, 0);
lean_dec(v_unused_4841_);
v___x_4829_ = v_impl_4720_;
v_isShared_4830_ = v_isSharedCheck_4838_;
goto v_resetjp_4828_;
}
else
{
lean_inc(v_v_4827_);
lean_inc(v_k_4826_);
lean_dec(v_impl_4720_);
v___x_4829_ = lean_box(0);
v_isShared_4830_ = v_isSharedCheck_4838_;
goto v_resetjp_4828_;
}
v_resetjp_4828_:
{
lean_object* v___x_4831_; lean_object* v___x_4833_; 
v___x_4831_ = lean_unsigned_to_nat(3u);
if (v_isShared_4830_ == 0)
{
lean_ctor_set(v___x_4829_, 4, v_l_4796_);
lean_ctor_set(v___x_4829_, 2, v_v_4582_);
lean_ctor_set(v___x_4829_, 1, v_k_4581_);
lean_ctor_set(v___x_4829_, 0, v___x_4721_);
v___x_4833_ = v___x_4829_;
goto v_reusejp_4832_;
}
else
{
lean_object* v_reuseFailAlloc_4837_; 
v_reuseFailAlloc_4837_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4837_, 0, v___x_4721_);
lean_ctor_set(v_reuseFailAlloc_4837_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4837_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4837_, 3, v_l_4796_);
lean_ctor_set(v_reuseFailAlloc_4837_, 4, v_l_4796_);
v___x_4833_ = v_reuseFailAlloc_4837_;
goto v_reusejp_4832_;
}
v_reusejp_4832_:
{
lean_object* v___x_4835_; 
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_r_4825_);
lean_ctor_set(v___x_4586_, 3, v___x_4833_);
lean_ctor_set(v___x_4586_, 2, v_v_4827_);
lean_ctor_set(v___x_4586_, 1, v_k_4826_);
lean_ctor_set(v___x_4586_, 0, v___x_4831_);
v___x_4835_ = v___x_4586_;
goto v_reusejp_4834_;
}
else
{
lean_object* v_reuseFailAlloc_4836_; 
v_reuseFailAlloc_4836_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4836_, 0, v___x_4831_);
lean_ctor_set(v_reuseFailAlloc_4836_, 1, v_k_4826_);
lean_ctor_set(v_reuseFailAlloc_4836_, 2, v_v_4827_);
lean_ctor_set(v_reuseFailAlloc_4836_, 3, v___x_4833_);
lean_ctor_set(v_reuseFailAlloc_4836_, 4, v_r_4825_);
v___x_4835_ = v_reuseFailAlloc_4836_;
goto v_reusejp_4834_;
}
v_reusejp_4834_:
{
return v___x_4835_;
}
}
}
}
else
{
lean_object* v___x_4842_; lean_object* v___x_4844_; 
v___x_4842_ = lean_unsigned_to_nat(2u);
if (v_isShared_4587_ == 0)
{
lean_ctor_set(v___x_4586_, 4, v_impl_4720_);
lean_ctor_set(v___x_4586_, 3, v_r_4825_);
lean_ctor_set(v___x_4586_, 0, v___x_4842_);
v___x_4844_ = v___x_4586_;
goto v_reusejp_4843_;
}
else
{
lean_object* v_reuseFailAlloc_4845_; 
v_reuseFailAlloc_4845_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4845_, 0, v___x_4842_);
lean_ctor_set(v_reuseFailAlloc_4845_, 1, v_k_4581_);
lean_ctor_set(v_reuseFailAlloc_4845_, 2, v_v_4582_);
lean_ctor_set(v_reuseFailAlloc_4845_, 3, v_r_4825_);
lean_ctor_set(v_reuseFailAlloc_4845_, 4, v_impl_4720_);
v___x_4844_ = v_reuseFailAlloc_4845_;
goto v_reusejp_4843_;
}
v_reusejp_4843_:
{
return v___x_4844_;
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
lean_object* v___x_4847_; lean_object* v___x_4848_; 
v___x_4847_ = lean_unsigned_to_nat(1u);
v___x_4848_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4848_, 0, v___x_4847_);
lean_ctor_set(v___x_4848_, 1, v_k_4577_);
lean_ctor_set(v___x_4848_, 2, v_v_4578_);
lean_ctor_set(v___x_4848_, 3, v_t_4579_);
lean_ctor_set(v___x_4848_, 4, v_t_4579_);
return v___x_4848_;
}
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; 
v___x_4849_ = lean_box(1);
v___x_4850_ = l_Lake_Package_depsFacetConfig;
v___x_4851_ = l_Lake_Package_depsFacet;
v___x_4852_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4851_, v___x_4850_, v___x_4849_);
return v___x_4852_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__1(void){
_start:
{
lean_object* v___x_4853_; lean_object* v___x_4854_; lean_object* v___x_4855_; lean_object* v___x_4856_; 
v___x_4853_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__0, &l_Lake_Package_initFacetConfigs___closed__0_once, _init_l_Lake_Package_initFacetConfigs___closed__0);
v___x_4854_ = l_Lake_Package_transDepsFacetConfig;
v___x_4855_ = l_Lake_Package_transDepsFacet;
v___x_4856_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4855_, v___x_4854_, v___x_4853_);
return v___x_4856_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__2(void){
_start:
{
lean_object* v___x_4857_; lean_object* v___x_4858_; lean_object* v___x_4859_; lean_object* v___x_4860_; 
v___x_4857_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__1, &l_Lake_Package_initFacetConfigs___closed__1_once, _init_l_Lake_Package_initFacetConfigs___closed__1);
v___x_4858_ = l_Lake_Package_defaultModulesFacetConfig;
v___x_4859_ = l_Lake_Package_defaultModulesFacet;
v___x_4860_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4859_, v___x_4858_, v___x_4857_);
return v___x_4860_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__3(void){
_start:
{
lean_object* v___x_4861_; lean_object* v___x_4862_; lean_object* v___x_4863_; lean_object* v___x_4864_; 
v___x_4861_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__2, &l_Lake_Package_initFacetConfigs___closed__2_once, _init_l_Lake_Package_initFacetConfigs___closed__2);
v___x_4862_ = l_Lake_Package_extraDepFacetConfig;
v___x_4863_ = l_Lake_Package_extraDepFacet;
v___x_4864_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4863_, v___x_4862_, v___x_4861_);
return v___x_4864_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__4(void){
_start:
{
lean_object* v___x_4865_; lean_object* v___x_4866_; lean_object* v___x_4867_; lean_object* v___x_4868_; 
v___x_4865_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__3, &l_Lake_Package_initFacetConfigs___closed__3_once, _init_l_Lake_Package_initFacetConfigs___closed__3);
v___x_4866_ = l_Lake_Package_optBuildCacheFacetConfig;
v___x_4867_ = l_Lake_Package_optBuildCacheFacet;
v___x_4868_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4867_, v___x_4866_, v___x_4865_);
return v___x_4868_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__5(void){
_start:
{
lean_object* v___x_4869_; lean_object* v___x_4870_; lean_object* v___x_4871_; lean_object* v___x_4872_; 
v___x_4869_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__4, &l_Lake_Package_initFacetConfigs___closed__4_once, _init_l_Lake_Package_initFacetConfigs___closed__4);
v___x_4870_ = l_Lake_Package_buildCacheFacetConfig;
v___x_4871_ = l_Lake_Package_buildCacheFacet;
v___x_4872_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4871_, v___x_4870_, v___x_4869_);
return v___x_4872_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__6(void){
_start:
{
lean_object* v___x_4873_; lean_object* v___x_4874_; lean_object* v___x_4875_; lean_object* v___x_4876_; 
v___x_4873_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__5, &l_Lake_Package_initFacetConfigs___closed__5_once, _init_l_Lake_Package_initFacetConfigs___closed__5);
v___x_4874_ = l_Lake_Package_optArtifactCacheFacetConfig;
v___x_4875_ = l_Lake_Package_optArtifactCacheFacet;
v___x_4876_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4875_, v___x_4874_, v___x_4873_);
return v___x_4876_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__7(void){
_start:
{
lean_object* v___x_4877_; lean_object* v___x_4878_; lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4877_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__6, &l_Lake_Package_initFacetConfigs___closed__6_once, _init_l_Lake_Package_initFacetConfigs___closed__6);
v___x_4878_ = l_Lake_Package_artifactCacheFacetConfig;
v___x_4879_ = l_Lake_Package_artifactCacheFacet;
v___x_4880_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4879_, v___x_4878_, v___x_4877_);
return v___x_4880_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__8(void){
_start:
{
lean_object* v___x_4881_; lean_object* v___x_4882_; lean_object* v___x_4883_; lean_object* v___x_4884_; 
v___x_4881_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__7, &l_Lake_Package_initFacetConfigs___closed__7_once, _init_l_Lake_Package_initFacetConfigs___closed__7);
v___x_4882_ = l_Lake_Package_optBarrelFacetConfig;
v___x_4883_ = l_Lake_Package_optReservoirBarrelFacet;
v___x_4884_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4883_, v___x_4882_, v___x_4881_);
return v___x_4884_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__9(void){
_start:
{
lean_object* v___x_4885_; lean_object* v___x_4886_; lean_object* v___x_4887_; lean_object* v___x_4888_; 
v___x_4885_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__8, &l_Lake_Package_initFacetConfigs___closed__8_once, _init_l_Lake_Package_initFacetConfigs___closed__8);
v___x_4886_ = l_Lake_Package_barrelFacetConfig;
v___x_4887_ = l_Lake_Package_reservoirBarrelFacet;
v___x_4888_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4887_, v___x_4886_, v___x_4885_);
return v___x_4888_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__10(void){
_start:
{
lean_object* v___x_4889_; lean_object* v___x_4890_; lean_object* v___x_4891_; lean_object* v___x_4892_; 
v___x_4889_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__9, &l_Lake_Package_initFacetConfigs___closed__9_once, _init_l_Lake_Package_initFacetConfigs___closed__9);
v___x_4890_ = l_Lake_Package_optGitHubReleaseFacetConfig;
v___x_4891_ = l_Lake_Package_optGitHubReleaseFacet;
v___x_4892_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4891_, v___x_4890_, v___x_4889_);
return v___x_4892_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__11(void){
_start:
{
lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; 
v___x_4893_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__10, &l_Lake_Package_initFacetConfigs___closed__10_once, _init_l_Lake_Package_initFacetConfigs___closed__10);
v___x_4894_ = l_Lake_Package_gitHubReleaseFacetConfig;
v___x_4895_ = l_Lake_Package_gitHubReleaseFacet;
v___x_4896_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4895_, v___x_4894_, v___x_4893_);
return v___x_4896_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs(void){
_start:
{
lean_object* v___x_4897_; 
v___x_4897_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__11, &l_Lake_Package_initFacetConfigs___closed__11_once, _init_l_Lake_Package_initFacetConfigs___closed__11);
return v___x_4897_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0(lean_object* v_00_u03b2_4898_, lean_object* v_k_4899_, lean_object* v_v_4900_, lean_object* v_t_4901_, lean_object* v_hl_4902_){
_start:
{
lean_object* v___x_4903_; 
v___x_4903_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v_k_4899_, v_v_4900_, v_t_4901_);
return v___x_4903_;
}
}
static lean_object* _init_l_Lake_initPackageFacetConfigs(void){
_start:
{
lean_object* v___x_4904_; 
v___x_4904_ = l_Lake_Package_initFacetConfigs;
return v___x_4904_;
}
}
lean_object* runtime_initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Infos(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Git(uint8_t builtin);
lean_object* runtime_initialize_Lake_Util_Url(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Common(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Targets(uint8_t builtin);
lean_object* runtime_initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* runtime_initialize_Lake_Reservoir(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lake_Build_Package(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Util_Url(builtin);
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
res = runtime_initialize_Lake_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lake_Package_depsFacetConfig = _init_l_Lake_Package_depsFacetConfig();
lean_mark_persistent(l_Lake_Package_depsFacetConfig);
l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2 = _init_l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2();
lean_mark_persistent(l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2);
l_Lake_Package_defaultModulesFacetConfig = _init_l_Lake_Package_defaultModulesFacetConfig();
lean_mark_persistent(l_Lake_Package_defaultModulesFacetConfig);
l_Lake_Package_transDepsFacetConfig = _init_l_Lake_Package_transDepsFacetConfig();
lean_mark_persistent(l_Lake_Package_transDepsFacetConfig);
l_Lake_Package_optBuildCacheFacetConfig = _init_l_Lake_Package_optBuildCacheFacetConfig();
lean_mark_persistent(l_Lake_Package_optBuildCacheFacetConfig);
l_Lake_Package_extraDepFacetConfig = _init_l_Lake_Package_extraDepFacetConfig();
lean_mark_persistent(l_Lake_Package_extraDepFacetConfig);
l_Lake_Package_optArtifactCacheFacetConfig = _init_l_Lake_Package_optArtifactCacheFacetConfig();
lean_mark_persistent(l_Lake_Package_optArtifactCacheFacetConfig);
l_Lake_Package_buildCacheFacetConfig = _init_l_Lake_Package_buildCacheFacetConfig();
lean_mark_persistent(l_Lake_Package_buildCacheFacetConfig);
l_Lake_Package_artifactCacheFacetConfig = _init_l_Lake_Package_artifactCacheFacetConfig();
lean_mark_persistent(l_Lake_Package_artifactCacheFacetConfig);
l_Lake_Package_optBarrelFacetConfig = _init_l_Lake_Package_optBarrelFacetConfig();
lean_mark_persistent(l_Lake_Package_optBarrelFacetConfig);
l_Lake_Package_barrelFacetConfig = _init_l_Lake_Package_barrelFacetConfig();
lean_mark_persistent(l_Lake_Package_barrelFacetConfig);
l_Lake_Package_optGitHubReleaseFacetConfig = _init_l_Lake_Package_optGitHubReleaseFacetConfig();
lean_mark_persistent(l_Lake_Package_optGitHubReleaseFacetConfig);
l_Lake_Package_gitHubReleaseFacetConfig = _init_l_Lake_Package_gitHubReleaseFacetConfig();
lean_mark_persistent(l_Lake_Package_gitHubReleaseFacetConfig);
l_Lake_Package_initFacetConfigs = _init_l_Lake_Package_initFacetConfigs();
lean_mark_persistent(l_Lake_Package_initFacetConfigs);
l_Lake_initPackageFacetConfigs = _init_l_Lake_initPackageFacetConfigs();
lean_mark_persistent(l_Lake_initPackageFacetConfigs);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lake_Build_Package(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lake_Config_FacetConfig(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Monad(uint8_t builtin);
lean_object* initialize_Lake_Build_Infos(uint8_t builtin);
lean_object* initialize_Lake_Util_Git(uint8_t builtin);
lean_object* initialize_Lake_Util_Url(uint8_t builtin);
lean_object* initialize_Lake_Build_Common(uint8_t builtin);
lean_object* initialize_Lake_Build_Targets(uint8_t builtin);
lean_object* initialize_Lake_Build_Job_Register(uint8_t builtin);
lean_object* initialize_Lake_Reservoir(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lake_Build_Package(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lake_Config_FacetConfig(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Job_Monad(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Build_Infos(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Git(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lake_Util_Url(builtin);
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
res = initialize_Lake_Reservoir(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lake_Build_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lake_Build_Package(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lake_Build_Package(builtin);
}
#ifdef __cplusplus
}
#endif
