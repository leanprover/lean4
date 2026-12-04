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
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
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
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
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
lean_object* l_Lake_removeFileIfExists(lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lake_download(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_BuildMetadata_writeFile(lean_object*, lean_object*);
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
lean_object* l_Lake_Cache_writeMap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
lean_object* l_Lake_Internal_packageHasChanges(lean_object*);
lean_object* l_Lake_GitRepo_getHeadRevisions(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lake_Internal_noOutputs(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lake_CacheService_downloadRevisionOutputs_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*);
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
if (lean_obj_tag(v_x_138_) == 0)
{
uint8_t v___x_139_; 
v___x_139_ = 0;
return v___x_139_;
}
else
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
if (lean_obj_tag(v_x_177_) == 0)
{
return v_x_176_;
}
else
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
lean_object* v_es_213_; lean_object* v___x_214_; lean_object* v_source_215_; lean_object* v_target_216_; lean_object* v___x_217_; lean_object* v___x_218_; 
v_es_213_ = lean_array_fget(v_source_209_, v_i_208_);
v___x_214_ = lean_box(0);
v_source_215_ = lean_array_fset(v_source_209_, v_i_208_, v___x_214_);
v_target_216_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8___redArg(v_target_210_, v_es_213_);
v___x_217_ = lean_unsigned_to_nat(1u);
v___x_218_ = lean_nat_add(v_i_208_, v___x_217_);
lean_dec(v_i_208_);
v_i_208_ = v___x_218_;
v_source_209_ = v_source_215_;
v_target_210_ = v_target_216_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(lean_object* v_data_220_){
_start:
{
lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v_nbuckets_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; 
v___x_221_ = lean_array_get_size(v_data_220_);
v___x_222_ = lean_unsigned_to_nat(2u);
v_nbuckets_223_ = lean_nat_mul(v___x_221_, v___x_222_);
v___x_224_ = lean_unsigned_to_nat(0u);
v___x_225_ = lean_box(0);
v___x_226_ = lean_mk_array(v_nbuckets_223_, v___x_225_);
v___x_227_ = lean_array_propagate_mark(v_data_220_, v___x_226_);
v___x_228_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7___redArg(v___x_224_, v_data_220_, v___x_227_);
return v___x_228_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(lean_object* v_m_229_, lean_object* v_a_230_, lean_object* v_b_231_){
_start:
{
lean_object* v_size_232_; lean_object* v_buckets_233_; lean_object* v_keyName_234_; lean_object* v___x_235_; uint64_t v___y_237_; 
v_size_232_ = lean_ctor_get(v_m_229_, 0);
v_buckets_233_ = lean_ctor_get(v_m_229_, 1);
v_keyName_234_ = lean_ctor_get(v_a_230_, 2);
v___x_235_ = lean_array_get_size(v_buckets_233_);
if (lean_obj_tag(v_keyName_234_) == 0)
{
uint64_t v___x_274_; 
v___x_274_ = 1723ULL;
v___y_237_ = v___x_274_;
goto v___jp_236_;
}
else
{
uint64_t v_hash_275_; 
v_hash_275_ = lean_ctor_get_uint64(v_keyName_234_, sizeof(void*)*2);
v___y_237_ = v_hash_275_;
goto v___jp_236_;
}
v___jp_236_:
{
uint64_t v___x_238_; uint64_t v___x_239_; uint64_t v_fold_240_; uint64_t v___x_241_; uint64_t v___x_242_; uint64_t v___x_243_; size_t v___x_244_; size_t v___x_245_; size_t v___x_246_; size_t v___x_247_; size_t v___x_248_; lean_object* v_bkt_249_; uint8_t v___x_250_; 
v___x_238_ = 32ULL;
v___x_239_ = lean_uint64_shift_right(v___y_237_, v___x_238_);
v_fold_240_ = lean_uint64_xor(v___y_237_, v___x_239_);
v___x_241_ = 16ULL;
v___x_242_ = lean_uint64_shift_right(v_fold_240_, v___x_241_);
v___x_243_ = lean_uint64_xor(v_fold_240_, v___x_242_);
v___x_244_ = lean_uint64_to_usize(v___x_243_);
v___x_245_ = lean_usize_of_nat(v___x_235_);
v___x_246_ = ((size_t)1ULL);
v___x_247_ = lean_usize_sub(v___x_245_, v___x_246_);
v___x_248_ = lean_usize_land(v___x_244_, v___x_247_);
v_bkt_249_ = lean_array_uget_borrowed(v_buckets_233_, v___x_248_);
v___x_250_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(v_a_230_, v_bkt_249_);
if (v___x_250_ == 0)
{
lean_object* v___x_252_; uint8_t v_isShared_253_; uint8_t v_isSharedCheck_271_; 
lean_inc_ref(v_buckets_233_);
lean_inc(v_size_232_);
v_isSharedCheck_271_ = !lean_is_exclusive(v_m_229_);
if (v_isSharedCheck_271_ == 0)
{
lean_object* v_unused_272_; lean_object* v_unused_273_; 
v_unused_272_ = lean_ctor_get(v_m_229_, 1);
lean_dec(v_unused_272_);
v_unused_273_ = lean_ctor_get(v_m_229_, 0);
lean_dec(v_unused_273_);
v___x_252_ = v_m_229_;
v_isShared_253_ = v_isSharedCheck_271_;
goto v_resetjp_251_;
}
else
{
lean_dec(v_m_229_);
v___x_252_ = lean_box(0);
v_isShared_253_ = v_isSharedCheck_271_;
goto v_resetjp_251_;
}
v_resetjp_251_:
{
lean_object* v___x_254_; lean_object* v_size_x27_255_; lean_object* v___x_256_; lean_object* v_buckets_x27_257_; lean_object* v___x_258_; lean_object* v___x_259_; lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; uint8_t v___x_263_; 
v___x_254_ = lean_unsigned_to_nat(1u);
v_size_x27_255_ = lean_nat_add(v_size_232_, v___x_254_);
lean_dec(v_size_232_);
lean_inc(v_bkt_249_);
v___x_256_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_256_, 0, v_a_230_);
lean_ctor_set(v___x_256_, 1, v_b_231_);
lean_ctor_set(v___x_256_, 2, v_bkt_249_);
v_buckets_x27_257_ = lean_array_uset(v_buckets_233_, v___x_248_, v___x_256_);
v___x_258_ = lean_unsigned_to_nat(4u);
v___x_259_ = lean_nat_mul(v_size_x27_255_, v___x_258_);
v___x_260_ = lean_unsigned_to_nat(3u);
v___x_261_ = lean_nat_div(v___x_259_, v___x_260_);
lean_dec(v___x_259_);
v___x_262_ = lean_array_get_size(v_buckets_x27_257_);
v___x_263_ = lean_nat_dec_le(v___x_261_, v___x_262_);
lean_dec(v___x_261_);
if (v___x_263_ == 0)
{
lean_object* v_val_264_; lean_object* v___x_266_; 
v_val_264_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(v_buckets_x27_257_);
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 1, v_val_264_);
lean_ctor_set(v___x_252_, 0, v_size_x27_255_);
v___x_266_ = v___x_252_;
goto v_reusejp_265_;
}
else
{
lean_object* v_reuseFailAlloc_267_; 
v_reuseFailAlloc_267_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_267_, 0, v_size_x27_255_);
lean_ctor_set(v_reuseFailAlloc_267_, 1, v_val_264_);
v___x_266_ = v_reuseFailAlloc_267_;
goto v_reusejp_265_;
}
v_reusejp_265_:
{
return v___x_266_;
}
}
else
{
lean_object* v___x_269_; 
if (v_isShared_253_ == 0)
{
lean_ctor_set(v___x_252_, 1, v_buckets_x27_257_);
lean_ctor_set(v___x_252_, 0, v_size_x27_255_);
v___x_269_ = v___x_252_;
goto v_reusejp_268_;
}
else
{
lean_object* v_reuseFailAlloc_270_; 
v_reuseFailAlloc_270_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_270_, 0, v_size_x27_255_);
lean_ctor_set(v_reuseFailAlloc_270_, 1, v_buckets_x27_257_);
v___x_269_ = v_reuseFailAlloc_270_;
goto v_reusejp_268_;
}
v_reusejp_268_:
{
return v___x_269_;
}
}
}
}
else
{
lean_dec(v_b_231_);
lean_dec_ref(v_a_230_);
return v_m_229_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(lean_object* v_self_276_, lean_object* v_a_277_){
_start:
{
lean_object* v_toHashSet_278_; lean_object* v_toArray_279_; uint8_t v___x_280_; 
v_toHashSet_278_ = lean_ctor_get(v_self_276_, 0);
v_toArray_279_ = lean_ctor_get(v_self_276_, 1);
v___x_280_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(v_toHashSet_278_, v_a_277_);
if (v___x_280_ == 0)
{
lean_object* v___x_282_; uint8_t v_isShared_283_; uint8_t v_isSharedCheck_290_; 
lean_inc_ref(v_toArray_279_);
lean_inc_ref(v_toHashSet_278_);
v_isSharedCheck_290_ = !lean_is_exclusive(v_self_276_);
if (v_isSharedCheck_290_ == 0)
{
lean_object* v_unused_291_; lean_object* v_unused_292_; 
v_unused_291_ = lean_ctor_get(v_self_276_, 1);
lean_dec(v_unused_291_);
v_unused_292_ = lean_ctor_get(v_self_276_, 0);
lean_dec(v_unused_292_);
v___x_282_ = v_self_276_;
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
else
{
lean_dec(v_self_276_);
v___x_282_ = lean_box(0);
v_isShared_283_ = v_isSharedCheck_290_;
goto v_resetjp_281_;
}
v_resetjp_281_:
{
lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_288_; 
v___x_284_ = lean_box(0);
lean_inc_ref(v_a_277_);
v___x_285_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(v_toHashSet_278_, v_a_277_, v___x_284_);
v___x_286_ = lean_array_push(v_toArray_279_, v_a_277_);
if (v_isShared_283_ == 0)
{
lean_ctor_set(v___x_282_, 1, v___x_286_);
lean_ctor_set(v___x_282_, 0, v___x_285_);
v___x_288_ = v___x_282_;
goto v_reusejp_287_;
}
else
{
lean_object* v_reuseFailAlloc_289_; 
v_reuseFailAlloc_289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_289_, 0, v___x_285_);
lean_ctor_set(v_reuseFailAlloc_289_, 1, v___x_286_);
v___x_288_ = v_reuseFailAlloc_289_;
goto v_reusejp_287_;
}
v_reusejp_287_:
{
return v___x_288_;
}
}
}
else
{
lean_dec_ref(v_a_277_);
return v_self_276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(lean_object* v_as_293_, size_t v_i_294_, size_t v_stop_295_, lean_object* v_b_296_){
_start:
{
uint8_t v___x_297_; 
v___x_297_ = lean_usize_dec_eq(v_i_294_, v_stop_295_);
if (v___x_297_ == 0)
{
lean_object* v___x_298_; lean_object* v___x_299_; size_t v___x_300_; size_t v___x_301_; 
v___x_298_ = lean_array_uget_borrowed(v_as_293_, v_i_294_);
lean_inc(v___x_298_);
v___x_299_ = l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(v_b_296_, v___x_298_);
v___x_300_ = ((size_t)1ULL);
v___x_301_ = lean_usize_add(v_i_294_, v___x_300_);
v_i_294_ = v___x_301_;
v_b_296_ = v___x_299_;
goto _start;
}
else
{
return v_b_296_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1___boxed(lean_object* v_as_303_, lean_object* v_i_304_, lean_object* v_stop_305_, lean_object* v_b_306_){
_start:
{
size_t v_i_boxed_307_; size_t v_stop_boxed_308_; lean_object* v_res_309_; 
v_i_boxed_307_ = lean_unbox_usize(v_i_304_);
lean_dec(v_i_304_);
v_stop_boxed_308_ = lean_unbox_usize(v_stop_305_);
lean_dec(v_stop_305_);
v_res_309_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(v_as_303_, v_i_boxed_307_, v_stop_boxed_308_, v_b_306_);
lean_dec_ref(v_as_303_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(lean_object* v_as_310_, size_t v_i_311_, size_t v_stop_312_, lean_object* v_b_313_, lean_object* v___y_314_, lean_object* v___y_315_, lean_object* v___y_316_, lean_object* v___y_317_, lean_object* v___y_318_, lean_object* v___y_319_){
_start:
{
uint8_t v___x_321_; 
v___x_321_ = lean_usize_dec_eq(v_i_311_, v_stop_312_);
if (v___x_321_ == 0)
{
lean_object* v___x_322_; lean_object* v_keyName_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_322_ = lean_array_uget_borrowed(v_as_310_, v_i_311_);
v_keyName_323_ = lean_ctor_get(v___x_322_, 2);
v___x_324_ = l_Lake_Package_transDepsFacet;
lean_inc(v_keyName_323_);
v___x_325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_325_, 0, v_keyName_323_);
v___x_326_ = l_Lake_Package_keyword;
lean_inc(v___x_322_);
v___x_327_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_327_, 0, v___x_325_);
lean_ctor_set(v___x_327_, 1, v___x_326_);
lean_ctor_set(v___x_327_, 2, v___x_322_);
lean_ctor_set(v___x_327_, 3, v___x_324_);
lean_inc_ref(v___y_314_);
lean_inc_ref(v___y_318_);
lean_inc_ref(v___y_317_);
lean_inc(v___y_316_);
lean_inc(v___y_315_);
v___x_328_ = lean_apply_7(v___y_314_, v___x_327_, v___y_315_, v___y_316_, v___y_317_, v___y_318_, v___y_319_, lean_box(0));
if (lean_obj_tag(v___x_328_) == 0)
{
lean_object* v_a_329_; lean_object* v_a_330_; lean_object* v___x_331_; 
v_a_329_ = lean_ctor_get(v___x_328_, 0);
lean_inc(v_a_329_);
v_a_330_ = lean_ctor_get(v___x_328_, 1);
lean_inc(v_a_330_);
lean_dec_ref_known(v___x_328_, 2);
v___x_331_ = l_Lake_Job_await___redArg(v_a_329_, v_a_330_);
if (lean_obj_tag(v___x_331_) == 0)
{
lean_object* v_a_332_; lean_object* v_a_333_; lean_object* v___y_335_; lean_object* v___x_340_; lean_object* v___x_341_; uint8_t v___x_342_; 
v_a_332_ = lean_ctor_get(v___x_331_, 0);
lean_inc(v_a_332_);
v_a_333_ = lean_ctor_get(v___x_331_, 1);
lean_inc(v_a_333_);
lean_dec_ref_known(v___x_331_, 2);
v___x_340_ = lean_unsigned_to_nat(0u);
v___x_341_ = lean_array_get_size(v_a_332_);
v___x_342_ = lean_nat_dec_lt(v___x_340_, v___x_341_);
if (v___x_342_ == 0)
{
lean_dec(v_a_332_);
v___y_335_ = v_b_313_;
goto v___jp_334_;
}
else
{
size_t v___x_343_; size_t v___x_344_; lean_object* v___x_345_; 
v___x_343_ = ((size_t)0ULL);
v___x_344_ = lean_usize_of_nat(v___x_341_);
v___x_345_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__1(v_a_332_, v___x_343_, v___x_344_, v_b_313_);
lean_dec(v_a_332_);
v___y_335_ = v___x_345_;
goto v___jp_334_;
}
v___jp_334_:
{
lean_object* v___x_336_; size_t v___x_337_; size_t v___x_338_; 
lean_inc(v___x_322_);
v___x_336_ = l_Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0(v___y_335_, v___x_322_);
v___x_337_ = ((size_t)1ULL);
v___x_338_ = lean_usize_add(v_i_311_, v___x_337_);
v_i_311_ = v___x_338_;
v_b_313_ = v___x_336_;
v___y_319_ = v_a_333_;
goto _start;
}
}
else
{
lean_object* v_a_346_; lean_object* v_a_347_; lean_object* v___x_349_; uint8_t v_isShared_350_; uint8_t v_isSharedCheck_354_; 
lean_dec_ref(v___y_314_);
lean_dec_ref(v_b_313_);
v_a_346_ = lean_ctor_get(v___x_331_, 0);
v_a_347_ = lean_ctor_get(v___x_331_, 1);
v_isSharedCheck_354_ = !lean_is_exclusive(v___x_331_);
if (v_isSharedCheck_354_ == 0)
{
v___x_349_ = v___x_331_;
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
else
{
lean_inc(v_a_347_);
lean_inc(v_a_346_);
lean_dec(v___x_331_);
v___x_349_ = lean_box(0);
v_isShared_350_ = v_isSharedCheck_354_;
goto v_resetjp_348_;
}
v_resetjp_348_:
{
lean_object* v___x_352_; 
if (v_isShared_350_ == 0)
{
v___x_352_ = v___x_349_;
goto v_reusejp_351_;
}
else
{
lean_object* v_reuseFailAlloc_353_; 
v_reuseFailAlloc_353_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_353_, 0, v_a_346_);
lean_ctor_set(v_reuseFailAlloc_353_, 1, v_a_347_);
v___x_352_ = v_reuseFailAlloc_353_;
goto v_reusejp_351_;
}
v_reusejp_351_:
{
return v___x_352_;
}
}
}
}
else
{
lean_object* v_a_355_; lean_object* v_a_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_363_; 
lean_dec_ref(v___y_314_);
lean_dec_ref(v_b_313_);
v_a_355_ = lean_ctor_get(v___x_328_, 0);
v_a_356_ = lean_ctor_get(v___x_328_, 1);
v_isSharedCheck_363_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_363_ == 0)
{
v___x_358_ = v___x_328_;
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_a_356_);
lean_inc(v_a_355_);
lean_dec(v___x_328_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_363_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_361_; 
if (v_isShared_359_ == 0)
{
v___x_361_ = v___x_358_;
goto v_reusejp_360_;
}
else
{
lean_object* v_reuseFailAlloc_362_; 
v_reuseFailAlloc_362_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_362_, 0, v_a_355_);
lean_ctor_set(v_reuseFailAlloc_362_, 1, v_a_356_);
v___x_361_ = v_reuseFailAlloc_362_;
goto v_reusejp_360_;
}
v_reusejp_360_:
{
return v___x_361_;
}
}
}
}
else
{
lean_object* v___x_364_; 
lean_dec_ref(v___y_314_);
v___x_364_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_364_, 0, v_b_313_);
lean_ctor_set(v___x_364_, 1, v___y_319_);
return v___x_364_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3___boxed(lean_object* v_as_365_, lean_object* v_i_366_, lean_object* v_stop_367_, lean_object* v_b_368_, lean_object* v___y_369_, lean_object* v___y_370_, lean_object* v___y_371_, lean_object* v___y_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_){
_start:
{
size_t v_i_boxed_376_; size_t v_stop_boxed_377_; lean_object* v_res_378_; 
v_i_boxed_376_ = lean_unbox_usize(v_i_366_);
lean_dec(v_i_366_);
v_stop_boxed_377_ = lean_unbox_usize(v_stop_367_);
lean_dec(v_stop_367_);
v_res_378_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(v_as_365_, v_i_boxed_376_, v_stop_boxed_377_, v_b_368_, v___y_369_, v___y_370_, v___y_371_, v___y_372_, v___y_373_, v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec_ref(v___y_372_);
lean_dec(v___y_371_);
lean_dec(v___y_370_);
lean_dec_ref(v_as_365_);
return v_res_378_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0(lean_object* v___x_379_, lean_object* v___x_380_, lean_object* v___x_381_, lean_object* v___x_382_, lean_object* v_depPkgs_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_){
_start:
{
lean_object* v_a_392_; lean_object* v_a_393_; uint8_t v___x_412_; 
v___x_412_ = lean_nat_dec_lt(v___x_379_, v___x_381_);
if (v___x_412_ == 0)
{
lean_dec_ref(v___y_384_);
v_a_392_ = v___x_382_;
v_a_393_ = v___y_389_;
goto v___jp_391_;
}
else
{
size_t v___x_413_; size_t v___x_414_; lean_object* v___x_415_; 
v___x_413_ = ((size_t)0ULL);
v___x_414_ = lean_usize_of_nat(v___x_381_);
v___x_415_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__3(v_depPkgs_383_, v___x_413_, v___x_414_, v___x_382_, v___y_384_, v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_);
if (lean_obj_tag(v___x_415_) == 0)
{
lean_object* v_a_416_; lean_object* v_a_417_; 
v_a_416_ = lean_ctor_get(v___x_415_, 0);
lean_inc(v_a_416_);
v_a_417_ = lean_ctor_get(v___x_415_, 1);
lean_inc(v_a_417_);
lean_dec_ref_known(v___x_415_, 2);
v_a_392_ = v_a_416_;
v_a_393_ = v_a_417_;
goto v___jp_391_;
}
else
{
lean_object* v_a_418_; lean_object* v_a_419_; lean_object* v___x_421_; uint8_t v_isShared_422_; uint8_t v_isSharedCheck_426_; 
lean_dec(v___x_380_);
lean_dec(v___x_379_);
v_a_418_ = lean_ctor_get(v___x_415_, 0);
v_a_419_ = lean_ctor_get(v___x_415_, 1);
v_isSharedCheck_426_ = !lean_is_exclusive(v___x_415_);
if (v_isSharedCheck_426_ == 0)
{
v___x_421_ = v___x_415_;
v_isShared_422_ = v_isSharedCheck_426_;
goto v_resetjp_420_;
}
else
{
lean_inc(v_a_419_);
lean_inc(v_a_418_);
lean_dec(v___x_415_);
v___x_421_ = lean_box(0);
v_isShared_422_ = v_isSharedCheck_426_;
goto v_resetjp_420_;
}
v_resetjp_420_:
{
lean_object* v___x_424_; 
if (v_isShared_422_ == 0)
{
v___x_424_ = v___x_421_;
goto v_reusejp_423_;
}
else
{
lean_object* v_reuseFailAlloc_425_; 
v_reuseFailAlloc_425_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_425_, 0, v_a_418_);
lean_ctor_set(v_reuseFailAlloc_425_, 1, v_a_419_);
v___x_424_ = v_reuseFailAlloc_425_;
goto v_reusejp_423_;
}
v_reusejp_423_:
{
return v___x_424_;
}
}
}
}
v___jp_391_:
{
lean_object* v_toArray_394_; lean_object* v___x_396_; uint8_t v_isShared_397_; uint8_t v_isSharedCheck_410_; 
v_toArray_394_ = lean_ctor_get(v_a_392_, 1);
v_isSharedCheck_410_ = !lean_is_exclusive(v_a_392_);
if (v_isSharedCheck_410_ == 0)
{
lean_object* v_unused_411_; 
v_unused_411_ = lean_ctor_get(v_a_392_, 0);
lean_dec(v_unused_411_);
v___x_396_ = v_a_392_;
v_isShared_397_ = v_isSharedCheck_410_;
goto v_resetjp_395_;
}
else
{
lean_inc(v_toArray_394_);
lean_dec(v_a_392_);
v___x_396_ = lean_box(0);
v_isShared_397_ = v_isSharedCheck_410_;
goto v_resetjp_395_;
}
v_resetjp_395_:
{
lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; uint8_t v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_405_; 
v___x_398_ = lean_mk_empty_array_with_capacity(v___x_379_);
v___x_399_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_400_ = 0;
v___x_401_ = 0;
v___x_402_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_403_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_403_, 0, v___x_398_);
lean_ctor_set(v___x_403_, 1, v___x_402_);
lean_ctor_set(v___x_403_, 2, v___x_379_);
lean_ctor_set_uint8(v___x_403_, sizeof(void*)*3, v___x_400_);
lean_ctor_set_uint8(v___x_403_, sizeof(void*)*3 + 1, v___x_401_);
lean_ctor_set_uint8(v___x_403_, sizeof(void*)*3 + 2, v___x_401_);
if (v_isShared_397_ == 0)
{
lean_ctor_set(v___x_396_, 1, v___x_403_);
lean_ctor_set(v___x_396_, 0, v_toArray_394_);
v___x_405_ = v___x_396_;
goto v_reusejp_404_;
}
else
{
lean_object* v_reuseFailAlloc_409_; 
v_reuseFailAlloc_409_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_409_, 0, v_toArray_394_);
lean_ctor_set(v_reuseFailAlloc_409_, 1, v___x_403_);
v___x_405_ = v_reuseFailAlloc_409_;
goto v_reusejp_404_;
}
v_reusejp_404_:
{
lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; 
v___x_406_ = lean_task_pure(v___x_405_);
v___x_407_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_407_, 0, v___x_406_);
lean_ctor_set(v___x_407_, 1, v___x_380_);
lean_ctor_set(v___x_407_, 2, v___x_399_);
lean_ctor_set_uint8(v___x_407_, sizeof(void*)*3, v___x_401_);
v___x_408_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_408_, 0, v___x_407_);
lean_ctor_set(v___x_408_, 1, v_a_393_);
return v___x_408_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0___boxed(lean_object* v___x_427_, lean_object* v___x_428_, lean_object* v___x_429_, lean_object* v___x_430_, lean_object* v_depPkgs_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_){
_start:
{
lean_object* v_res_439_; 
v_res_439_ = l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0(v___x_427_, v___x_428_, v___x_429_, v___x_430_, v_depPkgs_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, v___y_436_, v___y_437_);
lean_dec_ref(v___y_436_);
lean_dec_ref(v___y_435_);
lean_dec(v___y_434_);
lean_dec(v___y_433_);
lean_dec_ref(v_depPkgs_431_);
lean_dec(v___x_429_);
return v_res_439_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps(lean_object* v_self_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_, lean_object* v_a_446_){
_start:
{
lean_object* v_depPkgs_448_; lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___f_453_; lean_object* v___x_454_; 
v_depPkgs_448_ = lean_ctor_get(v_self_440_, 14);
lean_inc_ref(v_depPkgs_448_);
lean_dec_ref(v_self_440_);
v___x_449_ = lean_box(0);
v___x_450_ = l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2;
v___x_451_ = lean_unsigned_to_nat(0u);
v___x_452_ = lean_array_get_size(v_depPkgs_448_);
v___f_453_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___lam__0___boxed), 12, 5);
lean_closure_set(v___f_453_, 0, v___x_451_);
lean_closure_set(v___f_453_, 1, v___x_449_);
lean_closure_set(v___f_453_, 2, v___x_452_);
lean_closure_set(v___f_453_, 3, v___x_450_);
lean_closure_set(v___f_453_, 4, v_depPkgs_448_);
v___x_454_ = l_Lake_ensureJob___redArg(v___x_449_, v___f_453_, v_a_441_, v_a_442_, v_a_443_, v_a_444_, v_a_445_, v_a_446_);
return v___x_454_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps___boxed(lean_object* v_self_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_){
_start:
{
lean_object* v_res_463_; 
v_res_463_ = l___private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps(v_self_455_, v_a_456_, v_a_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec_ref(v_a_459_);
lean_dec(v_a_458_);
lean_dec(v_a_457_);
return v_res_463_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0(lean_object* v_00_u03b2_464_, lean_object* v_m_465_, lean_object* v_a_466_){
_start:
{
uint8_t v___x_467_; 
v___x_467_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___redArg(v_m_465_, v_a_466_);
return v___x_467_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0___boxed(lean_object* v_00_u03b2_468_, lean_object* v_m_469_, lean_object* v_a_470_){
_start:
{
uint8_t v_res_471_; lean_object* v_r_472_; 
v_res_471_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0(v_00_u03b2_468_, v_m_469_, v_a_470_);
lean_dec_ref(v_a_470_);
lean_dec_ref(v_m_469_);
v_r_472_ = lean_box(v_res_471_);
return v_r_472_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1(lean_object* v_00_u03b2_473_, lean_object* v_m_474_, lean_object* v_a_475_, lean_object* v_b_476_){
_start:
{
lean_object* v___x_477_; 
v___x_477_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1___redArg(v_m_474_, v_a_475_, v_b_476_);
return v___x_477_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_478_, lean_object* v_a_479_, lean_object* v_x_480_){
_start:
{
uint8_t v___x_481_; 
v___x_481_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___redArg(v_a_479_, v_x_480_);
return v___x_481_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_482_, lean_object* v_a_483_, lean_object* v_x_484_){
_start:
{
uint8_t v_res_485_; lean_object* v_r_486_; 
v_res_485_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__0_spec__2(v_00_u03b2_482_, v_a_483_, v_x_484_);
lean_dec(v_x_484_);
lean_dec_ref(v_a_483_);
v_r_486_ = lean_box(v_res_485_);
return v_r_486_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4(lean_object* v_00_u03b2_487_, lean_object* v_data_488_){
_start:
{
lean_object* v___x_489_; 
v___x_489_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4___redArg(v_data_488_);
return v___x_489_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7(lean_object* v_00_u03b2_490_, lean_object* v_i_491_, lean_object* v_source_492_, lean_object* v_target_493_){
_start:
{
lean_object* v___x_494_; 
v___x_494_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7___redArg(v_i_491_, v_source_492_, v_target_493_);
return v___x_494_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8(lean_object* v_00_u03b2_495_, lean_object* v_x_496_, lean_object* v_x_497_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00Lake_OrdHashSet_insert___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__0_spec__1_spec__4_spec__7_spec__8___redArg(v_x_496_, v_x_497_);
return v___x_498_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(lean_object* v_a_499_, lean_object* v_x_500_){
_start:
{
if (lean_obj_tag(v_x_500_) == 0)
{
uint8_t v___x_501_; 
v___x_501_ = 0;
return v___x_501_;
}
else
{
lean_object* v_key_502_; lean_object* v_tail_503_; lean_object* v_name_504_; lean_object* v_name_505_; uint8_t v___x_506_; 
v_key_502_ = lean_ctor_get(v_x_500_, 0);
v_tail_503_ = lean_ctor_get(v_x_500_, 2);
v_name_504_ = lean_ctor_get(v_key_502_, 1);
v_name_505_ = lean_ctor_get(v_a_499_, 1);
v___x_506_ = lean_name_eq(v_name_504_, v_name_505_);
if (v___x_506_ == 0)
{
v_x_500_ = v_tail_503_;
goto _start;
}
else
{
return v___x_506_;
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg___boxed(lean_object* v_a_508_, lean_object* v_x_509_){
_start:
{
uint8_t v_res_510_; lean_object* v_r_511_; 
v_res_510_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_508_, v_x_509_);
lean_dec(v_x_509_);
lean_dec_ref(v_a_508_);
v_r_511_ = lean_box(v_res_510_);
return v_r_511_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(lean_object* v_m_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_buckets_514_; lean_object* v_name_515_; lean_object* v___x_516_; uint64_t v___y_518_; 
v_buckets_514_ = lean_ctor_get(v_m_512_, 1);
v_name_515_ = lean_ctor_get(v_a_513_, 1);
v___x_516_ = lean_array_get_size(v_buckets_514_);
if (lean_obj_tag(v_name_515_) == 0)
{
uint64_t v___x_532_; 
v___x_532_ = 1723ULL;
v___y_518_ = v___x_532_;
goto v___jp_517_;
}
else
{
uint64_t v_hash_533_; 
v_hash_533_ = lean_ctor_get_uint64(v_name_515_, sizeof(void*)*2);
v___y_518_ = v_hash_533_;
goto v___jp_517_;
}
v___jp_517_:
{
uint64_t v___x_519_; uint64_t v___x_520_; uint64_t v_fold_521_; uint64_t v___x_522_; uint64_t v___x_523_; uint64_t v___x_524_; size_t v___x_525_; size_t v___x_526_; size_t v___x_527_; size_t v___x_528_; size_t v___x_529_; lean_object* v___x_530_; uint8_t v___x_531_; 
v___x_519_ = 32ULL;
v___x_520_ = lean_uint64_shift_right(v___y_518_, v___x_519_);
v_fold_521_ = lean_uint64_xor(v___y_518_, v___x_520_);
v___x_522_ = 16ULL;
v___x_523_ = lean_uint64_shift_right(v_fold_521_, v___x_522_);
v___x_524_ = lean_uint64_xor(v_fold_521_, v___x_523_);
v___x_525_ = lean_uint64_to_usize(v___x_524_);
v___x_526_ = lean_usize_of_nat(v___x_516_);
v___x_527_ = ((size_t)1ULL);
v___x_528_ = lean_usize_sub(v___x_526_, v___x_527_);
v___x_529_ = lean_usize_land(v___x_525_, v___x_528_);
v___x_530_ = lean_array_uget_borrowed(v_buckets_514_, v___x_529_);
v___x_531_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_513_, v___x_530_);
return v___x_531_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg___boxed(lean_object* v_m_534_, lean_object* v_a_535_){
_start:
{
uint8_t v_res_536_; lean_object* v_r_537_; 
v_res_536_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(v_m_534_, v_a_535_);
lean_dec_ref(v_a_535_);
lean_dec_ref(v_m_534_);
v_r_537_ = lean_box(v_res_536_);
return v_r_537_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(lean_object* v_x_538_, lean_object* v_x_539_){
_start:
{
if (lean_obj_tag(v_x_539_) == 0)
{
return v_x_538_;
}
else
{
lean_object* v_key_540_; lean_object* v_value_541_; lean_object* v_tail_542_; lean_object* v___x_544_; uint8_t v_isShared_545_; uint8_t v_isSharedCheck_569_; 
v_key_540_ = lean_ctor_get(v_x_539_, 0);
v_value_541_ = lean_ctor_get(v_x_539_, 1);
v_tail_542_ = lean_ctor_get(v_x_539_, 2);
v_isSharedCheck_569_ = !lean_is_exclusive(v_x_539_);
if (v_isSharedCheck_569_ == 0)
{
v___x_544_ = v_x_539_;
v_isShared_545_ = v_isSharedCheck_569_;
goto v_resetjp_543_;
}
else
{
lean_inc(v_tail_542_);
lean_inc(v_value_541_);
lean_inc(v_key_540_);
lean_dec(v_x_539_);
v___x_544_ = lean_box(0);
v_isShared_545_ = v_isSharedCheck_569_;
goto v_resetjp_543_;
}
v_resetjp_543_:
{
lean_object* v_name_546_; lean_object* v___x_547_; uint64_t v___y_549_; 
v_name_546_ = lean_ctor_get(v_key_540_, 1);
v___x_547_ = lean_array_get_size(v_x_538_);
if (lean_obj_tag(v_name_546_) == 0)
{
uint64_t v___x_567_; 
v___x_567_ = 1723ULL;
v___y_549_ = v___x_567_;
goto v___jp_548_;
}
else
{
uint64_t v_hash_568_; 
v_hash_568_ = lean_ctor_get_uint64(v_name_546_, sizeof(void*)*2);
v___y_549_ = v_hash_568_;
goto v___jp_548_;
}
v___jp_548_:
{
uint64_t v___x_550_; uint64_t v___x_551_; uint64_t v_fold_552_; uint64_t v___x_553_; uint64_t v___x_554_; uint64_t v___x_555_; size_t v___x_556_; size_t v___x_557_; size_t v___x_558_; size_t v___x_559_; size_t v___x_560_; lean_object* v___x_561_; lean_object* v___x_563_; 
v___x_550_ = 32ULL;
v___x_551_ = lean_uint64_shift_right(v___y_549_, v___x_550_);
v_fold_552_ = lean_uint64_xor(v___y_549_, v___x_551_);
v___x_553_ = 16ULL;
v___x_554_ = lean_uint64_shift_right(v_fold_552_, v___x_553_);
v___x_555_ = lean_uint64_xor(v_fold_552_, v___x_554_);
v___x_556_ = lean_uint64_to_usize(v___x_555_);
v___x_557_ = lean_usize_of_nat(v___x_547_);
v___x_558_ = ((size_t)1ULL);
v___x_559_ = lean_usize_sub(v___x_557_, v___x_558_);
v___x_560_ = lean_usize_land(v___x_556_, v___x_559_);
v___x_561_ = lean_array_uget_borrowed(v_x_538_, v___x_560_);
lean_inc(v___x_561_);
if (v_isShared_545_ == 0)
{
lean_ctor_set(v___x_544_, 2, v___x_561_);
v___x_563_ = v___x_544_;
goto v_reusejp_562_;
}
else
{
lean_object* v_reuseFailAlloc_566_; 
v_reuseFailAlloc_566_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_566_, 0, v_key_540_);
lean_ctor_set(v_reuseFailAlloc_566_, 1, v_value_541_);
lean_ctor_set(v_reuseFailAlloc_566_, 2, v___x_561_);
v___x_563_ = v_reuseFailAlloc_566_;
goto v_reusejp_562_;
}
v_reusejp_562_:
{
lean_object* v___x_564_; 
v___x_564_ = lean_array_uset(v_x_538_, v___x_560_, v___x_563_);
v_x_538_ = v___x_564_;
v_x_539_ = v_tail_542_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(lean_object* v_i_570_, lean_object* v_source_571_, lean_object* v_target_572_){
_start:
{
lean_object* v___x_573_; uint8_t v___x_574_; 
v___x_573_ = lean_array_get_size(v_source_571_);
v___x_574_ = lean_nat_dec_lt(v_i_570_, v___x_573_);
if (v___x_574_ == 0)
{
lean_dec_ref(v_source_571_);
lean_dec(v_i_570_);
return v_target_572_;
}
else
{
lean_object* v_es_575_; lean_object* v___x_576_; lean_object* v_source_577_; lean_object* v_target_578_; lean_object* v___x_579_; lean_object* v___x_580_; 
v_es_575_ = lean_array_fget(v_source_571_, v_i_570_);
v___x_576_ = lean_box(0);
v_source_577_ = lean_array_fset(v_source_571_, v_i_570_, v___x_576_);
v_target_578_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(v_target_572_, v_es_575_);
v___x_579_ = lean_unsigned_to_nat(1u);
v___x_580_ = lean_nat_add(v_i_570_, v___x_579_);
lean_dec(v_i_570_);
v_i_570_ = v___x_580_;
v_source_571_ = v_source_577_;
v_target_572_ = v_target_578_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(lean_object* v_data_582_){
_start:
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v_nbuckets_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; lean_object* v___x_589_; lean_object* v___x_590_; 
v___x_583_ = lean_array_get_size(v_data_582_);
v___x_584_ = lean_unsigned_to_nat(2u);
v_nbuckets_585_ = lean_nat_mul(v___x_583_, v___x_584_);
v___x_586_ = lean_unsigned_to_nat(0u);
v___x_587_ = lean_box(0);
v___x_588_ = lean_mk_array(v_nbuckets_585_, v___x_587_);
v___x_589_ = lean_array_propagate_mark(v_data_582_, v___x_588_);
v___x_590_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(v___x_586_, v_data_582_, v___x_589_);
return v___x_590_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(lean_object* v_m_591_, lean_object* v_a_592_, lean_object* v_b_593_){
_start:
{
lean_object* v_size_594_; lean_object* v_buckets_595_; lean_object* v_name_596_; lean_object* v___x_597_; uint64_t v___y_599_; 
v_size_594_ = lean_ctor_get(v_m_591_, 0);
v_buckets_595_ = lean_ctor_get(v_m_591_, 1);
v_name_596_ = lean_ctor_get(v_a_592_, 1);
v___x_597_ = lean_array_get_size(v_buckets_595_);
if (lean_obj_tag(v_name_596_) == 0)
{
uint64_t v___x_636_; 
v___x_636_ = 1723ULL;
v___y_599_ = v___x_636_;
goto v___jp_598_;
}
else
{
uint64_t v_hash_637_; 
v_hash_637_ = lean_ctor_get_uint64(v_name_596_, sizeof(void*)*2);
v___y_599_ = v_hash_637_;
goto v___jp_598_;
}
v___jp_598_:
{
uint64_t v___x_600_; uint64_t v___x_601_; uint64_t v_fold_602_; uint64_t v___x_603_; uint64_t v___x_604_; uint64_t v___x_605_; size_t v___x_606_; size_t v___x_607_; size_t v___x_608_; size_t v___x_609_; size_t v___x_610_; lean_object* v_bkt_611_; uint8_t v___x_612_; 
v___x_600_ = 32ULL;
v___x_601_ = lean_uint64_shift_right(v___y_599_, v___x_600_);
v_fold_602_ = lean_uint64_xor(v___y_599_, v___x_601_);
v___x_603_ = 16ULL;
v___x_604_ = lean_uint64_shift_right(v_fold_602_, v___x_603_);
v___x_605_ = lean_uint64_xor(v_fold_602_, v___x_604_);
v___x_606_ = lean_uint64_to_usize(v___x_605_);
v___x_607_ = lean_usize_of_nat(v___x_597_);
v___x_608_ = ((size_t)1ULL);
v___x_609_ = lean_usize_sub(v___x_607_, v___x_608_);
v___x_610_ = lean_usize_land(v___x_606_, v___x_609_);
v_bkt_611_ = lean_array_uget_borrowed(v_buckets_595_, v___x_610_);
v___x_612_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_592_, v_bkt_611_);
if (v___x_612_ == 0)
{
lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_633_; 
lean_inc_ref(v_buckets_595_);
lean_inc(v_size_594_);
v_isSharedCheck_633_ = !lean_is_exclusive(v_m_591_);
if (v_isSharedCheck_633_ == 0)
{
lean_object* v_unused_634_; lean_object* v_unused_635_; 
v_unused_634_ = lean_ctor_get(v_m_591_, 1);
lean_dec(v_unused_634_);
v_unused_635_ = lean_ctor_get(v_m_591_, 0);
lean_dec(v_unused_635_);
v___x_614_ = v_m_591_;
v_isShared_615_ = v_isSharedCheck_633_;
goto v_resetjp_613_;
}
else
{
lean_dec(v_m_591_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_633_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
lean_object* v___x_616_; lean_object* v_size_x27_617_; lean_object* v___x_618_; lean_object* v_buckets_x27_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; uint8_t v___x_625_; 
v___x_616_ = lean_unsigned_to_nat(1u);
v_size_x27_617_ = lean_nat_add(v_size_594_, v___x_616_);
lean_dec(v_size_594_);
lean_inc(v_bkt_611_);
v___x_618_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_618_, 0, v_a_592_);
lean_ctor_set(v___x_618_, 1, v_b_593_);
lean_ctor_set(v___x_618_, 2, v_bkt_611_);
v_buckets_x27_619_ = lean_array_uset(v_buckets_595_, v___x_610_, v___x_618_);
v___x_620_ = lean_unsigned_to_nat(4u);
v___x_621_ = lean_nat_mul(v_size_x27_617_, v___x_620_);
v___x_622_ = lean_unsigned_to_nat(3u);
v___x_623_ = lean_nat_div(v___x_621_, v___x_622_);
lean_dec(v___x_621_);
v___x_624_ = lean_array_get_size(v_buckets_x27_619_);
v___x_625_ = lean_nat_dec_le(v___x_623_, v___x_624_);
lean_dec(v___x_623_);
if (v___x_625_ == 0)
{
lean_object* v_val_626_; lean_object* v___x_628_; 
v_val_626_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(v_buckets_x27_619_);
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 1, v_val_626_);
lean_ctor_set(v___x_614_, 0, v_size_x27_617_);
v___x_628_ = v___x_614_;
goto v_reusejp_627_;
}
else
{
lean_object* v_reuseFailAlloc_629_; 
v_reuseFailAlloc_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_629_, 0, v_size_x27_617_);
lean_ctor_set(v_reuseFailAlloc_629_, 1, v_val_626_);
v___x_628_ = v_reuseFailAlloc_629_;
goto v_reusejp_627_;
}
v_reusejp_627_:
{
return v___x_628_;
}
}
else
{
lean_object* v___x_631_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 1, v_buckets_x27_619_);
lean_ctor_set(v___x_614_, 0, v_size_x27_617_);
v___x_631_ = v___x_614_;
goto v_reusejp_630_;
}
else
{
lean_object* v_reuseFailAlloc_632_; 
v_reuseFailAlloc_632_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_632_, 0, v_size_x27_617_);
lean_ctor_set(v_reuseFailAlloc_632_, 1, v_buckets_x27_619_);
v___x_631_ = v_reuseFailAlloc_632_;
goto v_reusejp_630_;
}
v_reusejp_630_:
{
return v___x_631_;
}
}
}
}
else
{
lean_dec(v_b_593_);
lean_dec_ref(v_a_592_);
return v_m_591_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(lean_object* v_as_638_, size_t v_sz_639_, size_t v_i_640_, lean_object* v_b_641_, lean_object* v___y_642_){
_start:
{
lean_object* v_a_645_; lean_object* v_a_646_; uint8_t v___x_650_; 
v___x_650_ = lean_usize_dec_lt(v_i_640_, v_sz_639_);
if (v___x_650_ == 0)
{
lean_object* v___x_651_; 
v___x_651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_651_, 0, v_b_641_);
lean_ctor_set(v___x_651_, 1, v___y_642_);
return v___x_651_;
}
else
{
lean_object* v_fst_652_; lean_object* v_snd_653_; lean_object* v___x_655_; uint8_t v_isShared_656_; uint8_t v_isSharedCheck_668_; 
v_fst_652_ = lean_ctor_get(v_b_641_, 0);
v_snd_653_ = lean_ctor_get(v_b_641_, 1);
v_isSharedCheck_668_ = !lean_is_exclusive(v_b_641_);
if (v_isSharedCheck_668_ == 0)
{
v___x_655_ = v_b_641_;
v_isShared_656_ = v_isSharedCheck_668_;
goto v_resetjp_654_;
}
else
{
lean_inc(v_snd_653_);
lean_inc(v_fst_652_);
lean_dec(v_b_641_);
v___x_655_ = lean_box(0);
v_isShared_656_ = v_isSharedCheck_668_;
goto v_resetjp_654_;
}
v_resetjp_654_:
{
lean_object* v_a_657_; uint8_t v___x_658_; 
v_a_657_ = lean_array_uget_borrowed(v_as_638_, v_i_640_);
v___x_658_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(v_snd_653_, v_a_657_);
if (v___x_658_ == 0)
{
lean_object* v___x_659_; lean_object* v___x_660_; lean_object* v___x_661_; lean_object* v___x_663_; 
v___x_659_ = lean_box(0);
lean_inc_n(v_a_657_, 2);
v___x_660_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(v_snd_653_, v_a_657_, v___x_659_);
v___x_661_ = lean_array_push(v_fst_652_, v_a_657_);
if (v_isShared_656_ == 0)
{
lean_ctor_set(v___x_655_, 1, v___x_660_);
lean_ctor_set(v___x_655_, 0, v___x_661_);
v___x_663_ = v___x_655_;
goto v_reusejp_662_;
}
else
{
lean_object* v_reuseFailAlloc_664_; 
v_reuseFailAlloc_664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_664_, 0, v___x_661_);
lean_ctor_set(v_reuseFailAlloc_664_, 1, v___x_660_);
v___x_663_ = v_reuseFailAlloc_664_;
goto v_reusejp_662_;
}
v_reusejp_662_:
{
v_a_645_ = v___x_663_;
v_a_646_ = v___y_642_;
goto v___jp_644_;
}
}
else
{
lean_object* v___x_666_; 
if (v_isShared_656_ == 0)
{
v___x_666_ = v___x_655_;
goto v_reusejp_665_;
}
else
{
lean_object* v_reuseFailAlloc_667_; 
v_reuseFailAlloc_667_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_667_, 0, v_fst_652_);
lean_ctor_set(v_reuseFailAlloc_667_, 1, v_snd_653_);
v___x_666_ = v_reuseFailAlloc_667_;
goto v_reusejp_665_;
}
v_reusejp_665_:
{
v_a_645_ = v___x_666_;
v_a_646_ = v___y_642_;
goto v___jp_644_;
}
}
}
}
v___jp_644_:
{
size_t v___x_647_; size_t v___x_648_; 
v___x_647_ = ((size_t)1ULL);
v___x_648_ = lean_usize_add(v_i_640_, v___x_647_);
v_i_640_ = v___x_648_;
v_b_641_ = v_a_645_;
v___y_642_ = v_a_646_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg___boxed(lean_object* v_as_669_, lean_object* v_sz_670_, lean_object* v_i_671_, lean_object* v_b_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
size_t v_sz_boxed_675_; size_t v_i_boxed_676_; lean_object* v_res_677_; 
v_sz_boxed_675_ = lean_unbox_usize(v_sz_670_);
lean_dec(v_sz_670_);
v_i_boxed_676_ = lean_unbox_usize(v_i_671_);
lean_dec(v_i_671_);
v_res_677_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(v_as_669_, v_sz_boxed_675_, v_i_boxed_676_, v_b_672_, v___y_673_);
lean_dec_ref(v_as_669_);
return v_res_677_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(lean_object* v_self_683_, lean_object* v_as_684_, size_t v_sz_685_, size_t v_i_686_, lean_object* v_b_687_, lean_object* v___y_688_, lean_object* v___y_689_, lean_object* v___y_690_, lean_object* v___y_691_, lean_object* v___y_692_, lean_object* v___y_693_){
_start:
{
lean_object* v_a_696_; lean_object* v_a_697_; uint8_t v___x_699_; 
v___x_699_ = lean_usize_dec_lt(v_i_686_, v_sz_685_);
if (v___x_699_ == 0)
{
lean_object* v___x_700_; 
lean_dec_ref(v___y_688_);
lean_dec_ref(v_self_683_);
v___x_700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_700_, 0, v_b_687_);
lean_ctor_set(v___x_700_, 1, v___y_693_);
return v___x_700_;
}
else
{
lean_object* v_fst_701_; lean_object* v_snd_702_; lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_802_; 
v_fst_701_ = lean_ctor_get(v_b_687_, 0);
v_snd_702_ = lean_ctor_get(v_b_687_, 1);
v_isSharedCheck_802_ = !lean_is_exclusive(v_b_687_);
if (v_isSharedCheck_802_ == 0)
{
v___x_704_ = v_b_687_;
v_isShared_705_ = v_isSharedCheck_802_;
goto v_resetjp_703_;
}
else
{
lean_inc(v_snd_702_);
lean_inc(v_fst_701_);
lean_dec(v_b_687_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_802_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v_targetMods_707_; lean_object* v___y_708_; lean_object* v___y_709_; lean_object* v___y_710_; lean_object* v___y_711_; lean_object* v___y_712_; lean_object* v___y_713_; lean_object* v_mods_736_; lean_object* v_a_737_; lean_object* v___x_773_; 
v_mods_736_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0));
v_a_737_ = lean_array_uget_borrowed(v_as_684_, v_i_686_);
v___x_773_ = l_Lake_Package_findTargetDecl_x3f(v_a_737_, v_self_683_);
if (lean_obj_tag(v___x_773_) == 0)
{
goto v___jp_738_;
}
else
{
lean_object* v_val_774_; lean_object* v_name_775_; lean_object* v_kind_776_; lean_object* v_config_777_; lean_object* v___x_779_; uint8_t v_isShared_780_; uint8_t v_isSharedCheck_800_; 
v_val_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_val_774_);
lean_dec_ref_known(v___x_773_, 1);
v_name_775_ = lean_ctor_get(v_val_774_, 1);
v_kind_776_ = lean_ctor_get(v_val_774_, 2);
v_config_777_ = lean_ctor_get(v_val_774_, 3);
v_isSharedCheck_800_ = !lean_is_exclusive(v_val_774_);
if (v_isSharedCheck_800_ == 0)
{
lean_object* v_unused_801_; 
v_unused_801_ = lean_ctor_get(v_val_774_, 0);
lean_dec(v_unused_801_);
v___x_779_ = v_val_774_;
v_isShared_780_ = v_isSharedCheck_800_;
goto v_resetjp_778_;
}
else
{
lean_inc(v_config_777_);
lean_inc(v_kind_776_);
lean_inc(v_name_775_);
lean_dec(v_val_774_);
v___x_779_ = lean_box(0);
v_isShared_780_ = v_isSharedCheck_800_;
goto v_resetjp_778_;
}
v_resetjp_778_:
{
lean_object* v___x_781_; uint8_t v___x_782_; 
v___x_781_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__2));
v___x_782_ = lean_name_eq(v_kind_776_, v___x_781_);
lean_dec(v_kind_776_);
if (v___x_782_ == 0)
{
lean_del_object(v___x_779_);
lean_dec(v_config_777_);
lean_dec(v_name_775_);
goto v___jp_738_;
}
else
{
lean_object* v_keyName_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_788_; 
v_keyName_783_ = lean_ctor_get(v_self_683_, 2);
lean_inc(v_name_775_);
lean_inc_ref(v_self_683_);
v___x_784_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_784_, 0, v_self_683_);
lean_ctor_set(v___x_784_, 1, v_name_775_);
lean_ctor_set(v___x_784_, 2, v_config_777_);
v___x_785_ = l_Lake_LeanLib_modulesFacet;
lean_inc(v_keyName_783_);
v___x_786_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_786_, 0, v_keyName_783_);
lean_ctor_set(v___x_786_, 1, v_name_775_);
if (v_isShared_780_ == 0)
{
lean_ctor_set_tag(v___x_779_, 1);
lean_ctor_set(v___x_779_, 3, v___x_785_);
lean_ctor_set(v___x_779_, 2, v___x_784_);
lean_ctor_set(v___x_779_, 1, v___x_781_);
lean_ctor_set(v___x_779_, 0, v___x_786_);
v___x_788_ = v___x_779_;
goto v_reusejp_787_;
}
else
{
lean_object* v_reuseFailAlloc_799_; 
v_reuseFailAlloc_799_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_799_, 0, v___x_786_);
lean_ctor_set(v_reuseFailAlloc_799_, 1, v___x_781_);
lean_ctor_set(v_reuseFailAlloc_799_, 2, v___x_784_);
lean_ctor_set(v_reuseFailAlloc_799_, 3, v___x_785_);
v___x_788_ = v_reuseFailAlloc_799_;
goto v_reusejp_787_;
}
v_reusejp_787_:
{
lean_object* v___x_789_; 
lean_inc_ref(v___y_688_);
lean_inc_ref(v___y_692_);
lean_inc_ref(v___y_691_);
lean_inc(v___y_690_);
lean_inc(v___y_689_);
v___x_789_ = lean_apply_7(v___y_688_, v___x_788_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, lean_box(0));
if (lean_obj_tag(v___x_789_) == 0)
{
lean_object* v_a_790_; lean_object* v_a_791_; lean_object* v___x_792_; 
v_a_790_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_790_);
v_a_791_ = lean_ctor_get(v___x_789_, 1);
lean_inc(v_a_791_);
lean_dec_ref_known(v___x_789_, 2);
v___x_792_ = l_Lake_Job_await___redArg(v_a_790_, v_a_791_);
if (lean_obj_tag(v___x_792_) == 0)
{
lean_object* v_a_793_; lean_object* v_a_794_; 
v_a_793_ = lean_ctor_get(v___x_792_, 0);
lean_inc(v_a_793_);
v_a_794_ = lean_ctor_get(v___x_792_, 1);
lean_inc(v_a_794_);
lean_dec_ref_known(v___x_792_, 2);
lean_inc_ref(v___y_688_);
v_targetMods_707_ = v_a_793_;
v___y_708_ = v___y_688_;
v___y_709_ = v___y_689_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v_a_794_;
goto v___jp_706_;
}
else
{
lean_object* v_a_795_; lean_object* v_a_796_; 
lean_del_object(v___x_704_);
lean_dec(v_snd_702_);
lean_dec(v_fst_701_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v_self_683_);
v_a_795_ = lean_ctor_get(v___x_792_, 0);
lean_inc(v_a_795_);
v_a_796_ = lean_ctor_get(v___x_792_, 1);
lean_inc(v_a_796_);
lean_dec_ref_known(v___x_792_, 2);
v_a_696_ = v_a_795_;
v_a_697_ = v_a_796_;
goto v___jp_695_;
}
}
else
{
lean_object* v_a_797_; lean_object* v_a_798_; 
lean_del_object(v___x_704_);
lean_dec(v_snd_702_);
lean_dec(v_fst_701_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v_self_683_);
v_a_797_ = lean_ctor_get(v___x_789_, 0);
lean_inc(v_a_797_);
v_a_798_ = lean_ctor_get(v___x_789_, 1);
lean_inc(v_a_798_);
lean_dec_ref_known(v___x_789_, 2);
v_a_696_ = v_a_797_;
v_a_697_ = v_a_798_;
goto v___jp_695_;
}
}
}
}
}
v___jp_706_:
{
lean_object* v___x_715_; 
lean_dec_ref(v___y_708_);
if (v_isShared_705_ == 0)
{
v___x_715_ = v___x_704_;
goto v_reusejp_714_;
}
else
{
lean_object* v_reuseFailAlloc_735_; 
v_reuseFailAlloc_735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_735_, 0, v_fst_701_);
lean_ctor_set(v_reuseFailAlloc_735_, 1, v_snd_702_);
v___x_715_ = v_reuseFailAlloc_735_;
goto v_reusejp_714_;
}
v_reusejp_714_:
{
size_t v_sz_716_; size_t v___x_717_; lean_object* v___x_718_; 
v_sz_716_ = lean_array_size(v_targetMods_707_);
v___x_717_ = ((size_t)0ULL);
v___x_718_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(v_targetMods_707_, v_sz_716_, v___x_717_, v___x_715_, v___y_713_);
lean_dec_ref(v_targetMods_707_);
if (lean_obj_tag(v___x_718_) == 0)
{
lean_object* v_a_719_; lean_object* v_a_720_; lean_object* v_fst_721_; lean_object* v_snd_722_; lean_object* v___x_724_; uint8_t v_isShared_725_; uint8_t v_isSharedCheck_732_; 
v_a_719_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_a_719_);
v_a_720_ = lean_ctor_get(v___x_718_, 1);
lean_inc(v_a_720_);
lean_dec_ref_known(v___x_718_, 2);
v_fst_721_ = lean_ctor_get(v_a_719_, 0);
v_snd_722_ = lean_ctor_get(v_a_719_, 1);
v_isSharedCheck_732_ = !lean_is_exclusive(v_a_719_);
if (v_isSharedCheck_732_ == 0)
{
v___x_724_ = v_a_719_;
v_isShared_725_ = v_isSharedCheck_732_;
goto v_resetjp_723_;
}
else
{
lean_inc(v_snd_722_);
lean_inc(v_fst_721_);
lean_dec(v_a_719_);
v___x_724_ = lean_box(0);
v_isShared_725_ = v_isSharedCheck_732_;
goto v_resetjp_723_;
}
v_resetjp_723_:
{
lean_object* v___x_727_; 
if (v_isShared_725_ == 0)
{
v___x_727_ = v___x_724_;
goto v_reusejp_726_;
}
else
{
lean_object* v_reuseFailAlloc_731_; 
v_reuseFailAlloc_731_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_731_, 0, v_fst_721_);
lean_ctor_set(v_reuseFailAlloc_731_, 1, v_snd_722_);
v___x_727_ = v_reuseFailAlloc_731_;
goto v_reusejp_726_;
}
v_reusejp_726_:
{
size_t v___x_728_; size_t v___x_729_; 
v___x_728_ = ((size_t)1ULL);
v___x_729_ = lean_usize_add(v_i_686_, v___x_728_);
v_i_686_ = v___x_729_;
v_b_687_ = v___x_727_;
v___y_693_ = v_a_720_;
goto _start;
}
}
}
else
{
lean_object* v_a_733_; lean_object* v_a_734_; 
lean_dec_ref(v___y_688_);
lean_dec_ref(v_self_683_);
v_a_733_ = lean_ctor_get(v___x_718_, 0);
lean_inc(v_a_733_);
v_a_734_ = lean_ctor_get(v___x_718_, 1);
lean_inc(v_a_734_);
lean_dec_ref_known(v___x_718_, 2);
v_a_696_ = v_a_733_;
v_a_697_ = v_a_734_;
goto v___jp_695_;
}
}
}
v___jp_738_:
{
lean_object* v___x_739_; 
v___x_739_ = l_Lake_Package_findTargetDecl_x3f(v_a_737_, v_self_683_);
if (lean_obj_tag(v___x_739_) == 0)
{
lean_inc_ref(v___y_688_);
v_targetMods_707_ = v_mods_736_;
v___y_708_ = v___y_688_;
v___y_709_ = v___y_689_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v___y_693_;
goto v___jp_706_;
}
else
{
lean_object* v_val_740_; lean_object* v_name_741_; lean_object* v_kind_742_; lean_object* v_config_743_; lean_object* v___x_745_; uint8_t v_isShared_746_; uint8_t v_isSharedCheck_771_; 
v_val_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_val_740_);
lean_dec_ref_known(v___x_739_, 1);
v_name_741_ = lean_ctor_get(v_val_740_, 1);
v_kind_742_ = lean_ctor_get(v_val_740_, 2);
v_config_743_ = lean_ctor_get(v_val_740_, 3);
v_isSharedCheck_771_ = !lean_is_exclusive(v_val_740_);
if (v_isSharedCheck_771_ == 0)
{
lean_object* v_unused_772_; 
v_unused_772_ = lean_ctor_get(v_val_740_, 0);
lean_dec(v_unused_772_);
v___x_745_ = v_val_740_;
v_isShared_746_ = v_isSharedCheck_771_;
goto v_resetjp_744_;
}
else
{
lean_inc(v_config_743_);
lean_inc(v_kind_742_);
lean_inc(v_name_741_);
lean_dec(v_val_740_);
v___x_745_ = lean_box(0);
v_isShared_746_ = v_isSharedCheck_771_;
goto v_resetjp_744_;
}
v_resetjp_744_:
{
lean_object* v___x_747_; uint8_t v___x_748_; 
v___x_747_ = l_Lake_LeanExe_keyword;
v___x_748_ = lean_name_eq(v_kind_742_, v___x_747_);
lean_dec(v_kind_742_);
if (v___x_748_ == 0)
{
lean_del_object(v___x_745_);
lean_dec(v_config_743_);
lean_dec(v_name_741_);
lean_inc_ref(v___y_688_);
v_targetMods_707_ = v_mods_736_;
v___y_708_ = v___y_688_;
v___y_709_ = v___y_689_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v___y_693_;
goto v___jp_706_;
}
else
{
lean_object* v_root_749_; lean_object* v_keyName_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_758_; 
v_root_749_ = lean_ctor_get(v_config_743_, 2);
lean_inc_n(v_root_749_, 2);
v_keyName_750_ = lean_ctor_get(v_self_683_, 2);
v___x_751_ = l_Lake_LeanExeConfig_toLeanLibConfig___redArg(v_config_743_);
lean_dec(v_config_743_);
lean_inc_ref(v_self_683_);
v___x_752_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_752_, 0, v_self_683_);
lean_ctor_set(v___x_752_, 1, v_name_741_);
lean_ctor_set(v___x_752_, 2, v___x_751_);
v___x_753_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_753_, 0, v___x_752_);
lean_ctor_set(v___x_753_, 1, v_root_749_);
v___x_754_ = l_Lake_Module_transImportsFacet;
lean_inc(v_keyName_750_);
v___x_755_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_755_, 0, v_keyName_750_);
lean_ctor_set(v___x_755_, 1, v_root_749_);
v___x_756_ = l_Lake_Module_keyword;
lean_inc_ref(v___x_753_);
if (v_isShared_746_ == 0)
{
lean_ctor_set_tag(v___x_745_, 1);
lean_ctor_set(v___x_745_, 3, v___x_754_);
lean_ctor_set(v___x_745_, 2, v___x_753_);
lean_ctor_set(v___x_745_, 1, v___x_756_);
lean_ctor_set(v___x_745_, 0, v___x_755_);
v___x_758_ = v___x_745_;
goto v_reusejp_757_;
}
else
{
lean_object* v_reuseFailAlloc_770_; 
v_reuseFailAlloc_770_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v_reuseFailAlloc_770_, 0, v___x_755_);
lean_ctor_set(v_reuseFailAlloc_770_, 1, v___x_756_);
lean_ctor_set(v_reuseFailAlloc_770_, 2, v___x_753_);
lean_ctor_set(v_reuseFailAlloc_770_, 3, v___x_754_);
v___x_758_ = v_reuseFailAlloc_770_;
goto v_reusejp_757_;
}
v_reusejp_757_:
{
lean_object* v___x_759_; 
lean_inc_ref(v___y_688_);
lean_inc_ref(v___y_692_);
lean_inc_ref(v___y_691_);
lean_inc(v___y_690_);
lean_inc(v___y_689_);
v___x_759_ = lean_apply_7(v___y_688_, v___x_758_, v___y_689_, v___y_690_, v___y_691_, v___y_692_, v___y_693_, lean_box(0));
if (lean_obj_tag(v___x_759_) == 0)
{
lean_object* v_a_760_; lean_object* v_a_761_; lean_object* v___x_762_; 
v_a_760_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_760_);
v_a_761_ = lean_ctor_get(v___x_759_, 1);
lean_inc(v_a_761_);
lean_dec_ref_known(v___x_759_, 2);
v___x_762_ = l_Lake_Job_await___redArg(v_a_760_, v_a_761_);
if (lean_obj_tag(v___x_762_) == 0)
{
lean_object* v_a_763_; lean_object* v_a_764_; lean_object* v___x_765_; 
v_a_763_ = lean_ctor_get(v___x_762_, 0);
lean_inc(v_a_763_);
v_a_764_ = lean_ctor_get(v___x_762_, 1);
lean_inc(v_a_764_);
lean_dec_ref_known(v___x_762_, 2);
v___x_765_ = lean_array_push(v_a_763_, v___x_753_);
lean_inc_ref(v___y_688_);
v_targetMods_707_ = v___x_765_;
v___y_708_ = v___y_688_;
v___y_709_ = v___y_689_;
v___y_710_ = v___y_690_;
v___y_711_ = v___y_691_;
v___y_712_ = v___y_692_;
v___y_713_ = v_a_764_;
goto v___jp_706_;
}
else
{
lean_object* v_a_766_; lean_object* v_a_767_; 
lean_dec_ref_known(v___x_753_, 2);
lean_del_object(v___x_704_);
lean_dec(v_snd_702_);
lean_dec(v_fst_701_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v_self_683_);
v_a_766_ = lean_ctor_get(v___x_762_, 0);
lean_inc(v_a_766_);
v_a_767_ = lean_ctor_get(v___x_762_, 1);
lean_inc(v_a_767_);
lean_dec_ref_known(v___x_762_, 2);
v_a_696_ = v_a_766_;
v_a_697_ = v_a_767_;
goto v___jp_695_;
}
}
else
{
lean_object* v_a_768_; lean_object* v_a_769_; 
lean_dec_ref_known(v___x_753_, 2);
lean_del_object(v___x_704_);
lean_dec(v_snd_702_);
lean_dec(v_fst_701_);
lean_dec_ref(v___y_688_);
lean_dec_ref(v_self_683_);
v_a_768_ = lean_ctor_get(v___x_759_, 0);
lean_inc(v_a_768_);
v_a_769_ = lean_ctor_get(v___x_759_, 1);
lean_inc(v_a_769_);
lean_dec_ref_known(v___x_759_, 2);
v_a_696_ = v_a_768_;
v_a_697_ = v_a_769_;
goto v___jp_695_;
}
}
}
}
}
}
}
}
v___jp_695_:
{
lean_object* v___x_698_; 
v___x_698_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_698_, 0, v_a_696_);
lean_ctor_set(v___x_698_, 1, v_a_697_);
return v___x_698_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___boxed(lean_object* v_self_803_, lean_object* v_as_804_, lean_object* v_sz_805_, lean_object* v_i_806_, lean_object* v_b_807_, lean_object* v___y_808_, lean_object* v___y_809_, lean_object* v___y_810_, lean_object* v___y_811_, lean_object* v___y_812_, lean_object* v___y_813_, lean_object* v___y_814_){
_start:
{
size_t v_sz_boxed_815_; size_t v_i_boxed_816_; lean_object* v_res_817_; 
v_sz_boxed_815_ = lean_unbox_usize(v_sz_805_);
lean_dec(v_sz_805_);
v_i_boxed_816_ = lean_unbox_usize(v_i_806_);
lean_dec(v_i_806_);
v_res_817_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(v_self_803_, v_as_804_, v_sz_boxed_815_, v_i_boxed_816_, v_b_807_, v___y_808_, v___y_809_, v___y_810_, v___y_811_, v___y_812_, v___y_813_);
lean_dec_ref(v___y_812_);
lean_dec_ref(v___y_811_);
lean_dec(v___y_810_);
lean_dec(v___y_809_);
lean_dec_ref(v_as_804_);
return v_res_817_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0(lean_object* v_self_818_, lean_object* v_defaultTargets_819_, size_t v_sz_820_, size_t v___x_821_, lean_object* v___x_822_, lean_object* v___x_823_, lean_object* v___x_824_, lean_object* v___y_825_, lean_object* v___y_826_, lean_object* v___y_827_, lean_object* v___y_828_, lean_object* v___y_829_, lean_object* v___y_830_){
_start:
{
lean_object* v___x_832_; 
v___x_832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3(v_self_818_, v_defaultTargets_819_, v_sz_820_, v___x_821_, v___x_822_, v___y_825_, v___y_826_, v___y_827_, v___y_828_, v___y_829_, v___y_830_);
if (lean_obj_tag(v___x_832_) == 0)
{
lean_object* v_a_833_; lean_object* v_a_834_; lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_858_; 
v_a_833_ = lean_ctor_get(v___x_832_, 0);
v_a_834_ = lean_ctor_get(v___x_832_, 1);
v_isSharedCheck_858_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_858_ == 0)
{
v___x_836_ = v___x_832_;
v_isShared_837_ = v_isSharedCheck_858_;
goto v_resetjp_835_;
}
else
{
lean_inc(v_a_834_);
lean_inc(v_a_833_);
lean_dec(v___x_832_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_858_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_fst_838_; lean_object* v___x_840_; uint8_t v_isShared_841_; uint8_t v_isSharedCheck_856_; 
v_fst_838_ = lean_ctor_get(v_a_833_, 0);
v_isSharedCheck_856_ = !lean_is_exclusive(v_a_833_);
if (v_isSharedCheck_856_ == 0)
{
lean_object* v_unused_857_; 
v_unused_857_ = lean_ctor_get(v_a_833_, 1);
lean_dec(v_unused_857_);
v___x_840_ = v_a_833_;
v_isShared_841_ = v_isSharedCheck_856_;
goto v_resetjp_839_;
}
else
{
lean_inc(v_fst_838_);
lean_dec(v_a_833_);
v___x_840_ = lean_box(0);
v_isShared_841_ = v_isSharedCheck_856_;
goto v_resetjp_839_;
}
v_resetjp_839_:
{
lean_object* v___x_842_; lean_object* v___x_843_; uint8_t v___x_844_; uint8_t v___x_845_; lean_object* v___x_846_; lean_object* v___x_847_; lean_object* v___x_849_; 
v___x_842_ = lean_mk_empty_array_with_capacity(v___x_823_);
v___x_843_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_844_ = 0;
v___x_845_ = 0;
v___x_846_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_847_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_847_, 0, v___x_842_);
lean_ctor_set(v___x_847_, 1, v___x_846_);
lean_ctor_set(v___x_847_, 2, v___x_823_);
lean_ctor_set_uint8(v___x_847_, sizeof(void*)*3, v___x_844_);
lean_ctor_set_uint8(v___x_847_, sizeof(void*)*3 + 1, v___x_845_);
lean_ctor_set_uint8(v___x_847_, sizeof(void*)*3 + 2, v___x_845_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 1, v___x_847_);
lean_ctor_set(v___x_836_, 0, v_fst_838_);
v___x_849_ = v___x_836_;
goto v_reusejp_848_;
}
else
{
lean_object* v_reuseFailAlloc_855_; 
v_reuseFailAlloc_855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_855_, 0, v_fst_838_);
lean_ctor_set(v_reuseFailAlloc_855_, 1, v___x_847_);
v___x_849_ = v_reuseFailAlloc_855_;
goto v_reusejp_848_;
}
v_reusejp_848_:
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_853_; 
v___x_850_ = lean_task_pure(v___x_849_);
v___x_851_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_851_, 0, v___x_850_);
lean_ctor_set(v___x_851_, 1, v___x_824_);
lean_ctor_set(v___x_851_, 2, v___x_843_);
lean_ctor_set_uint8(v___x_851_, sizeof(void*)*3, v___x_845_);
if (v_isShared_841_ == 0)
{
lean_ctor_set(v___x_840_, 1, v_a_834_);
lean_ctor_set(v___x_840_, 0, v___x_851_);
v___x_853_ = v___x_840_;
goto v_reusejp_852_;
}
else
{
lean_object* v_reuseFailAlloc_854_; 
v_reuseFailAlloc_854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_854_, 0, v___x_851_);
lean_ctor_set(v_reuseFailAlloc_854_, 1, v_a_834_);
v___x_853_ = v_reuseFailAlloc_854_;
goto v_reusejp_852_;
}
v_reusejp_852_:
{
return v___x_853_;
}
}
}
}
}
else
{
lean_object* v_a_859_; lean_object* v_a_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_867_; 
lean_dec(v___x_824_);
lean_dec(v___x_823_);
v_a_859_ = lean_ctor_get(v___x_832_, 0);
v_a_860_ = lean_ctor_get(v___x_832_, 1);
v_isSharedCheck_867_ = !lean_is_exclusive(v___x_832_);
if (v_isSharedCheck_867_ == 0)
{
v___x_862_ = v___x_832_;
v_isShared_863_ = v_isSharedCheck_867_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_a_860_);
lean_inc(v_a_859_);
lean_dec(v___x_832_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_867_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v___x_865_; 
if (v_isShared_863_ == 0)
{
v___x_865_ = v___x_862_;
goto v_reusejp_864_;
}
else
{
lean_object* v_reuseFailAlloc_866_; 
v_reuseFailAlloc_866_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_866_, 0, v_a_859_);
lean_ctor_set(v_reuseFailAlloc_866_, 1, v_a_860_);
v___x_865_ = v_reuseFailAlloc_866_;
goto v_reusejp_864_;
}
v_reusejp_864_:
{
return v___x_865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0___boxed(lean_object* v_self_868_, lean_object* v_defaultTargets_869_, lean_object* v_sz_870_, lean_object* v___x_871_, lean_object* v___x_872_, lean_object* v___x_873_, lean_object* v___x_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_){
_start:
{
size_t v_sz_boxed_882_; size_t v___x_15567__boxed_883_; lean_object* v_res_884_; 
v_sz_boxed_882_ = lean_unbox_usize(v_sz_870_);
lean_dec(v_sz_870_);
v___x_15567__boxed_883_ = lean_unbox_usize(v___x_871_);
lean_dec(v___x_871_);
v_res_884_ = l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0(v_self_868_, v_defaultTargets_869_, v_sz_boxed_882_, v___x_15567__boxed_883_, v___x_872_, v___x_873_, v___x_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_);
lean_dec_ref(v___y_879_);
lean_dec_ref(v___y_878_);
lean_dec(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v_defaultTargets_869_);
return v_res_884_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0(void){
_start:
{
lean_object* v___x_885_; lean_object* v___x_886_; lean_object* v___x_887_; 
v___x_885_ = lean_box(0);
v___x_886_ = lean_unsigned_to_nat(16u);
v___x_887_ = lean_mk_array(v___x_886_, v___x_885_);
return v___x_887_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1(void){
_start:
{
lean_object* v___x_888_; lean_object* v___x_889_; lean_object* v_seen_890_; 
v___x_888_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0, &l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__0);
v___x_889_ = lean_unsigned_to_nat(0u);
v_seen_890_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_seen_890_, 0, v___x_889_);
lean_ctor_set(v_seen_890_, 1, v___x_888_);
return v_seen_890_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2(void){
_start:
{
lean_object* v_seen_891_; lean_object* v_mods_892_; lean_object* v___x_893_; 
v_seen_891_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1, &l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__1);
v_mods_892_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__3___closed__0));
v___x_893_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_893_, 0, v_mods_892_);
lean_ctor_set(v___x_893_, 1, v_seen_891_);
return v___x_893_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules(lean_object* v_self_896_, lean_object* v_a_897_, lean_object* v_a_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_){
_start:
{
lean_object* v_defaultTargets_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; size_t v_sz_908_; lean_object* v___x_909_; lean_object* v___x_910_; lean_object* v___f_911_; lean_object* v___x_912_; 
v_defaultTargets_904_ = lean_ctor_get(v_self_896_, 17);
lean_inc_ref(v_defaultTargets_904_);
v___x_905_ = lean_unsigned_to_nat(0u);
v___x_906_ = lean_box(0);
v___x_907_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2, &l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___closed__2);
v_sz_908_ = lean_array_size(v_defaultTargets_904_);
v___x_909_ = lean_box_usize(v_sz_908_);
v___x_910_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed__const__1));
v___f_911_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___lam__0___boxed), 14, 7);
lean_closure_set(v___f_911_, 0, v_self_896_);
lean_closure_set(v___f_911_, 1, v_defaultTargets_904_);
lean_closure_set(v___f_911_, 2, v___x_909_);
lean_closure_set(v___f_911_, 3, v___x_910_);
lean_closure_set(v___f_911_, 4, v___x_907_);
lean_closure_set(v___f_911_, 5, v___x_905_);
lean_closure_set(v___f_911_, 6, v___x_906_);
v___x_912_ = l_Lake_ensureJob___redArg(v___x_906_, v___f_911_, v_a_897_, v_a_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_);
return v___x_912_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules___boxed(lean_object* v_self_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l___private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules(v_self_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec_ref(v_a_917_);
lean_dec(v_a_916_);
lean_dec(v_a_915_);
return v_res_921_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0(lean_object* v_00_u03b2_922_, lean_object* v_m_923_, lean_object* v_a_924_){
_start:
{
uint8_t v___x_925_; 
v___x_925_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___redArg(v_m_923_, v_a_924_);
return v___x_925_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0___boxed(lean_object* v_00_u03b2_926_, lean_object* v_m_927_, lean_object* v_a_928_){
_start:
{
uint8_t v_res_929_; lean_object* v_r_930_; 
v_res_929_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0(v_00_u03b2_926_, v_m_927_, v_a_928_);
lean_dec_ref(v_a_928_);
lean_dec_ref(v_m_927_);
v_r_930_ = lean_box(v_res_929_);
return v_r_930_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1(lean_object* v_00_u03b2_931_, lean_object* v_m_932_, lean_object* v_a_933_, lean_object* v_b_934_){
_start:
{
lean_object* v___x_935_; 
v___x_935_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1___redArg(v_m_932_, v_a_933_, v_b_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2(lean_object* v_as_936_, size_t v_sz_937_, size_t v_i_938_, lean_object* v_b_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_){
_start:
{
lean_object* v___x_947_; 
v___x_947_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___redArg(v_as_936_, v_sz_937_, v_i_938_, v_b_939_, v___y_945_);
return v___x_947_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2___boxed(lean_object* v_as_948_, lean_object* v_sz_949_, lean_object* v_i_950_, lean_object* v_b_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_, lean_object* v___y_958_){
_start:
{
size_t v_sz_boxed_959_; size_t v_i_boxed_960_; lean_object* v_res_961_; 
v_sz_boxed_959_ = lean_unbox_usize(v_sz_949_);
lean_dec(v_sz_949_);
v_i_boxed_960_ = lean_unbox_usize(v_i_950_);
lean_dec(v_i_950_);
v_res_961_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__2(v_as_948_, v_sz_boxed_959_, v_i_boxed_960_, v_b_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_, v___y_956_, v___y_957_);
lean_dec_ref(v___y_956_);
lean_dec_ref(v___y_955_);
lean_dec(v___y_954_);
lean_dec(v___y_953_);
lean_dec_ref(v___y_952_);
lean_dec_ref(v_as_948_);
return v_res_961_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0(lean_object* v_00_u03b2_962_, lean_object* v_a_963_, lean_object* v_x_964_){
_start:
{
uint8_t v___x_965_; 
v___x_965_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___redArg(v_a_963_, v_x_964_);
return v___x_965_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0___boxed(lean_object* v_00_u03b2_966_, lean_object* v_a_967_, lean_object* v_x_968_){
_start:
{
uint8_t v_res_969_; lean_object* v_r_970_; 
v_res_969_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__0_spec__0(v_00_u03b2_966_, v_a_967_, v_x_968_);
lean_dec(v_x_968_);
lean_dec_ref(v_a_967_);
v_r_970_ = lean_box(v_res_969_);
return v_r_970_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2(lean_object* v_00_u03b2_971_, lean_object* v_data_972_){
_start:
{
lean_object* v___x_973_; 
v___x_973_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2___redArg(v_data_972_);
return v___x_973_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_974_, lean_object* v_i_975_, lean_object* v_source_976_, lean_object* v_target_977_){
_start:
{
lean_object* v___x_978_; 
v___x_978_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3___redArg(v_i_975_, v_source_976_, v_target_977_);
return v___x_978_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6(lean_object* v_00_u03b2_979_, lean_object* v_x_980_, lean_object* v_x_981_){
_start:
{
lean_object* v___x_982_; 
v___x_982_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lake_Build_Package_0__Lake_Package_recCollectDefaultModules_spec__1_spec__2_spec__3_spec__6___redArg(v_x_980_, v_x_981_);
return v___x_982_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(lean_object* v_as_983_, size_t v_i_984_, size_t v_stop_985_, lean_object* v_b_986_){
_start:
{
uint8_t v___x_987_; 
v___x_987_ = lean_usize_dec_eq(v_i_984_, v_stop_985_);
if (v___x_987_ == 0)
{
lean_object* v___x_988_; lean_object* v_name_989_; uint8_t v___x_990_; lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; size_t v___x_995_; size_t v___x_996_; 
v___x_988_ = lean_array_uget_borrowed(v_as_983_, v_i_984_);
v_name_989_ = lean_ctor_get(v___x_988_, 1);
v___x_990_ = 1;
lean_inc(v_name_989_);
v___x_991_ = l_Lean_Name_toString(v_name_989_, v___x_990_);
v___x_992_ = lean_string_append(v_b_986_, v___x_991_);
lean_dec_ref(v___x_991_);
v___x_993_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_depsFacetConfig_spec__0_spec__0___closed__0));
v___x_994_ = lean_string_append(v___x_992_, v___x_993_);
v___x_995_ = ((size_t)1ULL);
v___x_996_ = lean_usize_add(v_i_984_, v___x_995_);
v_i_984_ = v___x_996_;
v_b_986_ = v___x_994_;
goto _start;
}
else
{
return v_b_986_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0___boxed(lean_object* v_as_998_, lean_object* v_i_999_, lean_object* v_stop_1000_, lean_object* v_b_1001_){
_start:
{
size_t v_i_boxed_1002_; size_t v_stop_boxed_1003_; lean_object* v_res_1004_; 
v_i_boxed_1002_ = lean_unbox_usize(v_i_999_);
lean_dec(v_i_999_);
v_stop_boxed_1003_ = lean_unbox_usize(v_stop_1000_);
lean_dec(v_stop_1000_);
v_res_1004_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(v_as_998_, v_i_boxed_1002_, v_stop_boxed_1003_, v_b_1001_);
lean_dec_ref(v_as_998_);
return v_res_1004_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(size_t v_sz_1005_, size_t v_i_1006_, lean_object* v_bs_1007_){
_start:
{
uint8_t v___x_1008_; 
v___x_1008_ = lean_usize_dec_lt(v_i_1006_, v_sz_1005_);
if (v___x_1008_ == 0)
{
return v_bs_1007_;
}
else
{
lean_object* v_v_1009_; lean_object* v_name_1010_; lean_object* v___x_1011_; lean_object* v_bs_x27_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; size_t v___x_1015_; size_t v___x_1016_; lean_object* v___x_1017_; 
v_v_1009_ = lean_array_uget_borrowed(v_bs_1007_, v_i_1006_);
v_name_1010_ = lean_ctor_get(v_v_1009_, 1);
lean_inc(v_name_1010_);
v___x_1011_ = lean_unsigned_to_nat(0u);
v_bs_x27_1012_ = lean_array_uset(v_bs_1007_, v_i_1006_, v___x_1011_);
v___x_1013_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_name_1010_, v___x_1008_);
v___x_1014_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1013_);
v___x_1015_ = ((size_t)1ULL);
v___x_1016_ = lean_usize_add(v_i_1006_, v___x_1015_);
v___x_1017_ = lean_array_uset(v_bs_x27_1012_, v_i_1006_, v___x_1014_);
v_i_1006_ = v___x_1016_;
v_bs_1007_ = v___x_1017_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2___boxed(lean_object* v_sz_1019_, lean_object* v_i_1020_, lean_object* v_bs_1021_){
_start:
{
size_t v_sz_boxed_1022_; size_t v_i_boxed_1023_; lean_object* v_res_1024_; 
v_sz_boxed_1022_ = lean_unbox_usize(v_sz_1019_);
lean_dec(v_sz_1019_);
v_i_boxed_1023_ = lean_unbox_usize(v_i_1020_);
lean_dec(v_i_1020_);
v_res_1024_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(v_sz_boxed_1022_, v_i_boxed_1023_, v_bs_1021_);
return v_res_1024_;
}
}
LEAN_EXPORT lean_object* l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1(lean_object* v_a_1025_){
_start:
{
size_t v_sz_1026_; size_t v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; 
v_sz_1026_ = lean_array_size(v_a_1025_);
v___x_1027_ = ((size_t)0ULL);
v___x_1028_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1_spec__2(v_sz_1026_, v___x_1027_, v_a_1025_);
v___x_1029_ = lean_alloc_ctor(4, 1, 0);
lean_ctor_set(v___x_1029_, 0, v___x_1028_);
return v___x_1029_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0(uint8_t v_fmt_1030_, lean_object* v_a_1031_){
_start:
{
lean_object* v___y_1033_; 
if (v_fmt_1030_ == 0)
{
lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; uint8_t v___x_1043_; 
v___x_1040_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_1041_ = lean_unsigned_to_nat(0u);
v___x_1042_ = lean_array_get_size(v_a_1031_);
v___x_1043_ = lean_nat_dec_lt(v___x_1041_, v___x_1042_);
if (v___x_1043_ == 0)
{
lean_dec_ref(v_a_1031_);
v___y_1033_ = v___x_1040_;
goto v___jp_1032_;
}
else
{
size_t v___x_1044_; size_t v___x_1045_; lean_object* v___x_1046_; 
v___x_1044_ = ((size_t)0ULL);
v___x_1045_ = lean_usize_of_nat(v___x_1042_);
v___x_1046_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__0(v_a_1031_, v___x_1044_, v___x_1045_, v___x_1040_);
lean_dec_ref(v_a_1031_);
v___y_1033_ = v___x_1046_;
goto v___jp_1032_;
}
}
else
{
lean_object* v___x_1047_; lean_object* v___x_1048_; 
v___x_1047_ = l_Lean_Array_toJson___at___00Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0_spec__1(v_a_1031_);
v___x_1048_ = l_Lean_Json_compress(v___x_1047_);
return v___x_1048_;
}
v___jp_1032_:
{
lean_object* v___x_1034_; lean_object* v___x_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; 
v___x_1034_ = lean_unsigned_to_nat(1u);
v___x_1035_ = lean_unsigned_to_nat(0u);
v___x_1036_ = lean_string_utf8_byte_size(v___y_1033_);
lean_inc_ref(v___y_1033_);
v___x_1037_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1037_, 0, v___y_1033_);
lean_ctor_set(v___x_1037_, 1, v___x_1035_);
lean_ctor_set(v___x_1037_, 2, v___x_1036_);
v___x_1038_ = l_String_Slice_Pos_prevn(v___x_1037_, v___x_1036_, v___x_1034_);
lean_dec_ref_known(v___x_1037_, 3);
v___x_1039_ = lean_string_utf8_extract_fast(v___y_1033_, v___x_1035_, v___x_1038_);
lean_dec(v___x_1038_);
lean_dec_ref(v___y_1033_);
return v___x_1039_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0___boxed(lean_object* v_fmt_1049_, lean_object* v_a_1050_){
_start:
{
uint8_t v_fmt_boxed_1051_; lean_object* v_res_1052_; 
v_fmt_boxed_1051_ = lean_unbox(v_fmt_1049_);
v_res_1052_ = l_Lake_formatQuery___at___00Lake_Package_defaultModulesFacetConfig_spec__0(v_fmt_boxed_1051_, v_a_1050_);
return v_res_1052_;
}
}
static lean_object* _init_l_Lake_Package_defaultModulesFacetConfig___closed__2(void){
_start:
{
uint8_t v___x_1055_; lean_object* v___f_1056_; uint8_t v___x_1057_; lean_object* v___x_1058_; lean_object* v___x_1059_; lean_object* v___x_1060_; lean_object* v___x_1061_; 
v___x_1055_ = 1;
v___f_1056_ = ((lean_object*)(l_Lake_Package_defaultModulesFacetConfig___closed__0));
v___x_1057_ = 0;
v___x_1058_ = lean_box(0);
v___x_1059_ = ((lean_object*)(l_Lake_Package_defaultModulesFacetConfig___closed__1));
v___x_1060_ = l_Lake_Package_keyword;
v___x_1061_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1061_, 0, v___x_1060_);
lean_ctor_set(v___x_1061_, 1, v___x_1059_);
lean_ctor_set(v___x_1061_, 2, v___x_1058_);
lean_ctor_set(v___x_1061_, 3, v___f_1056_);
lean_ctor_set_uint8(v___x_1061_, sizeof(void*)*4, v___x_1057_);
lean_ctor_set_uint8(v___x_1061_, sizeof(void*)*4 + 1, v___x_1055_);
return v___x_1061_;
}
}
static lean_object* _init_l_Lake_Package_defaultModulesFacetConfig(void){
_start:
{
lean_object* v___x_1062_; 
v___x_1062_ = lean_obj_once(&l_Lake_Package_defaultModulesFacetConfig___closed__2, &l_Lake_Package_defaultModulesFacetConfig___closed__2_once, _init_l_Lake_Package_defaultModulesFacetConfig___closed__2);
return v___x_1062_;
}
}
static lean_object* _init_l_Lake_Package_transDepsFacetConfig___closed__1(void){
_start:
{
uint8_t v___x_1064_; lean_object* v___f_1065_; uint8_t v___x_1066_; lean_object* v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; 
v___x_1064_ = 1;
v___f_1065_ = ((lean_object*)(l_Lake_Package_depsFacetConfig___closed__0));
v___x_1066_ = 0;
v___x_1067_ = lean_box(0);
v___x_1068_ = ((lean_object*)(l_Lake_Package_transDepsFacetConfig___closed__0));
v___x_1069_ = l_Lake_Package_keyword;
v___x_1070_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1070_, 0, v___x_1069_);
lean_ctor_set(v___x_1070_, 1, v___x_1068_);
lean_ctor_set(v___x_1070_, 2, v___x_1067_);
lean_ctor_set(v___x_1070_, 3, v___f_1065_);
lean_ctor_set_uint8(v___x_1070_, sizeof(void*)*4, v___x_1066_);
lean_ctor_set_uint8(v___x_1070_, sizeof(void*)*4 + 1, v___x_1064_);
return v___x_1070_;
}
}
static lean_object* _init_l_Lake_Package_transDepsFacetConfig(void){
_start:
{
lean_object* v___x_1071_; 
v___x_1071_ = lean_obj_once(&l_Lake_Package_transDepsFacetConfig___closed__1, &l_Lake_Package_transDepsFacetConfig___closed__1_once, _init_l_Lake_Package_transDepsFacetConfig___closed__1);
return v___x_1071_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore(lean_object* v_self_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_, lean_object* v_a_1075_, lean_object* v_a_1076_, lean_object* v_a_1077_, lean_object* v_a_1078_){
_start:
{
lean_object* v_config_1080_; uint8_t v_preferReleaseBuild_1081_; 
v_config_1080_ = lean_ctor_get(v_self_1072_, 6);
v_preferReleaseBuild_1081_ = lean_ctor_get_uint8(v_config_1080_, sizeof(void*)*29 + 2);
if (v_preferReleaseBuild_1081_ == 0)
{
lean_object* v_downloadCacheService_x3f_1082_; 
v_downloadCacheService_x3f_1082_ = lean_ctor_get(v_config_1080_, 12);
lean_inc(v_downloadCacheService_x3f_1082_);
if (lean_obj_tag(v_downloadCacheService_x3f_1082_) == 0)
{
lean_object* v_keyName_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; 
v_keyName_1083_ = lean_ctor_get(v_self_1072_, 2);
v___x_1084_ = l_Lake_Package_optReservoirBarrelFacet;
lean_inc(v_keyName_1083_);
v___x_1085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1085_, 0, v_keyName_1083_);
v___x_1086_ = l_Lake_Package_keyword;
v___x_1087_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1087_, 0, v___x_1085_);
lean_ctor_set(v___x_1087_, 1, v___x_1086_);
lean_ctor_set(v___x_1087_, 2, v_self_1072_);
lean_ctor_set(v___x_1087_, 3, v___x_1084_);
lean_inc_ref(v_a_1077_);
lean_inc_ref(v_a_1076_);
lean_inc(v_a_1075_);
lean_inc(v_a_1074_);
v___x_1088_ = lean_apply_7(v_a_1073_, v___x_1087_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, lean_box(0));
return v___x_1088_;
}
else
{
lean_object* v_keyName_1089_; lean_object* v___x_1091_; uint8_t v_isShared_1092_; uint8_t v_isSharedCheck_1100_; 
v_keyName_1089_ = lean_ctor_get(v_self_1072_, 2);
v_isSharedCheck_1100_ = !lean_is_exclusive(v_downloadCacheService_x3f_1082_);
if (v_isSharedCheck_1100_ == 0)
{
lean_object* v_unused_1101_; 
v_unused_1101_ = lean_ctor_get(v_downloadCacheService_x3f_1082_, 0);
lean_dec(v_unused_1101_);
v___x_1091_ = v_downloadCacheService_x3f_1082_;
v_isShared_1092_ = v_isSharedCheck_1100_;
goto v_resetjp_1090_;
}
else
{
lean_dec(v_downloadCacheService_x3f_1082_);
v___x_1091_ = lean_box(0);
v_isShared_1092_ = v_isSharedCheck_1100_;
goto v_resetjp_1090_;
}
v_resetjp_1090_:
{
lean_object* v___x_1093_; lean_object* v___x_1095_; 
v___x_1093_ = l_Lake_Package_optArtifactCacheFacet;
lean_inc(v_keyName_1089_);
if (v_isShared_1092_ == 0)
{
lean_ctor_set(v___x_1091_, 0, v_keyName_1089_);
v___x_1095_ = v___x_1091_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v_keyName_1089_);
v___x_1095_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; 
v___x_1096_ = l_Lake_Package_keyword;
v___x_1097_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1097_, 0, v___x_1095_);
lean_ctor_set(v___x_1097_, 1, v___x_1096_);
lean_ctor_set(v___x_1097_, 2, v_self_1072_);
lean_ctor_set(v___x_1097_, 3, v___x_1093_);
lean_inc_ref(v_a_1077_);
lean_inc_ref(v_a_1076_);
lean_inc(v_a_1075_);
lean_inc(v_a_1074_);
v___x_1098_ = lean_apply_7(v_a_1073_, v___x_1097_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, lean_box(0));
return v___x_1098_;
}
}
}
}
else
{
lean_object* v_keyName_1102_; lean_object* v___x_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; 
v_keyName_1102_ = lean_ctor_get(v_self_1072_, 2);
v___x_1103_ = l_Lake_Package_optGitHubReleaseFacet;
lean_inc(v_keyName_1102_);
v___x_1104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1104_, 0, v_keyName_1102_);
v___x_1105_ = l_Lake_Package_keyword;
v___x_1106_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1106_, 0, v___x_1104_);
lean_ctor_set(v___x_1106_, 1, v___x_1105_);
lean_ctor_set(v___x_1106_, 2, v_self_1072_);
lean_ctor_set(v___x_1106_, 3, v___x_1103_);
lean_inc_ref(v_a_1077_);
lean_inc_ref(v_a_1076_);
lean_inc(v_a_1075_);
lean_inc(v_a_1074_);
v___x_1107_ = lean_apply_7(v_a_1073_, v___x_1106_, v_a_1074_, v_a_1075_, v_a_1076_, v_a_1077_, v_a_1078_, lean_box(0));
return v___x_1107_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore___boxed(lean_object* v_self_1108_, lean_object* v_a_1109_, lean_object* v_a_1110_, lean_object* v_a_1111_, lean_object* v_a_1112_, lean_object* v_a_1113_, lean_object* v_a_1114_, lean_object* v_a_1115_){
_start:
{
lean_object* v_res_1116_; 
v_res_1116_ = l___private_Lake_Build_Package_0__Lake_Package_fetchOptBuildCacheCore(v_self_1108_, v_a_1109_, v_a_1110_, v_a_1111_, v_a_1112_, v_a_1113_, v_a_1114_);
lean_dec_ref(v_a_1113_);
lean_dec_ref(v_a_1112_);
lean_dec(v_a_1111_);
lean_dec(v_a_1110_);
return v_res_1116_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0(uint8_t v_fmt_1119_, uint8_t v_a_1120_){
_start:
{
if (v_fmt_1119_ == 0)
{
if (v_a_1120_ == 0)
{
lean_object* v___x_1121_; 
v___x_1121_ = ((lean_object*)(l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__0));
return v___x_1121_;
}
else
{
lean_object* v___x_1122_; 
v___x_1122_ = ((lean_object*)(l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___closed__1));
return v___x_1122_;
}
}
else
{
lean_object* v___x_1123_; lean_object* v___x_1124_; 
v___x_1123_ = lean_alloc_ctor(1, 0, 1);
lean_ctor_set_uint8(v___x_1123_, 0, v_a_1120_);
v___x_1124_ = l_Lean_Json_compress(v___x_1123_);
return v___x_1124_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0___boxed(lean_object* v_fmt_1125_, lean_object* v_a_1126_){
_start:
{
uint8_t v_fmt_boxed_1127_; uint8_t v_a_boxed_1128_; lean_object* v_res_1129_; 
v_fmt_boxed_1127_ = lean_unbox(v_fmt_1125_);
v_a_boxed_1128_ = lean_unbox(v_a_1126_);
v_res_1129_ = l_Lake_formatQuery___at___00Lake_Package_optBuildCacheFacetConfig_spec__0(v_fmt_boxed_1127_, v_a_boxed_1128_);
return v_res_1129_;
}
}
static lean_object* _init_l_Lake_Package_optBuildCacheFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_1132_; uint8_t v___x_1133_; lean_object* v___x_1134_; lean_object* v___f_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; 
v___f_1132_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_1133_ = 1;
v___x_1134_ = l_Lake_instDataKindBool;
v___f_1135_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__0));
v___x_1136_ = l_Lake_Package_keyword;
v___x_1137_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1137_, 0, v___x_1136_);
lean_ctor_set(v___x_1137_, 1, v___f_1135_);
lean_ctor_set(v___x_1137_, 2, v___x_1134_);
lean_ctor_set(v___x_1137_, 3, v___f_1132_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*4, v___x_1133_);
lean_ctor_set_uint8(v___x_1137_, sizeof(void*)*4 + 1, v___x_1133_);
return v___x_1137_;
}
}
static lean_object* _init_l_Lake_Package_optBuildCacheFacetConfig(void){
_start:
{
lean_object* v___x_1138_; 
v___x_1138_ = lean_obj_once(&l_Lake_Package_optBuildCacheFacetConfig___closed__2, &l_Lake_Package_optBuildCacheFacetConfig___closed__2_once, _init_l_Lake_Package_optBuildCacheFacetConfig___closed__2);
return v___x_1138_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(lean_object* v_self_1141_, lean_object* v_a_1142_, lean_object* v_a_1143_, lean_object* v_a_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_){
_start:
{
lean_object* v___y_1150_; lean_object* v___y_1151_; lean_object* v___y_1158_; uint8_t v___y_1159_; lean_object* v___y_1174_; lean_object* v___y_1175_; lean_object* v___y_1176_; uint8_t v___y_1177_; lean_object* v___y_1182_; lean_object* v___y_1183_; lean_object* v___y_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; lean_object* v_toContext_1191_; lean_object* v_lakeEnv_1192_; lean_object* v_packages_1193_; uint8_t v_noCache_1194_; lean_object* v_enableArtifactCache_x3f_1195_; lean_object* v_toolchain_1196_; uint8_t v___y_1198_; lean_object* v___y_1199_; lean_object* v___y_1200_; lean_object* v___y_1201_; uint8_t v___y_1202_; uint8_t v___y_1203_; uint8_t v_a_1204_; lean_object* v_a_1205_; uint8_t v_a_1208_; lean_object* v_a_1209_; 
v_toContext_1191_ = lean_ctor_get(v_a_1146_, 1);
v_lakeEnv_1192_ = lean_ctor_get(v_toContext_1191_, 0);
v_packages_1193_ = lean_ctor_get(v_toContext_1191_, 4);
v_noCache_1194_ = lean_ctor_get_uint8(v_lakeEnv_1192_, sizeof(void*)*20);
v_enableArtifactCache_x3f_1195_ = lean_ctor_get(v_lakeEnv_1192_, 6);
v_toolchain_1196_ = lean_ctor_get(v_lakeEnv_1192_, 19);
if (v_noCache_1194_ == 0)
{
uint8_t v___x_1232_; 
v___x_1232_ = 1;
v_a_1208_ = v___x_1232_;
v_a_1209_ = v_a_1147_;
goto v___jp_1207_;
}
else
{
uint8_t v___x_1233_; 
v___x_1233_ = 0;
v_a_1208_ = v___x_1233_;
v_a_1209_ = v_a_1147_;
goto v___jp_1207_;
}
v___jp_1149_:
{
lean_object* v___x_1152_; lean_object* v___x_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; 
v___x_1152_ = l_Lake_Package_optBuildCacheFacet;
v___x_1153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1153_, 0, v___y_1151_);
v___x_1154_ = l_Lake_Package_keyword;
v___x_1155_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_1155_, 0, v___x_1153_);
lean_ctor_set(v___x_1155_, 1, v___x_1154_);
lean_ctor_set(v___x_1155_, 2, v_self_1141_);
lean_ctor_set(v___x_1155_, 3, v___x_1152_);
lean_inc_ref(v_a_1146_);
lean_inc_ref(v_a_1145_);
lean_inc(v_a_1144_);
lean_inc(v_a_1143_);
v___x_1156_ = lean_apply_7(v_a_1142_, v___x_1155_, v_a_1143_, v_a_1144_, v_a_1145_, v_a_1146_, v___y_1150_, lean_box(0));
return v___x_1156_;
}
v___jp_1157_:
{
uint8_t v___x_1160_; lean_object* v___x_1161_; lean_object* v___x_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; uint8_t v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; 
v___x_1160_ = 1;
v___x_1161_ = lean_box(0);
v___x_1162_ = lean_unsigned_to_nat(0u);
v___x_1163_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_1164_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_1165_ = 0;
v___x_1166_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_1167_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_1167_, 0, v___x_1163_);
lean_ctor_set(v___x_1167_, 1, v___x_1166_);
lean_ctor_set(v___x_1167_, 2, v___x_1162_);
lean_ctor_set_uint8(v___x_1167_, sizeof(void*)*3, v___x_1165_);
lean_ctor_set_uint8(v___x_1167_, sizeof(void*)*3 + 1, v___y_1159_);
lean_ctor_set_uint8(v___x_1167_, sizeof(void*)*3 + 2, v___y_1159_);
v___x_1168_ = lean_box(v___x_1160_);
v___x_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v___x_1167_);
v___x_1170_ = lean_task_pure(v___x_1169_);
v___x_1171_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v___x_1171_, 0, v___x_1170_);
lean_ctor_set(v___x_1171_, 1, v___x_1161_);
lean_ctor_set(v___x_1171_, 2, v___x_1164_);
lean_ctor_set_uint8(v___x_1171_, sizeof(void*)*3, v___y_1159_);
v___x_1172_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1172_, 0, v___x_1171_);
lean_ctor_set(v___x_1172_, 1, v___y_1158_);
return v___x_1172_;
}
v___jp_1173_:
{
lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v___x_1180_; 
v___x_1178_ = lean_string_utf8_byte_size(v___y_1174_);
v___x_1179_ = lean_unsigned_to_nat(0u);
v___x_1180_ = lean_nat_dec_eq(v___x_1178_, v___x_1179_);
if (v___x_1180_ == 0)
{
v___y_1150_ = v___y_1176_;
v___y_1151_ = v___y_1175_;
goto v___jp_1149_;
}
else
{
lean_dec(v___y_1175_);
lean_dec_ref(v_a_1142_);
lean_dec_ref(v_self_1141_);
v___y_1158_ = v___y_1176_;
v___y_1159_ = v___y_1177_;
goto v___jp_1157_;
}
}
v___jp_1181_:
{
if (v___y_1186_ == 0)
{
lean_object* v___x_1187_; uint8_t v___x_1188_; 
v___x_1187_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__0));
v___x_1188_ = lean_string_dec_eq(v___y_1183_, v___x_1187_);
if (v___x_1188_ == 0)
{
lean_object* v___x_1189_; uint8_t v___x_1190_; 
v___x_1189_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___closed__1));
v___x_1190_ = lean_string_dec_eq(v___y_1183_, v___x_1189_);
lean_dec_ref(v___y_1183_);
if (v___x_1190_ == 0)
{
lean_dec(v___y_1185_);
lean_dec_ref(v_a_1142_);
lean_dec_ref(v_self_1141_);
v___y_1158_ = v___y_1184_;
v___y_1159_ = v___x_1190_;
goto v___jp_1157_;
}
else
{
v___y_1174_ = v___y_1182_;
v___y_1175_ = v___y_1185_;
v___y_1176_ = v___y_1184_;
v___y_1177_ = v___y_1186_;
goto v___jp_1173_;
}
}
else
{
lean_dec_ref(v___y_1183_);
v___y_1174_ = v___y_1182_;
v___y_1175_ = v___y_1185_;
v___y_1176_ = v___y_1184_;
v___y_1177_ = v___y_1186_;
goto v___jp_1173_;
}
}
else
{
lean_dec_ref(v___y_1183_);
v___y_1150_ = v___y_1184_;
v___y_1151_ = v___y_1185_;
goto v___jp_1149_;
}
}
v___jp_1197_:
{
if (v___y_1202_ == 0)
{
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v_a_1142_);
lean_dec_ref(v_self_1141_);
v___y_1158_ = v_a_1205_;
v___y_1159_ = v___y_1202_;
goto v___jp_1157_;
}
else
{
if (v___y_1198_ == 0)
{
if (lean_obj_tag(v___y_1199_) == 0)
{
v___y_1182_ = v_toolchain_1196_;
v___y_1183_ = v___y_1200_;
v___y_1184_ = v_a_1205_;
v___y_1185_ = v___y_1201_;
v___y_1186_ = v___y_1203_;
goto v___jp_1181_;
}
else
{
lean_dec_ref_known(v___y_1199_, 1);
if (v_a_1204_ == 0)
{
v___y_1182_ = v_toolchain_1196_;
v___y_1183_ = v___y_1200_;
v___y_1184_ = v_a_1205_;
v___y_1185_ = v___y_1201_;
v___y_1186_ = v___y_1203_;
goto v___jp_1181_;
}
else
{
lean_dec_ref(v___y_1200_);
v___y_1150_ = v_a_1205_;
v___y_1151_ = v___y_1201_;
goto v___jp_1149_;
}
}
}
else
{
uint8_t v___x_1206_; 
lean_dec(v___y_1201_);
lean_dec_ref(v___y_1200_);
lean_dec(v___y_1199_);
lean_dec_ref(v_a_1142_);
lean_dec_ref(v_self_1141_);
v___x_1206_ = 0;
v___y_1158_ = v_a_1205_;
v___y_1159_ = v___x_1206_;
goto v___jp_1157_;
}
}
}
v___jp_1207_:
{
lean_object* v_config_1210_; lean_object* v_keyName_1211_; lean_object* v_dir_1212_; lean_object* v_scope_1213_; lean_object* v_buildDir_1214_; uint8_t v_preferReleaseBuild_1215_; lean_object* v_downloadCacheService_x3f_1216_; lean_object* v_enableArtifactCache_x3f_1217_; lean_object* v___x_1218_; lean_object* v___x_1219_; uint8_t v___x_1220_; 
v_config_1210_ = lean_ctor_get(v_self_1141_, 6);
v_keyName_1211_ = lean_ctor_get(v_self_1141_, 2);
v_dir_1212_ = lean_ctor_get(v_self_1141_, 4);
v_scope_1213_ = lean_ctor_get(v_self_1141_, 10);
v_buildDir_1214_ = lean_ctor_get(v_config_1210_, 5);
v_preferReleaseBuild_1215_ = lean_ctor_get_uint8(v_config_1210_, sizeof(void*)*29 + 2);
v_downloadCacheService_x3f_1216_ = lean_ctor_get(v_config_1210_, 12);
v_enableArtifactCache_x3f_1217_ = lean_ctor_get(v_config_1210_, 25);
lean_inc_ref(v_buildDir_1214_);
v___x_1218_ = l_System_FilePath_normalize(v_buildDir_1214_);
lean_inc_ref(v_dir_1212_);
v___x_1219_ = l_Lake_joinRelative(v_dir_1212_, v___x_1218_);
v___x_1220_ = l_System_FilePath_pathExists(v___x_1219_);
lean_dec_ref(v___x_1219_);
if (lean_obj_tag(v_enableArtifactCache_x3f_1217_) == 0)
{
if (lean_obj_tag(v_enableArtifactCache_x3f_1195_) == 0)
{
lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v_config_1223_; lean_object* v_enableArtifactCache_x3f_1224_; 
v___x_1221_ = lean_unsigned_to_nat(0u);
v___x_1222_ = lean_array_fget_borrowed(v_packages_1193_, v___x_1221_);
v_config_1223_ = lean_ctor_get(v___x_1222_, 6);
v_enableArtifactCache_x3f_1224_ = lean_ctor_get(v_config_1223_, 25);
if (lean_obj_tag(v_enableArtifactCache_x3f_1224_) == 0)
{
uint8_t v___x_1225_; 
v___x_1225_ = 0;
lean_inc(v_keyName_1211_);
lean_inc_ref(v_scope_1213_);
lean_inc(v_downloadCacheService_x3f_1216_);
v___y_1198_ = v___x_1220_;
v___y_1199_ = v_downloadCacheService_x3f_1216_;
v___y_1200_ = v_scope_1213_;
v___y_1201_ = v_keyName_1211_;
v___y_1202_ = v_a_1208_;
v___y_1203_ = v_preferReleaseBuild_1215_;
v_a_1204_ = v___x_1225_;
v_a_1205_ = v_a_1209_;
goto v___jp_1197_;
}
else
{
lean_object* v_val_1226_; uint8_t v___x_1227_; 
v_val_1226_ = lean_ctor_get(v_enableArtifactCache_x3f_1224_, 0);
v___x_1227_ = lean_unbox(v_val_1226_);
lean_inc(v_keyName_1211_);
lean_inc_ref(v_scope_1213_);
lean_inc(v_downloadCacheService_x3f_1216_);
v___y_1198_ = v___x_1220_;
v___y_1199_ = v_downloadCacheService_x3f_1216_;
v___y_1200_ = v_scope_1213_;
v___y_1201_ = v_keyName_1211_;
v___y_1202_ = v_a_1208_;
v___y_1203_ = v_preferReleaseBuild_1215_;
v_a_1204_ = v___x_1227_;
v_a_1205_ = v_a_1209_;
goto v___jp_1197_;
}
}
else
{
lean_object* v_val_1228_; uint8_t v___x_1229_; 
v_val_1228_ = lean_ctor_get(v_enableArtifactCache_x3f_1195_, 0);
v___x_1229_ = lean_unbox(v_val_1228_);
lean_inc(v_keyName_1211_);
lean_inc_ref(v_scope_1213_);
lean_inc(v_downloadCacheService_x3f_1216_);
v___y_1198_ = v___x_1220_;
v___y_1199_ = v_downloadCacheService_x3f_1216_;
v___y_1200_ = v_scope_1213_;
v___y_1201_ = v_keyName_1211_;
v___y_1202_ = v_a_1208_;
v___y_1203_ = v_preferReleaseBuild_1215_;
v_a_1204_ = v___x_1229_;
v_a_1205_ = v_a_1209_;
goto v___jp_1197_;
}
}
else
{
lean_object* v_val_1230_; uint8_t v___x_1231_; 
v_val_1230_ = lean_ctor_get(v_enableArtifactCache_x3f_1217_, 0);
v___x_1231_ = lean_unbox(v_val_1230_);
lean_inc(v_keyName_1211_);
lean_inc_ref(v_scope_1213_);
lean_inc(v_downloadCacheService_x3f_1216_);
v___y_1198_ = v___x_1220_;
v___y_1199_ = v_downloadCacheService_x3f_1216_;
v___y_1200_ = v_scope_1213_;
v___y_1201_ = v_keyName_1211_;
v___y_1202_ = v_a_1208_;
v___y_1203_ = v_preferReleaseBuild_1215_;
v_a_1204_ = v___x_1231_;
v_a_1205_ = v_a_1209_;
goto v___jp_1197_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache___boxed(lean_object* v_self_1234_, lean_object* v_a_1235_, lean_object* v_a_1236_, lean_object* v_a_1237_, lean_object* v_a_1238_, lean_object* v_a_1239_, lean_object* v_a_1240_, lean_object* v_a_1241_){
_start:
{
lean_object* v_res_1242_; 
v_res_1242_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_1234_, v_a_1235_, v_a_1236_, v_a_1237_, v_a_1238_, v_a_1239_, v_a_1240_);
lean_dec_ref(v_a_1239_);
lean_dec_ref(v_a_1238_);
lean_dec(v_a_1237_);
lean_dec(v_a_1236_);
return v_res_1242_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg(lean_object* v_self_1247_, lean_object* v_facet_1248_, lean_object* v_a_1249_, lean_object* v_a_1250_){
_start:
{
lean_object* v_toBuildConfig_1252_; uint8_t v_verbosity_1253_; lean_object* v___x_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v_toBuildConfig_1252_ = lean_ctor_get(v_a_1249_, 0);
v_verbosity_1253_ = lean_ctor_get_uint8(v_toBuildConfig_1252_, sizeof(void*)*6 + 4);
v___x_1254_ = lean_box(v_verbosity_1253_);
v___x_1255_ = lean_obj_tag_nat(v___x_1254_);
lean_dec(v___x_1254_);
v___x_1256_ = lean_unsigned_to_nat(2u);
v___x_1257_ = lean_nat_dec_eq(v___x_1255_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_object* v___x_1258_; lean_object* v___x_1259_; 
lean_dec(v_facet_1248_);
lean_dec_ref(v_self_1247_);
v___x_1258_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v___x_1259_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1259_, 0, v___x_1258_);
lean_ctor_set(v___x_1259_, 1, v_a_1250_);
return v___x_1259_;
}
else
{
lean_object* v_baseName_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; lean_object* v___x_1271_; 
v_baseName_1260_ = lean_ctor_get(v_self_1247_, 1);
lean_inc(v_baseName_1260_);
lean_dec_ref(v_self_1247_);
v___x_1261_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1262_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1260_, v___x_1257_);
v___x_1263_ = lean_string_append(v___x_1261_, v___x_1262_);
lean_dec_ref(v___x_1262_);
v___x_1264_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1265_ = lean_string_append(v___x_1263_, v___x_1264_);
v___x_1266_ = l_Lake_Name_eraseHead(v_facet_1248_);
v___x_1267_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1266_, v___x_1257_);
v___x_1268_ = lean_string_append(v___x_1265_, v___x_1267_);
lean_dec_ref(v___x_1267_);
v___x_1269_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1270_ = lean_string_append(v___x_1268_, v___x_1269_);
v___x_1271_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1271_, 0, v___x_1270_);
lean_ctor_set(v___x_1271_, 1, v_a_1250_);
return v___x_1271_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___boxed(lean_object* v_self_1272_, lean_object* v_facet_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_){
_start:
{
lean_object* v_res_1277_; 
v_res_1277_ = l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg(v_self_1272_, v_facet_1273_, v_a_1274_, v_a_1275_);
lean_dec_ref(v_a_1274_);
return v_res_1277_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails(lean_object* v_self_1278_, lean_object* v_facet_1279_, lean_object* v_a_1280_, lean_object* v_a_1281_, lean_object* v_a_1282_, lean_object* v_a_1283_, lean_object* v_a_1284_, lean_object* v_a_1285_){
_start:
{
lean_object* v_toBuildConfig_1287_; uint8_t v_verbosity_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; lean_object* v___x_1291_; uint8_t v___x_1292_; 
v_toBuildConfig_1287_ = lean_ctor_get(v_a_1284_, 0);
v_verbosity_1288_ = lean_ctor_get_uint8(v_toBuildConfig_1287_, sizeof(void*)*6 + 4);
v___x_1289_ = lean_box(v_verbosity_1288_);
v___x_1290_ = lean_obj_tag_nat(v___x_1289_);
lean_dec(v___x_1289_);
v___x_1291_ = lean_unsigned_to_nat(2u);
v___x_1292_ = lean_nat_dec_eq(v___x_1290_, v___x_1291_);
if (v___x_1292_ == 0)
{
lean_object* v___x_1293_; lean_object* v___x_1294_; 
lean_dec(v_facet_1279_);
lean_dec_ref(v_self_1278_);
v___x_1293_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v___x_1294_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1294_, 0, v___x_1293_);
lean_ctor_set(v___x_1294_, 1, v_a_1285_);
return v___x_1294_;
}
else
{
lean_object* v_baseName_1295_; lean_object* v___x_1296_; lean_object* v___x_1297_; lean_object* v___x_1298_; lean_object* v___x_1299_; lean_object* v___x_1300_; lean_object* v___x_1301_; lean_object* v___x_1302_; lean_object* v___x_1303_; lean_object* v___x_1304_; lean_object* v___x_1305_; lean_object* v___x_1306_; 
v_baseName_1295_ = lean_ctor_get(v_self_1278_, 1);
lean_inc(v_baseName_1295_);
lean_dec_ref(v_self_1278_);
v___x_1296_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1297_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1295_, v___x_1292_);
v___x_1298_ = lean_string_append(v___x_1296_, v___x_1297_);
lean_dec_ref(v___x_1297_);
v___x_1299_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1300_ = lean_string_append(v___x_1298_, v___x_1299_);
v___x_1301_ = l_Lake_Name_eraseHead(v_facet_1279_);
v___x_1302_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1301_, v___x_1292_);
v___x_1303_ = lean_string_append(v___x_1300_, v___x_1302_);
lean_dec_ref(v___x_1302_);
v___x_1304_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1305_ = lean_string_append(v___x_1303_, v___x_1304_);
v___x_1306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1306_, 0, v___x_1305_);
lean_ctor_set(v___x_1306_, 1, v_a_1285_);
return v___x_1306_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___boxed(lean_object* v_self_1307_, lean_object* v_facet_1308_, lean_object* v_a_1309_, lean_object* v_a_1310_, lean_object* v_a_1311_, lean_object* v_a_1312_, lean_object* v_a_1313_, lean_object* v_a_1314_, lean_object* v_a_1315_){
_start:
{
lean_object* v_res_1316_; 
v_res_1316_ = l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails(v_self_1307_, v_facet_1308_, v_a_1309_, v_a_1310_, v_a_1311_, v_a_1312_, v_a_1313_, v_a_1314_);
lean_dec_ref(v_a_1313_);
lean_dec_ref(v_a_1312_);
lean_dec(v_a_1311_);
lean_dec(v_a_1310_);
lean_dec_ref(v_a_1309_);
return v_res_1316_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3(void){
_start:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; 
v___x_1320_ = l_Lake_Package_optReservoirBarrelFacet;
v___x_1321_ = l_Lake_Name_eraseHead(v___x_1320_);
return v___x_1321_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4(void){
_start:
{
lean_object* v___x_1322_; lean_object* v___x_1323_; 
v___x_1322_ = l_Lake_Package_optArtifactCacheFacet;
v___x_1323_ = l_Lake_Name_eraseHead(v___x_1322_);
return v___x_1323_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5(void){
_start:
{
lean_object* v___x_1324_; lean_object* v___x_1325_; 
v___x_1324_ = l_Lake_Package_optGitHubReleaseFacet;
v___x_1325_ = l_Lake_Name_eraseHead(v___x_1324_);
return v___x_1325_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0(lean_object* v_self_1326_, uint8_t v_success_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
lean_object* v_a_1336_; lean_object* v_a_1337_; lean_object* v_a_1359_; lean_object* v_a_1360_; lean_object* v_a_1382_; lean_object* v_a_1383_; 
if (v_success_1327_ == 0)
{
lean_object* v_config_1404_; uint8_t v_preferReleaseBuild_1405_; 
v_config_1404_ = lean_ctor_get(v_self_1326_, 6);
v_preferReleaseBuild_1405_ = lean_ctor_get_uint8(v_config_1404_, sizeof(void*)*29 + 2);
if (v_preferReleaseBuild_1405_ == 0)
{
lean_object* v_downloadCacheService_x3f_1406_; 
v_downloadCacheService_x3f_1406_ = lean_ctor_get(v_config_1404_, 12);
if (lean_obj_tag(v_downloadCacheService_x3f_1406_) == 0)
{
lean_object* v_toBuildConfig_1407_; lean_object* v_baseName_1408_; uint8_t v_verbosity_1409_; lean_object* v___x_1410_; lean_object* v___x_1411_; lean_object* v___x_1412_; uint8_t v___x_1413_; 
v_toBuildConfig_1407_ = lean_ctor_get(v___y_1332_, 0);
v_baseName_1408_ = lean_ctor_get(v_self_1326_, 1);
lean_inc(v_baseName_1408_);
lean_dec_ref(v_self_1326_);
v_verbosity_1409_ = lean_ctor_get_uint8(v_toBuildConfig_1407_, sizeof(void*)*6 + 4);
v___x_1410_ = lean_box(v_verbosity_1409_);
v___x_1411_ = lean_obj_tag_nat(v___x_1410_);
lean_dec(v___x_1410_);
v___x_1412_ = lean_unsigned_to_nat(2u);
v___x_1413_ = lean_nat_dec_eq(v___x_1411_, v___x_1412_);
if (v___x_1413_ == 0)
{
lean_object* v___x_1414_; 
lean_dec(v_baseName_1408_);
v___x_1414_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_1336_ = v___x_1414_;
v_a_1337_ = v___y_1333_;
goto v___jp_1335_;
}
else
{
lean_object* v___x_1415_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1415_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1416_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1408_, v___x_1413_);
v___x_1417_ = lean_string_append(v___x_1415_, v___x_1416_);
lean_dec_ref(v___x_1416_);
v___x_1418_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1419_ = lean_string_append(v___x_1417_, v___x_1418_);
v___x_1420_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__3);
v___x_1421_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1420_, v___x_1413_);
v___x_1422_ = lean_string_append(v___x_1419_, v___x_1421_);
lean_dec_ref(v___x_1421_);
v___x_1423_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1424_ = lean_string_append(v___x_1422_, v___x_1423_);
v_a_1336_ = v___x_1424_;
v_a_1337_ = v___y_1333_;
goto v___jp_1335_;
}
}
else
{
lean_object* v_toBuildConfig_1425_; lean_object* v_baseName_1426_; uint8_t v_verbosity_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; uint8_t v___x_1431_; 
v_toBuildConfig_1425_ = lean_ctor_get(v___y_1332_, 0);
v_baseName_1426_ = lean_ctor_get(v_self_1326_, 1);
lean_inc(v_baseName_1426_);
lean_dec_ref(v_self_1326_);
v_verbosity_1427_ = lean_ctor_get_uint8(v_toBuildConfig_1425_, sizeof(void*)*6 + 4);
v___x_1428_ = lean_box(v_verbosity_1427_);
v___x_1429_ = lean_obj_tag_nat(v___x_1428_);
lean_dec(v___x_1428_);
v___x_1430_ = lean_unsigned_to_nat(2u);
v___x_1431_ = lean_nat_dec_eq(v___x_1429_, v___x_1430_);
if (v___x_1431_ == 0)
{
lean_object* v___x_1432_; 
lean_dec(v_baseName_1426_);
v___x_1432_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_1359_ = v___x_1432_;
v_a_1360_ = v___y_1333_;
goto v___jp_1358_;
}
else
{
lean_object* v___x_1433_; lean_object* v___x_1434_; lean_object* v___x_1435_; lean_object* v___x_1436_; lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; 
v___x_1433_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1434_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1426_, v___x_1431_);
v___x_1435_ = lean_string_append(v___x_1433_, v___x_1434_);
lean_dec_ref(v___x_1434_);
v___x_1436_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1437_ = lean_string_append(v___x_1435_, v___x_1436_);
v___x_1438_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4, &l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4_once, _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__4);
v___x_1439_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1438_, v___x_1431_);
v___x_1440_ = lean_string_append(v___x_1437_, v___x_1439_);
lean_dec_ref(v___x_1439_);
v___x_1441_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1442_ = lean_string_append(v___x_1440_, v___x_1441_);
v_a_1359_ = v___x_1442_;
v_a_1360_ = v___y_1333_;
goto v___jp_1358_;
}
}
}
else
{
lean_object* v_toBuildConfig_1443_; lean_object* v_baseName_1444_; uint8_t v_verbosity_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1448_; uint8_t v___x_1449_; 
v_toBuildConfig_1443_ = lean_ctor_get(v___y_1332_, 0);
v_baseName_1444_ = lean_ctor_get(v_self_1326_, 1);
lean_inc(v_baseName_1444_);
lean_dec_ref(v_self_1326_);
v_verbosity_1445_ = lean_ctor_get_uint8(v_toBuildConfig_1443_, sizeof(void*)*6 + 4);
v___x_1446_ = lean_box(v_verbosity_1445_);
v___x_1447_ = lean_obj_tag_nat(v___x_1446_);
lean_dec(v___x_1446_);
v___x_1448_ = lean_unsigned_to_nat(2u);
v___x_1449_ = lean_nat_dec_eq(v___x_1447_, v___x_1448_);
if (v___x_1449_ == 0)
{
lean_object* v___x_1450_; 
lean_dec(v_baseName_1444_);
v___x_1450_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_1382_ = v___x_1450_;
v_a_1383_ = v___y_1333_;
goto v___jp_1381_;
}
else
{
lean_object* v___x_1451_; lean_object* v___x_1452_; lean_object* v___x_1453_; lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___x_1459_; lean_object* v___x_1460_; 
v___x_1451_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_1452_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1444_, v___x_1449_);
v___x_1453_ = lean_string_append(v___x_1451_, v___x_1452_);
lean_dec_ref(v___x_1452_);
v___x_1454_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1455_ = lean_string_append(v___x_1453_, v___x_1454_);
v___x_1456_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5, &l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5_once, _init_l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__5);
v___x_1457_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1456_, v___x_1449_);
v___x_1458_ = lean_string_append(v___x_1455_, v___x_1457_);
lean_dec_ref(v___x_1457_);
v___x_1459_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_1460_ = lean_string_append(v___x_1458_, v___x_1459_);
v_a_1382_ = v___x_1460_;
v_a_1383_ = v___y_1333_;
goto v___jp_1381_;
}
}
}
else
{
lean_object* v___x_1461_; lean_object* v___x_1462_; 
lean_dec_ref(v_self_1326_);
v___x_1461_ = lean_box(0);
v___x_1462_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1462_, 0, v___x_1461_);
lean_ctor_set(v___x_1462_, 1, v___y_1333_);
return v___x_1462_;
}
v___jp_1335_:
{
lean_object* v_log_1338_; uint8_t v_action_1339_; uint8_t v_wantsRebuild_1340_; uint8_t v_canceled_1341_; lean_object* v_trace_1342_; lean_object* v_buildTime_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1357_; 
v_log_1338_ = lean_ctor_get(v_a_1337_, 0);
v_action_1339_ = lean_ctor_get_uint8(v_a_1337_, sizeof(void*)*3);
v_wantsRebuild_1340_ = lean_ctor_get_uint8(v_a_1337_, sizeof(void*)*3 + 1);
v_canceled_1341_ = lean_ctor_get_uint8(v_a_1337_, sizeof(void*)*3 + 2);
v_trace_1342_ = lean_ctor_get(v_a_1337_, 1);
v_buildTime_1343_ = lean_ctor_get(v_a_1337_, 2);
v_isSharedCheck_1357_ = !lean_is_exclusive(v_a_1337_);
if (v_isSharedCheck_1357_ == 0)
{
v___x_1345_ = v_a_1337_;
v_isShared_1346_ = v_isSharedCheck_1357_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_buildTime_1343_);
lean_inc(v_trace_1342_);
lean_inc(v_log_1338_);
lean_dec(v_a_1337_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1357_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1347_; lean_object* v___x_1348_; uint8_t v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1354_; 
v___x_1347_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__0));
v___x_1348_ = lean_string_append(v___x_1347_, v_a_1336_);
lean_dec_ref(v_a_1336_);
v___x_1349_ = 0;
v___x_1350_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1350_, 0, v___x_1348_);
lean_ctor_set_uint8(v___x_1350_, sizeof(void*)*1, v___x_1349_);
v___x_1351_ = lean_box(0);
v___x_1352_ = lean_array_push(v_log_1338_, v___x_1350_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 0, v___x_1352_);
v___x_1354_ = v___x_1345_;
goto v_reusejp_1353_;
}
else
{
lean_object* v_reuseFailAlloc_1356_; 
v_reuseFailAlloc_1356_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1356_, 0, v___x_1352_);
lean_ctor_set(v_reuseFailAlloc_1356_, 1, v_trace_1342_);
lean_ctor_set(v_reuseFailAlloc_1356_, 2, v_buildTime_1343_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, sizeof(void*)*3, v_action_1339_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, sizeof(void*)*3 + 1, v_wantsRebuild_1340_);
lean_ctor_set_uint8(v_reuseFailAlloc_1356_, sizeof(void*)*3 + 2, v_canceled_1341_);
v___x_1354_ = v_reuseFailAlloc_1356_;
goto v_reusejp_1353_;
}
v_reusejp_1353_:
{
lean_object* v___x_1355_; 
v___x_1355_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1355_, 0, v___x_1351_);
lean_ctor_set(v___x_1355_, 1, v___x_1354_);
return v___x_1355_;
}
}
}
v___jp_1358_:
{
lean_object* v_log_1361_; uint8_t v_action_1362_; uint8_t v_wantsRebuild_1363_; uint8_t v_canceled_1364_; lean_object* v_trace_1365_; lean_object* v_buildTime_1366_; lean_object* v___x_1368_; uint8_t v_isShared_1369_; uint8_t v_isSharedCheck_1380_; 
v_log_1361_ = lean_ctor_get(v_a_1360_, 0);
v_action_1362_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*3);
v_wantsRebuild_1363_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*3 + 1);
v_canceled_1364_ = lean_ctor_get_uint8(v_a_1360_, sizeof(void*)*3 + 2);
v_trace_1365_ = lean_ctor_get(v_a_1360_, 1);
v_buildTime_1366_ = lean_ctor_get(v_a_1360_, 2);
v_isSharedCheck_1380_ = !lean_is_exclusive(v_a_1360_);
if (v_isSharedCheck_1380_ == 0)
{
v___x_1368_ = v_a_1360_;
v_isShared_1369_ = v_isSharedCheck_1380_;
goto v_resetjp_1367_;
}
else
{
lean_inc(v_buildTime_1366_);
lean_inc(v_trace_1365_);
lean_inc(v_log_1361_);
lean_dec(v_a_1360_);
v___x_1368_ = lean_box(0);
v_isShared_1369_ = v_isSharedCheck_1380_;
goto v_resetjp_1367_;
}
v_resetjp_1367_:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; uint8_t v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1377_; 
v___x_1370_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__1));
v___x_1371_ = lean_string_append(v___x_1370_, v_a_1359_);
lean_dec_ref(v_a_1359_);
v___x_1372_ = 0;
v___x_1373_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1373_, 0, v___x_1371_);
lean_ctor_set_uint8(v___x_1373_, sizeof(void*)*1, v___x_1372_);
v___x_1374_ = lean_box(0);
v___x_1375_ = lean_array_push(v_log_1361_, v___x_1373_);
if (v_isShared_1369_ == 0)
{
lean_ctor_set(v___x_1368_, 0, v___x_1375_);
v___x_1377_ = v___x_1368_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1379_; 
v_reuseFailAlloc_1379_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1379_, 0, v___x_1375_);
lean_ctor_set(v_reuseFailAlloc_1379_, 1, v_trace_1365_);
lean_ctor_set(v_reuseFailAlloc_1379_, 2, v_buildTime_1366_);
lean_ctor_set_uint8(v_reuseFailAlloc_1379_, sizeof(void*)*3, v_action_1362_);
lean_ctor_set_uint8(v_reuseFailAlloc_1379_, sizeof(void*)*3 + 1, v_wantsRebuild_1363_);
lean_ctor_set_uint8(v_reuseFailAlloc_1379_, sizeof(void*)*3 + 2, v_canceled_1364_);
v___x_1377_ = v_reuseFailAlloc_1379_;
goto v_reusejp_1376_;
}
v_reusejp_1376_:
{
lean_object* v___x_1378_; 
v___x_1378_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1378_, 0, v___x_1374_);
lean_ctor_set(v___x_1378_, 1, v___x_1377_);
return v___x_1378_;
}
}
}
v___jp_1381_:
{
lean_object* v_log_1384_; uint8_t v_action_1385_; uint8_t v_wantsRebuild_1386_; uint8_t v_canceled_1387_; lean_object* v_trace_1388_; lean_object* v_buildTime_1389_; lean_object* v___x_1391_; uint8_t v_isShared_1392_; uint8_t v_isSharedCheck_1403_; 
v_log_1384_ = lean_ctor_get(v_a_1383_, 0);
v_action_1385_ = lean_ctor_get_uint8(v_a_1383_, sizeof(void*)*3);
v_wantsRebuild_1386_ = lean_ctor_get_uint8(v_a_1383_, sizeof(void*)*3 + 1);
v_canceled_1387_ = lean_ctor_get_uint8(v_a_1383_, sizeof(void*)*3 + 2);
v_trace_1388_ = lean_ctor_get(v_a_1383_, 1);
v_buildTime_1389_ = lean_ctor_get(v_a_1383_, 2);
v_isSharedCheck_1403_ = !lean_is_exclusive(v_a_1383_);
if (v_isSharedCheck_1403_ == 0)
{
v___x_1391_ = v_a_1383_;
v_isShared_1392_ = v_isSharedCheck_1403_;
goto v_resetjp_1390_;
}
else
{
lean_inc(v_buildTime_1389_);
lean_inc(v_trace_1388_);
lean_inc(v_log_1384_);
lean_dec(v_a_1383_);
v___x_1391_ = lean_box(0);
v_isShared_1392_ = v_isSharedCheck_1403_;
goto v_resetjp_1390_;
}
v_resetjp_1390_:
{
lean_object* v___x_1393_; lean_object* v___x_1394_; uint8_t v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1398_; lean_object* v___x_1400_; 
v___x_1393_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___closed__2));
v___x_1394_ = lean_string_append(v___x_1393_, v_a_1382_);
lean_dec_ref(v_a_1382_);
v___x_1395_ = 2;
v___x_1396_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_1396_, 0, v___x_1394_);
lean_ctor_set_uint8(v___x_1396_, sizeof(void*)*1, v___x_1395_);
v___x_1397_ = lean_box(0);
v___x_1398_ = lean_array_push(v_log_1384_, v___x_1396_);
if (v_isShared_1392_ == 0)
{
lean_ctor_set(v___x_1391_, 0, v___x_1398_);
v___x_1400_ = v___x_1391_;
goto v_reusejp_1399_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v___x_1398_);
lean_ctor_set(v_reuseFailAlloc_1402_, 1, v_trace_1388_);
lean_ctor_set(v_reuseFailAlloc_1402_, 2, v_buildTime_1389_);
lean_ctor_set_uint8(v_reuseFailAlloc_1402_, sizeof(void*)*3, v_action_1385_);
lean_ctor_set_uint8(v_reuseFailAlloc_1402_, sizeof(void*)*3 + 1, v_wantsRebuild_1386_);
lean_ctor_set_uint8(v_reuseFailAlloc_1402_, sizeof(void*)*3 + 2, v_canceled_1387_);
v___x_1400_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1399_;
}
v_reusejp_1399_:
{
lean_object* v___x_1401_; 
v___x_1401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1401_, 0, v___x_1397_);
lean_ctor_set(v___x_1401_, 1, v___x_1400_);
return v___x_1401_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___boxed(lean_object* v_self_1463_, lean_object* v_success_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_, lean_object* v___y_1471_){
_start:
{
uint8_t v_success_boxed_1472_; lean_object* v_res_1473_; 
v_success_boxed_1472_ = lean_unbox(v_success_1464_);
v_res_1473_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0(v_self_1463_, v_success_boxed_1472_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
lean_dec_ref(v___y_1469_);
lean_dec_ref(v___y_1468_);
lean_dec(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec_ref(v___y_1465_);
return v_res_1473_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(lean_object* v_self_1474_, lean_object* v_a_1475_, lean_object* v_a_1476_, lean_object* v_a_1477_, lean_object* v_a_1478_, lean_object* v_a_1479_, lean_object* v_a_1480_){
_start:
{
lean_object* v___f_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; 
lean_inc_ref(v_self_1474_);
v___f_1482_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___lam__0___boxed), 9, 1);
lean_closure_set(v___f_1482_, 0, v_self_1474_);
v___x_1483_ = l_Lake_instDataKindUnit;
lean_inc_ref(v_a_1475_);
v___x_1484_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_1474_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v_a_1480_);
if (lean_obj_tag(v___x_1484_) == 0)
{
lean_object* v_a_1485_; lean_object* v_a_1486_; lean_object* v___x_1488_; uint8_t v_isShared_1489_; uint8_t v_isSharedCheck_1497_; 
v_a_1485_ = lean_ctor_get(v___x_1484_, 0);
v_a_1486_ = lean_ctor_get(v___x_1484_, 1);
v_isSharedCheck_1497_ = !lean_is_exclusive(v___x_1484_);
if (v_isSharedCheck_1497_ == 0)
{
v___x_1488_ = v___x_1484_;
v_isShared_1489_ = v_isSharedCheck_1497_;
goto v_resetjp_1487_;
}
else
{
lean_inc(v_a_1486_);
lean_inc(v_a_1485_);
lean_dec(v___x_1484_);
v___x_1488_ = lean_box(0);
v_isShared_1489_ = v_isSharedCheck_1497_;
goto v_resetjp_1487_;
}
v_resetjp_1487_:
{
lean_object* v___x_1490_; uint8_t v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1495_; 
v___x_1490_ = lean_unsigned_to_nat(0u);
v___x_1491_ = 0;
v___x_1492_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_1493_ = l_Lake_Job_mapM___redArg(v___x_1483_, v_a_1485_, v___f_1482_, v___x_1490_, v___x_1491_, v_a_1475_, v_a_1476_, v_a_1477_, v_a_1478_, v_a_1479_, v___x_1492_);
if (v_isShared_1489_ == 0)
{
lean_ctor_set(v___x_1488_, 0, v___x_1493_);
v___x_1495_ = v___x_1488_;
goto v_reusejp_1494_;
}
else
{
lean_object* v_reuseFailAlloc_1496_; 
v_reuseFailAlloc_1496_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1496_, 0, v___x_1493_);
lean_ctor_set(v_reuseFailAlloc_1496_, 1, v_a_1486_);
v___x_1495_ = v_reuseFailAlloc_1496_;
goto v_reusejp_1494_;
}
v_reusejp_1494_:
{
return v___x_1495_;
}
}
}
else
{
lean_object* v_a_1498_; lean_object* v_a_1499_; lean_object* v___x_1501_; uint8_t v_isShared_1502_; uint8_t v_isSharedCheck_1506_; 
lean_dec_ref(v___f_1482_);
lean_dec_ref(v_a_1475_);
v_a_1498_ = lean_ctor_get(v___x_1484_, 0);
v_a_1499_ = lean_ctor_get(v___x_1484_, 1);
v_isSharedCheck_1506_ = !lean_is_exclusive(v___x_1484_);
if (v_isSharedCheck_1506_ == 0)
{
v___x_1501_ = v___x_1484_;
v_isShared_1502_ = v_isSharedCheck_1506_;
goto v_resetjp_1500_;
}
else
{
lean_inc(v_a_1499_);
lean_inc(v_a_1498_);
lean_dec(v___x_1484_);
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
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning___boxed(lean_object* v_self_1507_, lean_object* v_a_1508_, lean_object* v_a_1509_, lean_object* v_a_1510_, lean_object* v_a_1511_, lean_object* v_a_1512_, lean_object* v_a_1513_, lean_object* v_a_1514_){
_start:
{
lean_object* v_res_1515_; 
v_res_1515_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(v_self_1507_, v_a_1508_, v_a_1509_, v_a_1510_, v_a_1511_, v_a_1512_, v_a_1513_);
lean_dec_ref(v_a_1512_);
lean_dec_ref(v_a_1511_);
lean_dec(v_a_1510_);
lean_dec(v_a_1509_);
return v_res_1515_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(lean_object* v_self_1516_, lean_object* v_as_1517_, size_t v_sz_1518_, size_t v_i_1519_, lean_object* v_b_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
uint8_t v___x_1528_; 
v___x_1528_ = lean_usize_dec_lt(v_i_1519_, v_sz_1518_);
if (v___x_1528_ == 0)
{
lean_object* v___x_1529_; 
lean_dec_ref(v___y_1521_);
lean_dec_ref(v_self_1516_);
v___x_1529_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1529_, 0, v_b_1520_);
lean_ctor_set(v___x_1529_, 1, v___y_1526_);
return v___x_1529_;
}
else
{
lean_object* v_a_1530_; lean_object* v___x_1531_; 
v_a_1530_ = lean_array_uget_borrowed(v_as_1517_, v_i_1519_);
lean_inc_ref(v___y_1521_);
lean_inc(v_a_1530_);
lean_inc_ref(v_self_1516_);
v___x_1531_ = l_Lake_Package_fetchTargetJob(v_self_1516_, v_a_1530_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
if (lean_obj_tag(v___x_1531_) == 0)
{
lean_object* v_a_1532_; lean_object* v_a_1533_; lean_object* v___x_1534_; size_t v___x_1535_; size_t v___x_1536_; 
v_a_1532_ = lean_ctor_get(v___x_1531_, 0);
lean_inc(v_a_1532_);
v_a_1533_ = lean_ctor_get(v___x_1531_, 1);
lean_inc(v_a_1533_);
lean_dec_ref_known(v___x_1531_, 2);
v___x_1534_ = l_Lake_Job_mix___redArg(v_b_1520_, v_a_1532_);
v___x_1535_ = ((size_t)1ULL);
v___x_1536_ = lean_usize_add(v_i_1519_, v___x_1535_);
v_i_1519_ = v___x_1536_;
v_b_1520_ = v___x_1534_;
v___y_1526_ = v_a_1533_;
goto _start;
}
else
{
lean_object* v_a_1538_; lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1546_; 
lean_dec_ref(v___y_1521_);
lean_dec_ref(v_b_1520_);
lean_dec_ref(v_self_1516_);
v_a_1538_ = lean_ctor_get(v___x_1531_, 0);
v_a_1539_ = lean_ctor_get(v___x_1531_, 1);
v_isSharedCheck_1546_ = !lean_is_exclusive(v___x_1531_);
if (v_isSharedCheck_1546_ == 0)
{
v___x_1541_ = v___x_1531_;
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_inc(v_a_1538_);
lean_dec(v___x_1531_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1546_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
lean_object* v___x_1544_; 
if (v_isShared_1542_ == 0)
{
v___x_1544_ = v___x_1541_;
goto v_reusejp_1543_;
}
else
{
lean_object* v_reuseFailAlloc_1545_; 
v_reuseFailAlloc_1545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1545_, 0, v_a_1538_);
lean_ctor_set(v_reuseFailAlloc_1545_, 1, v_a_1539_);
v___x_1544_ = v_reuseFailAlloc_1545_;
goto v_reusejp_1543_;
}
v_reusejp_1543_:
{
return v___x_1544_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0___boxed(lean_object* v_self_1547_, lean_object* v_as_1548_, lean_object* v_sz_1549_, lean_object* v_i_1550_, lean_object* v_b_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_){
_start:
{
size_t v_sz_boxed_1559_; size_t v_i_boxed_1560_; lean_object* v_res_1561_; 
v_sz_boxed_1559_ = lean_unbox_usize(v_sz_1549_);
lean_dec(v_sz_1549_);
v_i_boxed_1560_ = lean_unbox_usize(v_i_1550_);
lean_dec(v_i_1550_);
v_res_1561_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(v_self_1547_, v_as_1548_, v_sz_boxed_1559_, v_i_boxed_1560_, v_b_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_, v___y_1556_, v___y_1557_);
lean_dec_ref(v___y_1556_);
lean_dec_ref(v___y_1555_);
lean_dec(v___y_1554_);
lean_dec(v___y_1553_);
lean_dec_ref(v_as_1548_);
return v_res_1561_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0(lean_object* v_config_1562_, lean_object* v_self_1563_, lean_object* v_____r_1564_, lean_object* v_job_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_){
_start:
{
lean_object* v_extraDepTargets_1573_; size_t v_sz_1574_; size_t v___x_1575_; lean_object* v___x_1576_; 
v_extraDepTargets_1573_ = lean_ctor_get(v_config_1562_, 2);
v_sz_1574_ = lean_array_size(v_extraDepTargets_1573_);
v___x_1575_ = ((size_t)0ULL);
v___x_1576_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets_spec__0(v_self_1563_, v_extraDepTargets_1573_, v_sz_1574_, v___x_1575_, v_job_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_);
return v___x_1576_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0___boxed(lean_object* v_config_1577_, lean_object* v_self_1578_, lean_object* v_____r_1579_, lean_object* v_job_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_){
_start:
{
lean_object* v_res_1588_; 
v_res_1588_ = l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0(v_config_1577_, v_self_1578_, v_____r_1579_, v_job_1580_, v___y_1581_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_, v___y_1586_);
lean_dec_ref(v___y_1585_);
lean_dec_ref(v___y_1584_);
lean_dec(v___y_1583_);
lean_dec(v___y_1582_);
lean_dec_ref(v_config_1577_);
return v_res_1588_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1(uint8_t v___x_1589_, lean_object* v_self_1590_, lean_object* v_job_1591_, lean_object* v___f_1592_, lean_object* v___x_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_){
_start:
{
if (v___x_1589_ == 0)
{
lean_object* v___x_1601_; 
lean_inc_ref(v___y_1594_);
v___x_1601_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCacheWithWarning(v_self_1590_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_);
if (lean_obj_tag(v___x_1601_) == 0)
{
lean_object* v_a_1602_; lean_object* v_a_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; 
v_a_1602_ = lean_ctor_get(v___x_1601_, 0);
lean_inc(v_a_1602_);
v_a_1603_ = lean_ctor_get(v___x_1601_, 1);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1601_, 2);
v___x_1604_ = l_Lake_Job_add___redArg(v_job_1591_, v_a_1602_);
lean_inc_ref(v___y_1598_);
lean_inc_ref(v___y_1597_);
lean_inc(v___y_1596_);
lean_inc(v___y_1595_);
v___x_1605_ = lean_apply_9(v___f_1592_, v___x_1593_, v___x_1604_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v_a_1603_, lean_box(0));
return v___x_1605_;
}
else
{
lean_dec_ref(v___y_1594_);
lean_dec_ref(v___f_1592_);
lean_dec_ref(v_job_1591_);
return v___x_1601_;
}
}
else
{
lean_object* v___x_1606_; 
lean_dec_ref(v_self_1590_);
lean_inc_ref(v___y_1598_);
lean_inc_ref(v___y_1597_);
lean_inc(v___y_1596_);
lean_inc(v___y_1595_);
v___x_1606_ = lean_apply_9(v___f_1592_, v___x_1593_, v_job_1591_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, lean_box(0));
return v___x_1606_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1___boxed(lean_object* v___x_1607_, lean_object* v_self_1608_, lean_object* v_job_1609_, lean_object* v___f_1610_, lean_object* v___x_1611_, lean_object* v___y_1612_, lean_object* v___y_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_){
_start:
{
uint8_t v___x_4202__boxed_1619_; lean_object* v_res_1620_; 
v___x_4202__boxed_1619_ = lean_unbox(v___x_1607_);
v_res_1620_ = l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1(v___x_4202__boxed_1619_, v_self_1608_, v_job_1609_, v___f_1610_, v___x_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_);
lean_dec_ref(v___y_1616_);
lean_dec_ref(v___y_1615_);
lean_dec(v___y_1614_);
lean_dec(v___y_1613_);
return v_res_1620_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets(lean_object* v_self_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_, lean_object* v_a_1626_, lean_object* v_a_1627_, lean_object* v_a_1628_, lean_object* v_a_1629_){
_start:
{
lean_object* v_wsIdx_1631_; lean_object* v_baseName_1632_; lean_object* v_config_1633_; lean_object* v___f_1634_; lean_object* v___x_1635_; uint8_t v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; uint8_t v___x_1647_; uint8_t v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v_job_1654_; uint8_t v___x_1655_; lean_object* v___x_1656_; lean_object* v___y_1657_; lean_object* v___x_1658_; 
v_wsIdx_1631_ = lean_ctor_get(v_self_1623_, 0);
v_baseName_1632_ = lean_ctor_get(v_self_1623_, 1);
v_config_1633_ = lean_ctor_get(v_self_1623_, 6);
lean_inc_ref(v_self_1623_);
lean_inc_ref(v_config_1633_);
v___f_1634_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__0___boxed), 11, 2);
lean_closure_set(v___f_1634_, 0, v_config_1633_);
lean_closure_set(v___f_1634_, 1, v_self_1623_);
v___x_1635_ = l_Lake_instDataKindUnit;
v___x_1636_ = 1;
lean_inc(v_baseName_1632_);
v___x_1637_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1632_, v___x_1636_);
v___x_1638_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__0));
lean_inc_ref(v___x_1637_);
v___x_1639_ = lean_string_append(v___x_1637_, v___x_1638_);
v___x_1640_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___closed__1));
v___x_1641_ = lean_string_append(v___x_1640_, v___x_1637_);
lean_dec_ref(v___x_1637_);
v___x_1642_ = lean_string_append(v___x_1641_, v___x_1638_);
v___x_1643_ = lean_box(0);
v___x_1644_ = lean_box(0);
v___x_1645_ = lean_unsigned_to_nat(0u);
v___x_1646_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_1647_ = 0;
v___x_1648_ = 0;
v___x_1649_ = l_Lake_BuildTrace_nil(v___x_1642_);
v___x_1650_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_1650_, 0, v___x_1646_);
lean_ctor_set(v___x_1650_, 1, v___x_1649_);
lean_ctor_set(v___x_1650_, 2, v___x_1645_);
lean_ctor_set_uint8(v___x_1650_, sizeof(void*)*3, v___x_1647_);
lean_ctor_set_uint8(v___x_1650_, sizeof(void*)*3 + 1, v___x_1648_);
lean_ctor_set_uint8(v___x_1650_, sizeof(void*)*3 + 2, v___x_1648_);
v___x_1651_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1643_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
v___x_1652_ = lean_task_pure(v___x_1651_);
v___x_1653_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v_job_1654_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_job_1654_, 0, v___x_1652_);
lean_ctor_set(v_job_1654_, 1, v___x_1644_);
lean_ctor_set(v_job_1654_, 2, v___x_1653_);
lean_ctor_set_uint8(v_job_1654_, sizeof(void*)*3, v___x_1648_);
v___x_1655_ = lean_nat_dec_eq(v_wsIdx_1631_, v___x_1645_);
v___x_1656_ = lean_box(v___x_1655_);
v___y_1657_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___lam__1___boxed), 12, 5);
lean_closure_set(v___y_1657_, 0, v___x_1656_);
lean_closure_set(v___y_1657_, 1, v_self_1623_);
lean_closure_set(v___y_1657_, 2, v_job_1654_);
lean_closure_set(v___y_1657_, 3, v___f_1634_);
lean_closure_set(v___y_1657_, 4, v___x_1643_);
v___x_1658_ = l_Lake_ensureJob___redArg(v___x_1635_, v___y_1657_, v_a_1624_, v_a_1625_, v_a_1626_, v_a_1627_, v_a_1628_, v_a_1629_);
if (lean_obj_tag(v___x_1658_) == 0)
{
lean_object* v_a_1659_; lean_object* v_a_1660_; lean_object* v___x_1662_; uint8_t v_isShared_1663_; uint8_t v_isSharedCheck_1683_; 
v_a_1659_ = lean_ctor_get(v___x_1658_, 0);
v_a_1660_ = lean_ctor_get(v___x_1658_, 1);
v_isSharedCheck_1683_ = !lean_is_exclusive(v___x_1658_);
if (v_isSharedCheck_1683_ == 0)
{
v___x_1662_ = v___x_1658_;
v_isShared_1663_ = v_isSharedCheck_1683_;
goto v_resetjp_1661_;
}
else
{
lean_inc(v_a_1660_);
lean_inc(v_a_1659_);
lean_dec(v___x_1658_);
v___x_1662_ = lean_box(0);
v_isShared_1663_ = v_isSharedCheck_1683_;
goto v_resetjp_1661_;
}
v_resetjp_1661_:
{
lean_object* v_task_1664_; lean_object* v_kind_1665_; lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1681_; 
v_task_1664_ = lean_ctor_get(v_a_1659_, 0);
v_kind_1665_ = lean_ctor_get(v_a_1659_, 1);
v_isSharedCheck_1681_ = !lean_is_exclusive(v_a_1659_);
if (v_isSharedCheck_1681_ == 0)
{
lean_object* v_unused_1682_; 
v_unused_1682_ = lean_ctor_get(v_a_1659_, 2);
lean_dec(v_unused_1682_);
v___x_1667_ = v_a_1659_;
v_isShared_1668_ = v_isSharedCheck_1681_;
goto v_resetjp_1666_;
}
else
{
lean_inc(v_kind_1665_);
lean_inc(v_task_1664_);
lean_dec(v_a_1659_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1681_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v_registeredJobs_1669_; lean_object* v_job_1671_; 
v_registeredJobs_1669_ = lean_ctor_get(v_a_1628_, 4);
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 2, v___x_1639_);
v_job_1671_ = v___x_1667_;
goto v_reusejp_1670_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_task_1664_);
lean_ctor_set(v_reuseFailAlloc_1680_, 1, v_kind_1665_);
lean_ctor_set(v_reuseFailAlloc_1680_, 2, v___x_1639_);
v_job_1671_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1670_;
}
v_reusejp_1670_:
{
lean_object* v___x_1672_; lean_object* v___x_1673_; lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1676_; lean_object* v___x_1678_; 
lean_ctor_set_uint8(v_job_1671_, sizeof(void*)*3, v___x_1648_);
v___x_1672_ = lean_st_ref_take(v_registeredJobs_1669_);
lean_inc_ref(v_job_1671_);
v___x_1673_ = l_Lake_Job_toOpaque___redArg(v_job_1671_);
v___x_1674_ = lean_array_push(v___x_1672_, v___x_1673_);
v___x_1675_ = lean_st_ref_put(v_registeredJobs_1669_, v___x_1674_);
v___x_1676_ = l_Lake_Job_renew___redArg(v_job_1671_);
if (v_isShared_1663_ == 0)
{
lean_ctor_set(v___x_1662_, 0, v___x_1676_);
v___x_1678_ = v___x_1662_;
goto v_reusejp_1677_;
}
else
{
lean_object* v_reuseFailAlloc_1679_; 
v_reuseFailAlloc_1679_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1679_, 0, v___x_1676_);
lean_ctor_set(v_reuseFailAlloc_1679_, 1, v_a_1660_);
v___x_1678_ = v_reuseFailAlloc_1679_;
goto v_reusejp_1677_;
}
v_reusejp_1677_:
{
return v___x_1678_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1639_);
return v___x_1658_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets___boxed(lean_object* v_self_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_, lean_object* v_a_1691_){
_start:
{
lean_object* v_res_1692_; 
v_res_1692_ = l___private_Lake_Build_Package_0__Lake_Package_recBuildExtraDepTargets(v_self_1684_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_, v_a_1690_);
lean_dec_ref(v_a_1689_);
lean_dec_ref(v_a_1688_);
lean_dec(v_a_1687_);
lean_dec(v_a_1686_);
return v_res_1692_;
}
}
static lean_object* _init_l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1693_; lean_object* v___x_1694_; 
v___x_1693_ = lean_box(0);
v___x_1694_ = l_Lean_Json_compress(v___x_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(uint8_t v_fmt_1695_){
_start:
{
if (v_fmt_1695_ == 0)
{
lean_object* v___x_1696_; 
v___x_1696_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
return v___x_1696_;
}
else
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_obj_once(&l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0, &l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0_once, _init_l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___closed__0);
return v___x_1697_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg___boxed(lean_object* v_fmt_1698_){
_start:
{
uint8_t v_fmt_boxed_1699_; lean_object* v_res_1700_; 
v_fmt_boxed_1699_ = lean_unbox(v_fmt_1698_);
v_res_1700_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(v_fmt_boxed_1699_);
return v_res_1700_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0(uint8_t v_fmt_1701_, lean_object* v_a_1702_){
_start:
{
lean_object* v___x_1703_; 
v___x_1703_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(v_fmt_1701_);
return v___x_1703_;
}
}
LEAN_EXPORT lean_object* l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___boxed(lean_object* v_fmt_1704_, lean_object* v_a_1705_){
_start:
{
uint8_t v_fmt_boxed_1706_; lean_object* v_res_1707_; 
v_fmt_boxed_1706_ = lean_unbox(v_fmt_1704_);
v_res_1707_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0(v_fmt_boxed_1706_, v_a_1705_);
return v_res_1707_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig___lam__0(uint8_t v___y_1708_, lean_object* v___y_1709_){
_start:
{
lean_object* v___x_1710_; 
v___x_1710_ = l_Lake_formatQuery___at___00Lake_Package_extraDepFacetConfig_spec__0___redArg(v___y_1708_);
return v___x_1710_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_extraDepFacetConfig___lam__0___boxed(lean_object* v___y_1711_, lean_object* v___y_1712_){
_start:
{
uint8_t v___y_67__boxed_1713_; lean_object* v_res_1714_; 
v___y_67__boxed_1713_ = lean_unbox(v___y_1711_);
v_res_1714_ = l_Lake_Package_extraDepFacetConfig___lam__0(v___y_67__boxed_1713_, v___y_1712_);
return v_res_1714_;
}
}
static lean_object* _init_l_Lake_Package_extraDepFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_1717_; uint8_t v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; 
v___f_1717_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_1718_ = 1;
v___x_1719_ = l_Lake_instDataKindUnit;
v___x_1720_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__1));
v___x_1721_ = l_Lake_Package_keyword;
v___x_1722_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1722_, 0, v___x_1721_);
lean_ctor_set(v___x_1722_, 1, v___x_1720_);
lean_ctor_set(v___x_1722_, 2, v___x_1719_);
lean_ctor_set(v___x_1722_, 3, v___f_1717_);
lean_ctor_set_uint8(v___x_1722_, sizeof(void*)*4, v___x_1718_);
lean_ctor_set_uint8(v___x_1722_, sizeof(void*)*4 + 1, v___x_1718_);
return v___x_1722_;
}
}
static lean_object* _init_l_Lake_Package_extraDepFacetConfig(void){
_start:
{
lean_object* v___x_1723_; 
v___x_1723_ = lean_obj_once(&l_Lake_Package_extraDepFacetConfig___closed__2, &l_Lake_Package_extraDepFacetConfig___closed__2_once, _init_l_Lake_Package_extraDepFacetConfig___closed__2);
return v___x_1723_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(lean_object* v_self_1739_, lean_object* v_a_1740_, lean_object* v_a_1741_){
_start:
{
lean_object* v_origName_1743_; lean_object* v_dir_1744_; lean_object* v_scope_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; uint8_t v___x_1748_; 
v_origName_1743_ = lean_ctor_get(v_self_1739_, 3);
lean_inc(v_origName_1743_);
v_dir_1744_ = lean_ctor_get(v_self_1739_, 4);
lean_inc_ref(v_dir_1744_);
v_scope_1745_ = lean_ctor_get(v_self_1739_, 10);
lean_inc_ref(v_scope_1745_);
lean_dec_ref(v_self_1739_);
v___x_1746_ = lean_string_utf8_byte_size(v_scope_1745_);
v___x_1747_ = lean_unsigned_to_nat(0u);
v___x_1748_ = lean_nat_dec_eq(v___x_1746_, v___x_1747_);
if (v___x_1748_ == 0)
{
lean_object* v_log_1749_; uint8_t v_action_1750_; uint8_t v_wantsRebuild_1751_; uint8_t v_canceled_1752_; lean_object* v_trace_1753_; lean_object* v_buildTime_1754_; lean_object* v___x_1755_; lean_object* v___x_1756_; 
v_log_1749_ = lean_ctor_get(v_a_1741_, 0);
v_action_1750_ = lean_ctor_get_uint8(v_a_1741_, sizeof(void*)*3);
v_wantsRebuild_1751_ = lean_ctor_get_uint8(v_a_1741_, sizeof(void*)*3 + 1);
v_canceled_1752_ = lean_ctor_get_uint8(v_a_1741_, sizeof(void*)*3 + 2);
v_trace_1753_ = lean_ctor_get(v_a_1741_, 1);
v_buildTime_1754_ = lean_ctor_get(v_a_1741_, 2);
v___x_1755_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0));
v___x_1756_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_1755_, v_dir_1744_);
if (lean_obj_tag(v___x_1756_) == 1)
{
lean_object* v_toContext_1757_; lean_object* v_lakeEnv_1758_; lean_object* v_val_1759_; lean_object* v_toolchain_1760_; lean_object* v___x_1761_; uint8_t v___x_1762_; 
v_toContext_1757_ = lean_ctor_get(v_a_1740_, 1);
v_lakeEnv_1758_ = lean_ctor_get(v_toContext_1757_, 0);
v_val_1759_ = lean_ctor_get(v___x_1756_, 0);
lean_inc(v_val_1759_);
lean_dec_ref_known(v___x_1756_, 1);
v_toolchain_1760_ = lean_ctor_get(v_lakeEnv_1758_, 19);
v___x_1761_ = lean_string_utf8_byte_size(v_toolchain_1760_);
v___x_1762_ = lean_nat_dec_eq(v___x_1761_, v___x_1747_);
if (v___x_1762_ == 0)
{
lean_object* v___x_1763_; lean_object* v___x_1764_; lean_object* v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; lean_object* v___x_1769_; lean_object* v___x_1770_; lean_object* v___x_1771_; lean_object* v___x_1772_; lean_object* v___x_1773_; 
v___x_1763_ = l_Lean_Name_toString(v_origName_1743_, v___x_1748_);
lean_inc_ref(v_lakeEnv_1758_);
v___x_1764_ = l_Lake_Reservoir_pkgApiUrl(v_lakeEnv_1758_, v_scope_1745_, v___x_1763_);
lean_dec_ref(v___x_1763_);
lean_dec_ref(v_scope_1745_);
v___x_1765_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__1));
v___x_1766_ = lean_string_append(v___x_1764_, v___x_1765_);
v___x_1767_ = lean_string_append(v___x_1766_, v_val_1759_);
lean_dec(v_val_1759_);
v___x_1768_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__2));
v___x_1769_ = lean_string_append(v___x_1767_, v___x_1768_);
v___x_1770_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_1771_ = l_Lake_uriEncode(v_toolchain_1760_, v___x_1770_);
v___x_1772_ = lean_string_append(v___x_1769_, v___x_1771_);
lean_dec_ref(v___x_1771_);
v___x_1773_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1773_, 0, v___x_1772_);
lean_ctor_set(v___x_1773_, 1, v_a_1741_);
return v___x_1773_;
}
else
{
lean_object* v___x_1775_; uint8_t v_isShared_1776_; uint8_t v_isSharedCheck_1784_; 
lean_inc(v_buildTime_1754_);
lean_inc_ref(v_trace_1753_);
lean_inc_ref(v_log_1749_);
lean_dec(v_val_1759_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_origName_1743_);
v_isSharedCheck_1784_ = !lean_is_exclusive(v_a_1741_);
if (v_isSharedCheck_1784_ == 0)
{
lean_object* v_unused_1785_; lean_object* v_unused_1786_; lean_object* v_unused_1787_; 
v_unused_1785_ = lean_ctor_get(v_a_1741_, 2);
lean_dec(v_unused_1785_);
v_unused_1786_ = lean_ctor_get(v_a_1741_, 1);
lean_dec(v_unused_1786_);
v_unused_1787_ = lean_ctor_get(v_a_1741_, 0);
lean_dec(v_unused_1787_);
v___x_1775_ = v_a_1741_;
v_isShared_1776_ = v_isSharedCheck_1784_;
goto v_resetjp_1774_;
}
else
{
lean_dec(v_a_1741_);
v___x_1775_ = lean_box(0);
v_isShared_1776_ = v_isSharedCheck_1784_;
goto v_resetjp_1774_;
}
v_resetjp_1774_:
{
lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1779_; lean_object* v___x_1781_; 
v___x_1777_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__4));
v___x_1778_ = lean_array_get_size(v_log_1749_);
v___x_1779_ = lean_array_push(v_log_1749_, v___x_1777_);
if (v_isShared_1776_ == 0)
{
lean_ctor_set(v___x_1775_, 0, v___x_1779_);
v___x_1781_ = v___x_1775_;
goto v_reusejp_1780_;
}
else
{
lean_object* v_reuseFailAlloc_1783_; 
v_reuseFailAlloc_1783_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1783_, 0, v___x_1779_);
lean_ctor_set(v_reuseFailAlloc_1783_, 1, v_trace_1753_);
lean_ctor_set(v_reuseFailAlloc_1783_, 2, v_buildTime_1754_);
lean_ctor_set_uint8(v_reuseFailAlloc_1783_, sizeof(void*)*3, v_action_1750_);
lean_ctor_set_uint8(v_reuseFailAlloc_1783_, sizeof(void*)*3 + 1, v_wantsRebuild_1751_);
lean_ctor_set_uint8(v_reuseFailAlloc_1783_, sizeof(void*)*3 + 2, v_canceled_1752_);
v___x_1781_ = v_reuseFailAlloc_1783_;
goto v_reusejp_1780_;
}
v_reusejp_1780_:
{
lean_object* v___x_1782_; 
v___x_1782_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1782_, 0, v___x_1778_);
lean_ctor_set(v___x_1782_, 1, v___x_1781_);
return v___x_1782_;
}
}
}
}
else
{
lean_object* v___x_1789_; uint8_t v_isShared_1790_; uint8_t v_isSharedCheck_1798_; 
lean_inc(v_buildTime_1754_);
lean_inc_ref(v_trace_1753_);
lean_inc_ref(v_log_1749_);
lean_dec(v___x_1756_);
lean_dec_ref(v_scope_1745_);
lean_dec(v_origName_1743_);
v_isSharedCheck_1798_ = !lean_is_exclusive(v_a_1741_);
if (v_isSharedCheck_1798_ == 0)
{
lean_object* v_unused_1799_; lean_object* v_unused_1800_; lean_object* v_unused_1801_; 
v_unused_1799_ = lean_ctor_get(v_a_1741_, 2);
lean_dec(v_unused_1799_);
v_unused_1800_ = lean_ctor_get(v_a_1741_, 1);
lean_dec(v_unused_1800_);
v_unused_1801_ = lean_ctor_get(v_a_1741_, 0);
lean_dec(v_unused_1801_);
v___x_1789_ = v_a_1741_;
v_isShared_1790_ = v_isSharedCheck_1798_;
goto v_resetjp_1788_;
}
else
{
lean_dec(v_a_1741_);
v___x_1789_ = lean_box(0);
v_isShared_1790_ = v_isSharedCheck_1798_;
goto v_resetjp_1788_;
}
v_resetjp_1788_:
{
lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___x_1795_; 
v___x_1791_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__6));
v___x_1792_ = lean_array_get_size(v_log_1749_);
v___x_1793_ = lean_array_push(v_log_1749_, v___x_1791_);
if (v_isShared_1790_ == 0)
{
lean_ctor_set(v___x_1789_, 0, v___x_1793_);
v___x_1795_ = v___x_1789_;
goto v_reusejp_1794_;
}
else
{
lean_object* v_reuseFailAlloc_1797_; 
v_reuseFailAlloc_1797_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1797_, 0, v___x_1793_);
lean_ctor_set(v_reuseFailAlloc_1797_, 1, v_trace_1753_);
lean_ctor_set(v_reuseFailAlloc_1797_, 2, v_buildTime_1754_);
lean_ctor_set_uint8(v_reuseFailAlloc_1797_, sizeof(void*)*3, v_action_1750_);
lean_ctor_set_uint8(v_reuseFailAlloc_1797_, sizeof(void*)*3 + 1, v_wantsRebuild_1751_);
lean_ctor_set_uint8(v_reuseFailAlloc_1797_, sizeof(void*)*3 + 2, v_canceled_1752_);
v___x_1795_ = v_reuseFailAlloc_1797_;
goto v_reusejp_1794_;
}
v_reusejp_1794_:
{
lean_object* v___x_1796_; 
v___x_1796_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1796_, 0, v___x_1792_);
lean_ctor_set(v___x_1796_, 1, v___x_1795_);
return v___x_1796_;
}
}
}
}
else
{
lean_object* v_log_1802_; uint8_t v_action_1803_; uint8_t v_wantsRebuild_1804_; uint8_t v_canceled_1805_; lean_object* v_trace_1806_; lean_object* v_buildTime_1807_; lean_object* v___x_1809_; uint8_t v_isShared_1810_; uint8_t v_isSharedCheck_1818_; 
lean_dec_ref(v_scope_1745_);
lean_dec_ref(v_dir_1744_);
lean_dec(v_origName_1743_);
v_log_1802_ = lean_ctor_get(v_a_1741_, 0);
v_action_1803_ = lean_ctor_get_uint8(v_a_1741_, sizeof(void*)*3);
v_wantsRebuild_1804_ = lean_ctor_get_uint8(v_a_1741_, sizeof(void*)*3 + 1);
v_canceled_1805_ = lean_ctor_get_uint8(v_a_1741_, sizeof(void*)*3 + 2);
v_trace_1806_ = lean_ctor_get(v_a_1741_, 1);
v_buildTime_1807_ = lean_ctor_get(v_a_1741_, 2);
v_isSharedCheck_1818_ = !lean_is_exclusive(v_a_1741_);
if (v_isSharedCheck_1818_ == 0)
{
v___x_1809_ = v_a_1741_;
v_isShared_1810_ = v_isSharedCheck_1818_;
goto v_resetjp_1808_;
}
else
{
lean_inc(v_buildTime_1807_);
lean_inc(v_trace_1806_);
lean_inc(v_log_1802_);
lean_dec(v_a_1741_);
v___x_1809_ = lean_box(0);
v_isShared_1810_ = v_isSharedCheck_1818_;
goto v_resetjp_1808_;
}
v_resetjp_1808_:
{
lean_object* v___x_1811_; lean_object* v___x_1812_; lean_object* v___x_1813_; lean_object* v___x_1815_; 
v___x_1811_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__8));
v___x_1812_ = lean_array_get_size(v_log_1802_);
v___x_1813_ = lean_array_push(v_log_1802_, v___x_1811_);
if (v_isShared_1810_ == 0)
{
lean_ctor_set(v___x_1809_, 0, v___x_1813_);
v___x_1815_ = v___x_1809_;
goto v_reusejp_1814_;
}
else
{
lean_object* v_reuseFailAlloc_1817_; 
v_reuseFailAlloc_1817_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1817_, 0, v___x_1813_);
lean_ctor_set(v_reuseFailAlloc_1817_, 1, v_trace_1806_);
lean_ctor_set(v_reuseFailAlloc_1817_, 2, v_buildTime_1807_);
lean_ctor_set_uint8(v_reuseFailAlloc_1817_, sizeof(void*)*3, v_action_1803_);
lean_ctor_set_uint8(v_reuseFailAlloc_1817_, sizeof(void*)*3 + 1, v_wantsRebuild_1804_);
lean_ctor_set_uint8(v_reuseFailAlloc_1817_, sizeof(void*)*3 + 2, v_canceled_1805_);
v___x_1815_ = v_reuseFailAlloc_1817_;
goto v_reusejp_1814_;
}
v_reusejp_1814_:
{
lean_object* v___x_1816_; 
v___x_1816_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1816_, 0, v___x_1812_);
lean_ctor_set(v___x_1816_, 1, v___x_1815_);
return v___x_1816_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___boxed(lean_object* v_self_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_){
_start:
{
lean_object* v_res_1823_; 
v_res_1823_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(v_self_1819_, v_a_1820_, v_a_1821_);
lean_dec_ref(v_a_1820_);
return v_res_1823_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl(lean_object* v_self_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_, lean_object* v_a_1827_, lean_object* v_a_1828_, lean_object* v_a_1829_, lean_object* v_a_1830_){
_start:
{
lean_object* v___x_1832_; 
v___x_1832_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(v_self_1824_, v_a_1829_, v_a_1830_);
return v___x_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___boxed(lean_object* v_self_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_, lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_a_1840_){
_start:
{
lean_object* v_res_1841_; 
v_res_1841_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl(v_self_1833_, v_a_1834_, v_a_1835_, v_a_1836_, v_a_1837_, v_a_1838_, v_a_1839_);
lean_dec_ref(v_a_1838_);
lean_dec_ref(v_a_1837_);
lean_dec(v_a_1836_);
lean_dec(v_a_1835_);
lean_dec_ref(v_a_1834_);
return v_res_1841_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0(lean_object* v_fetch_1842_, lean_object* v_pkg_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_){
_start:
{
uint8_t v_r_1852_; lean_object* v___y_1853_; lean_object* v___x_1856_; 
lean_inc_ref(v___y_1848_);
lean_inc_ref(v___y_1847_);
lean_inc(v___y_1846_);
lean_inc(v___y_1845_);
v___x_1856_ = lean_apply_8(v_fetch_1842_, v_pkg_1843_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, lean_box(0));
if (lean_obj_tag(v___x_1856_) == 0)
{
lean_object* v_a_1857_; uint8_t v___x_1858_; 
v_a_1857_ = lean_ctor_get(v___x_1856_, 1);
lean_inc(v_a_1857_);
lean_dec_ref_known(v___x_1856_, 2);
v___x_1858_ = 1;
v_r_1852_ = v___x_1858_;
v___y_1853_ = v_a_1857_;
goto v___jp_1851_;
}
else
{
lean_object* v_a_1859_; lean_object* v_log_1860_; uint8_t v_action_1861_; uint8_t v_wantsRebuild_1862_; uint8_t v_canceled_1863_; lean_object* v_trace_1864_; lean_object* v_buildTime_1865_; lean_object* v___x_1867_; uint8_t v_isShared_1868_; uint8_t v_isSharedCheck_1875_; 
v_a_1859_ = lean_ctor_get(v___x_1856_, 1);
lean_inc(v_a_1859_);
lean_dec_ref_known(v___x_1856_, 2);
v_log_1860_ = lean_ctor_get(v_a_1859_, 0);
v_action_1861_ = lean_ctor_get_uint8(v_a_1859_, sizeof(void*)*3);
v_wantsRebuild_1862_ = lean_ctor_get_uint8(v_a_1859_, sizeof(void*)*3 + 1);
v_canceled_1863_ = lean_ctor_get_uint8(v_a_1859_, sizeof(void*)*3 + 2);
v_trace_1864_ = lean_ctor_get(v_a_1859_, 1);
v_buildTime_1865_ = lean_ctor_get(v_a_1859_, 2);
v_isSharedCheck_1875_ = !lean_is_exclusive(v_a_1859_);
if (v_isSharedCheck_1875_ == 0)
{
v___x_1867_ = v_a_1859_;
v_isShared_1868_ = v_isSharedCheck_1875_;
goto v_resetjp_1866_;
}
else
{
lean_inc(v_buildTime_1865_);
lean_inc(v_trace_1864_);
lean_inc(v_log_1860_);
lean_dec(v_a_1859_);
v___x_1867_ = lean_box(0);
v_isShared_1868_ = v_isSharedCheck_1875_;
goto v_resetjp_1866_;
}
v_resetjp_1866_:
{
uint8_t v___x_1869_; uint8_t v___x_1870_; lean_object* v___x_1872_; 
v___x_1869_ = 4;
v___x_1870_ = l_Lake_JobAction_merge(v_action_1861_, v___x_1869_);
if (v_isShared_1868_ == 0)
{
v___x_1872_ = v___x_1867_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_log_1860_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v_trace_1864_);
lean_ctor_set(v_reuseFailAlloc_1874_, 2, v_buildTime_1865_);
lean_ctor_set_uint8(v_reuseFailAlloc_1874_, sizeof(void*)*3 + 1, v_wantsRebuild_1862_);
lean_ctor_set_uint8(v_reuseFailAlloc_1874_, sizeof(void*)*3 + 2, v_canceled_1863_);
v___x_1872_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
uint8_t v___x_1873_; 
lean_ctor_set_uint8(v___x_1872_, sizeof(void*)*3, v___x_1870_);
v___x_1873_ = 0;
v_r_1852_ = v___x_1873_;
v___y_1853_ = v___x_1872_;
goto v___jp_1851_;
}
}
}
v___jp_1851_:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; 
v___x_1854_ = lean_box(v_r_1852_);
v___x_1855_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
lean_ctor_set(v___x_1855_, 1, v___y_1853_);
return v___x_1855_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0___boxed(lean_object* v_fetch_1876_, lean_object* v_pkg_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_){
_start:
{
lean_object* v_res_1885_; 
v_res_1885_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0(v_fetch_1876_, v_pkg_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec_ref(v___y_1881_);
lean_dec(v___y_1880_);
lean_dec(v___y_1879_);
return v_res_1885_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1(lean_object* v_fetch_1886_, lean_object* v_facet_1887_, lean_object* v___x_1888_, lean_object* v_pkg_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_){
_start:
{
lean_object* v_baseName_1897_; lean_object* v___f_1898_; uint8_t v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; lean_object* v___x_1904_; lean_object* v___x_1905_; lean_object* v___x_1906_; lean_object* v___x_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___x_1911_; 
v_baseName_1897_ = lean_ctor_get(v_pkg_1889_, 1);
lean_inc(v_baseName_1897_);
v___f_1898_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__0___boxed), 9, 2);
lean_closure_set(v___f_1898_, 0, v_fetch_1886_);
lean_closure_set(v___f_1898_, 1, v_pkg_1889_);
v___x_1899_ = 1;
v___x_1900_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_1897_, v___x_1899_);
v___x_1901_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_1902_ = lean_string_append(v___x_1900_, v___x_1901_);
v___x_1903_ = l_Lake_Name_eraseHead(v_facet_1887_);
v___x_1904_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1903_, v___x_1899_);
v___x_1905_ = lean_string_append(v___x_1902_, v___x_1904_);
lean_dec_ref(v___x_1904_);
v___x_1906_ = lean_unsigned_to_nat(0u);
v___x_1907_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_1888_);
v___x_1908_ = lean_alloc_closure((void*)(l_Lake_Job_async___boxed), 12, 5);
lean_closure_set(v___x_1908_, 0, lean_box(0));
lean_closure_set(v___x_1908_, 1, v___x_1888_);
lean_closure_set(v___x_1908_, 2, v___f_1898_);
lean_closure_set(v___x_1908_, 3, v___x_1906_);
lean_closure_set(v___x_1908_, 4, v___x_1907_);
v___x_1909_ = lean_alloc_closure((void*)(l_Lake_JobM_runSpawnM___boxed), 9, 2);
lean_closure_set(v___x_1909_, 0, lean_box(0));
lean_closure_set(v___x_1909_, 1, v___x_1908_);
v___x_1910_ = lean_alloc_closure((void*)(l_Lake_FetchM_runJobM___boxed), 9, 2);
lean_closure_set(v___x_1910_, 0, lean_box(0));
lean_closure_set(v___x_1910_, 1, v___x_1909_);
v___x_1911_ = l_Lake_ensureJob___redArg(v___x_1888_, v___x_1910_, v___y_1890_, v___y_1891_, v___y_1892_, v___y_1893_, v___y_1894_, v___y_1895_);
if (lean_obj_tag(v___x_1911_) == 0)
{
lean_object* v_a_1912_; lean_object* v_a_1913_; lean_object* v___x_1915_; uint8_t v_isShared_1916_; uint8_t v_isSharedCheck_1936_; 
v_a_1912_ = lean_ctor_get(v___x_1911_, 0);
v_a_1913_ = lean_ctor_get(v___x_1911_, 1);
v_isSharedCheck_1936_ = !lean_is_exclusive(v___x_1911_);
if (v_isSharedCheck_1936_ == 0)
{
v___x_1915_ = v___x_1911_;
v_isShared_1916_ = v_isSharedCheck_1936_;
goto v_resetjp_1914_;
}
else
{
lean_inc(v_a_1913_);
lean_inc(v_a_1912_);
lean_dec(v___x_1911_);
v___x_1915_ = lean_box(0);
v_isShared_1916_ = v_isSharedCheck_1936_;
goto v_resetjp_1914_;
}
v_resetjp_1914_:
{
lean_object* v_task_1917_; lean_object* v_kind_1918_; lean_object* v___x_1920_; uint8_t v_isShared_1921_; uint8_t v_isSharedCheck_1934_; 
v_task_1917_ = lean_ctor_get(v_a_1912_, 0);
v_kind_1918_ = lean_ctor_get(v_a_1912_, 1);
v_isSharedCheck_1934_ = !lean_is_exclusive(v_a_1912_);
if (v_isSharedCheck_1934_ == 0)
{
lean_object* v_unused_1935_; 
v_unused_1935_ = lean_ctor_get(v_a_1912_, 2);
lean_dec(v_unused_1935_);
v___x_1920_ = v_a_1912_;
v_isShared_1921_ = v_isSharedCheck_1934_;
goto v_resetjp_1919_;
}
else
{
lean_inc(v_kind_1918_);
lean_inc(v_task_1917_);
lean_dec(v_a_1912_);
v___x_1920_ = lean_box(0);
v_isShared_1921_ = v_isSharedCheck_1934_;
goto v_resetjp_1919_;
}
v_resetjp_1919_:
{
lean_object* v_registeredJobs_1922_; lean_object* v_job_1924_; 
v_registeredJobs_1922_ = lean_ctor_get(v___y_1894_, 4);
if (v_isShared_1921_ == 0)
{
lean_ctor_set(v___x_1920_, 2, v___x_1905_);
v_job_1924_ = v___x_1920_;
goto v_reusejp_1923_;
}
else
{
lean_object* v_reuseFailAlloc_1933_; 
v_reuseFailAlloc_1933_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_1933_, 0, v_task_1917_);
lean_ctor_set(v_reuseFailAlloc_1933_, 1, v_kind_1918_);
lean_ctor_set(v_reuseFailAlloc_1933_, 2, v___x_1905_);
v_job_1924_ = v_reuseFailAlloc_1933_;
goto v_reusejp_1923_;
}
v_reusejp_1923_:
{
lean_object* v___x_1925_; lean_object* v___x_1926_; lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; lean_object* v___x_1931_; 
lean_ctor_set_uint8(v_job_1924_, sizeof(void*)*3, v___x_1899_);
v___x_1925_ = lean_st_ref_take(v_registeredJobs_1922_);
lean_inc_ref(v_job_1924_);
v___x_1926_ = l_Lake_Job_toOpaque___redArg(v_job_1924_);
v___x_1927_ = lean_array_push(v___x_1925_, v___x_1926_);
v___x_1928_ = lean_st_ref_put(v_registeredJobs_1922_, v___x_1927_);
v___x_1929_ = l_Lake_Job_renew___redArg(v_job_1924_);
if (v_isShared_1916_ == 0)
{
lean_ctor_set(v___x_1915_, 0, v___x_1929_);
v___x_1931_ = v___x_1915_;
goto v_reusejp_1930_;
}
else
{
lean_object* v_reuseFailAlloc_1932_; 
v_reuseFailAlloc_1932_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1932_, 0, v___x_1929_);
lean_ctor_set(v_reuseFailAlloc_1932_, 1, v_a_1913_);
v___x_1931_ = v_reuseFailAlloc_1932_;
goto v_reusejp_1930_;
}
v_reusejp_1930_:
{
return v___x_1931_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_1905_);
return v___x_1911_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed(lean_object* v_fetch_1937_, lean_object* v_facet_1938_, lean_object* v___x_1939_, lean_object* v_pkg_1940_, lean_object* v___y_1941_, lean_object* v___y_1942_, lean_object* v___y_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_){
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1(v_fetch_1937_, v_facet_1938_, v___x_1939_, v_pkg_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec_ref(v___y_1944_);
lean_dec(v___y_1943_);
lean_dec(v___y_1942_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg(lean_object* v_facet_1956_, lean_object* v_fetch_1957_){
_start:
{
lean_object* v___x_1958_; lean_object* v___f_1959_; lean_object* v___x_1960_; uint8_t v___x_1961_; lean_object* v___x_1962_; lean_object* v___x_1963_; 
v___x_1958_ = l_Lake_instDataKindBool;
v___f_1959_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed), 11, 3);
lean_closure_set(v___f_1959_, 0, v_fetch_1957_);
lean_closure_set(v___f_1959_, 1, v_facet_1956_);
lean_closure_set(v___f_1959_, 2, v___x_1958_);
v___x_1960_ = l_Lake_Package_keyword;
v___x_1961_ = 1;
v___x_1962_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_1963_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1963_, 0, v___x_1960_);
lean_ctor_set(v___x_1963_, 1, v___f_1959_);
lean_ctor_set(v___x_1963_, 2, v___x_1958_);
lean_ctor_set(v___x_1963_, 3, v___x_1962_);
lean_ctor_set_uint8(v___x_1963_, sizeof(void*)*4, v___x_1961_);
lean_ctor_set_uint8(v___x_1963_, sizeof(void*)*4 + 1, v___x_1961_);
return v___x_1963_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig(lean_object* v_facet_1964_, lean_object* v_fetch_1965_, lean_object* v_inst_1966_){
_start:
{
lean_object* v___x_1967_; lean_object* v___f_1968_; lean_object* v___x_1969_; uint8_t v___x_1970_; lean_object* v___x_1971_; lean_object* v___x_1972_; 
v___x_1967_ = l_Lake_instDataKindBool;
v___f_1968_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___lam__1___boxed), 11, 3);
lean_closure_set(v___f_1968_, 0, v_fetch_1965_);
lean_closure_set(v___f_1968_, 1, v_facet_1964_);
lean_closure_set(v___f_1968_, 2, v___x_1967_);
v___x_1969_ = l_Lake_Package_keyword;
v___x_1970_ = 1;
v___x_1971_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_1972_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_1972_, 0, v___x_1969_);
lean_ctor_set(v___x_1972_, 1, v___f_1968_);
lean_ctor_set(v___x_1972_, 2, v___x_1967_);
lean_ctor_set(v___x_1972_, 3, v___x_1971_);
lean_ctor_set_uint8(v___x_1972_, sizeof(void*)*4, v___x_1970_);
lean_ctor_set_uint8(v___x_1972_, sizeof(void*)*4 + 1, v___x_1970_);
return v___x_1972_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(lean_object* v_x_1973_, lean_object* v_x_1974_){
_start:
{
if (lean_obj_tag(v_x_1973_) == 0)
{
if (lean_obj_tag(v_x_1974_) == 0)
{
uint8_t v___x_1975_; 
v___x_1975_ = 1;
return v___x_1975_;
}
else
{
uint8_t v___x_1976_; 
v___x_1976_ = 0;
return v___x_1976_;
}
}
else
{
if (lean_obj_tag(v_x_1974_) == 0)
{
uint8_t v___x_1977_; 
v___x_1977_ = 0;
return v___x_1977_;
}
else
{
lean_object* v_val_1978_; uint8_t v___x_1979_; 
v_val_1978_ = lean_ctor_get(v_x_1974_, 0);
v___x_1979_ = lean_unbox(v_val_1978_);
if (v___x_1979_ == 0)
{
lean_object* v_val_1980_; uint8_t v___x_1981_; 
v_val_1980_ = lean_ctor_get(v_x_1973_, 0);
v___x_1981_ = lean_unbox(v_val_1980_);
if (v___x_1981_ == 0)
{
uint8_t v___x_1982_; 
v___x_1982_ = 1;
return v___x_1982_;
}
else
{
uint8_t v___x_1983_; 
v___x_1983_ = lean_unbox(v_val_1978_);
return v___x_1983_;
}
}
else
{
lean_object* v_val_1984_; uint8_t v___x_1985_; 
v_val_1984_ = lean_ctor_get(v_x_1973_, 0);
v___x_1985_ = lean_unbox(v_val_1984_);
return v___x_1985_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1___boxed(lean_object* v_x_1986_, lean_object* v_x_1987_){
_start:
{
uint8_t v_res_1988_; lean_object* v_r_1989_; 
v_res_1988_ = l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(v_x_1986_, v_x_1987_);
lean_dec(v_x_1987_);
lean_dec(v_x_1986_);
v_r_1989_ = lean_box(v_res_1988_);
return v_r_1989_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0(lean_object* v_val_1990_, lean_object* v_e_1991_){
_start:
{
lean_object* v___x_1993_; lean_object* v___x_1994_; lean_object* v___x_1995_; 
v___x_1993_ = lean_st_ref_take(v_val_1990_);
v___x_1994_ = lean_array_push(v___x_1993_, v_e_1991_);
v___x_1995_ = lean_st_ref_put(v_val_1990_, v___x_1994_);
return v___x_1995_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0___boxed(lean_object* v_val_1996_, lean_object* v_e_1997_, lean_object* v___y_1998_){
_start:
{
lean_object* v_res_1999_; 
v_res_1999_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0(v_val_1996_, v_e_1997_);
lean_dec(v_val_1996_);
return v_res_1999_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(lean_object* v_pkg_2003_, lean_object* v___x_2004_, lean_object* v_val_2005_, lean_object* v_a_2006_, lean_object* v___y_2007_, lean_object* v___y_2008_, uint8_t v___y_2009_, lean_object* v_as_2010_, size_t v_sz_2011_, size_t v_i_2012_, lean_object* v_b_2013_, lean_object* v___y_2014_){
_start:
{
uint8_t v___x_2016_; 
v___x_2016_ = lean_usize_dec_lt(v_i_2012_, v_sz_2011_);
if (v___x_2016_ == 0)
{
lean_object* v___x_2017_; 
lean_dec(v_a_2006_);
lean_dec_ref(v_val_2005_);
lean_dec_ref(v___x_2004_);
lean_dec_ref(v_pkg_2003_);
v___x_2017_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2017_, 0, v_b_2013_);
return v___x_2017_;
}
else
{
lean_object* v___x_2018_; lean_object* v___x_2019_; lean_object* v_a_2020_; lean_object* v___x_2021_; lean_object* v___x_2022_; 
lean_dec_ref(v_b_2013_);
v___x_2018_ = lean_box(0);
v___x_2019_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0));
v_a_2020_ = lean_array_uget_borrowed(v_as_2010_, v_i_2012_);
lean_inc_ref(v_pkg_2003_);
v___x_2021_ = l_Lake_Package_cacheScope(v_pkg_2003_);
lean_inc(v_a_2006_);
lean_inc_ref(v_val_2005_);
lean_inc_ref(v___x_2004_);
lean_inc(v_a_2020_);
v___x_2022_ = l_Lake_CacheService_downloadRevisionOutputs_x3f(v_a_2020_, v___x_2004_, v_val_2005_, v___x_2021_, v_a_2006_, v___y_2007_, v___y_2008_, v___y_2009_, v___y_2014_);
if (lean_obj_tag(v___x_2022_) == 0)
{
lean_object* v_a_2023_; lean_object* v___x_2025_; uint8_t v_isShared_2026_; uint8_t v_isSharedCheck_2035_; 
v_a_2023_ = lean_ctor_get(v___x_2022_, 0);
v_isSharedCheck_2035_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2035_ == 0)
{
v___x_2025_ = v___x_2022_;
v_isShared_2026_ = v_isSharedCheck_2035_;
goto v_resetjp_2024_;
}
else
{
lean_inc(v_a_2023_);
lean_dec(v___x_2022_);
v___x_2025_ = lean_box(0);
v_isShared_2026_ = v_isSharedCheck_2035_;
goto v_resetjp_2024_;
}
v_resetjp_2024_:
{
if (lean_obj_tag(v_a_2023_) == 1)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2030_; 
lean_dec(v_a_2006_);
lean_dec_ref(v_val_2005_);
lean_dec_ref(v___x_2004_);
lean_dec_ref(v_pkg_2003_);
v___x_2027_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2027_, 0, v_a_2023_);
v___x_2028_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2028_, 0, v___x_2027_);
lean_ctor_set(v___x_2028_, 1, v___x_2018_);
if (v_isShared_2026_ == 0)
{
lean_ctor_set(v___x_2025_, 0, v___x_2028_);
v___x_2030_ = v___x_2025_;
goto v_reusejp_2029_;
}
else
{
lean_object* v_reuseFailAlloc_2031_; 
v_reuseFailAlloc_2031_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2031_, 0, v___x_2028_);
v___x_2030_ = v_reuseFailAlloc_2031_;
goto v_reusejp_2029_;
}
v_reusejp_2029_:
{
return v___x_2030_;
}
}
else
{
size_t v___x_2032_; size_t v___x_2033_; 
lean_del_object(v___x_2025_);
lean_dec(v_a_2023_);
v___x_2032_ = ((size_t)1ULL);
v___x_2033_ = lean_usize_add(v_i_2012_, v___x_2032_);
v_i_2012_ = v___x_2033_;
v_b_2013_ = v___x_2019_;
goto _start;
}
}
}
else
{
lean_object* v_a_2036_; lean_object* v___x_2038_; uint8_t v_isShared_2039_; uint8_t v_isSharedCheck_2043_; 
lean_dec(v_a_2006_);
lean_dec_ref(v_val_2005_);
lean_dec_ref(v___x_2004_);
lean_dec_ref(v_pkg_2003_);
v_a_2036_ = lean_ctor_get(v___x_2022_, 0);
v_isSharedCheck_2043_ = !lean_is_exclusive(v___x_2022_);
if (v_isSharedCheck_2043_ == 0)
{
v___x_2038_ = v___x_2022_;
v_isShared_2039_ = v_isSharedCheck_2043_;
goto v_resetjp_2037_;
}
else
{
lean_inc(v_a_2036_);
lean_dec(v___x_2022_);
v___x_2038_ = lean_box(0);
v_isShared_2039_ = v_isSharedCheck_2043_;
goto v_resetjp_2037_;
}
v_resetjp_2037_:
{
lean_object* v___x_2041_; 
if (v_isShared_2039_ == 0)
{
v___x_2041_ = v___x_2038_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v_a_2036_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
return v___x_2041_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___boxed(lean_object* v_pkg_2044_, lean_object* v___x_2045_, lean_object* v_val_2046_, lean_object* v_a_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v_as_2051_, lean_object* v_sz_2052_, lean_object* v_i_2053_, lean_object* v_b_2054_, lean_object* v___y_2055_, lean_object* v___y_2056_){
_start:
{
uint8_t v___y_121453__boxed_2057_; size_t v_sz_boxed_2058_; size_t v_i_boxed_2059_; lean_object* v_res_2060_; 
v___y_121453__boxed_2057_ = lean_unbox(v___y_2050_);
v_sz_boxed_2058_ = lean_unbox_usize(v_sz_2052_);
lean_dec(v_sz_2052_);
v_i_boxed_2059_ = lean_unbox_usize(v_i_2053_);
lean_dec(v_i_2053_);
v_res_2060_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(v_pkg_2044_, v___x_2045_, v_val_2046_, v_a_2047_, v___y_2048_, v___y_2049_, v___y_121453__boxed_2057_, v_as_2051_, v_sz_boxed_2058_, v_i_boxed_2059_, v_b_2054_, v___y_2055_);
lean_dec_ref(v___y_2055_);
lean_dec_ref(v_as_2051_);
lean_dec_ref(v___y_2049_);
lean_dec_ref(v___y_2048_);
return v_res_2060_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(lean_object* v_dir_2061_, lean_object* v_val_2062_, lean_object* v_a_2063_, lean_object* v_pkg_2064_, lean_object* v_lakeCache_2065_, lean_object* v___y_2066_, lean_object* v___y_2067_, uint8_t v___y_2068_, lean_object* v_____r_2069_, lean_object* v___y_2070_, lean_object* v___y_2071_, lean_object* v___y_2072_, lean_object* v___y_2073_, lean_object* v___y_2074_, lean_object* v___y_2075_){
_start:
{
lean_object* v_toBuildConfig_2077_; lean_object* v_log_2078_; uint8_t v_action_2079_; uint8_t v_wantsRebuild_2080_; uint8_t v_canceled_2081_; lean_object* v_trace_2082_; lean_object* v_buildTime_2083_; lean_object* v___x_2085_; uint8_t v_isShared_2086_; uint8_t v_isSharedCheck_2157_; 
v_toBuildConfig_2077_ = lean_ctor_get(v___y_2074_, 0);
v_log_2078_ = lean_ctor_get(v___y_2075_, 0);
v_action_2079_ = lean_ctor_get_uint8(v___y_2075_, sizeof(void*)*3);
v_wantsRebuild_2080_ = lean_ctor_get_uint8(v___y_2075_, sizeof(void*)*3 + 1);
v_canceled_2081_ = lean_ctor_get_uint8(v___y_2075_, sizeof(void*)*3 + 2);
v_trace_2082_ = lean_ctor_get(v___y_2075_, 1);
v_buildTime_2083_ = lean_ctor_get(v___y_2075_, 2);
v_isSharedCheck_2157_ = !lean_is_exclusive(v___y_2075_);
if (v_isSharedCheck_2157_ == 0)
{
v___x_2085_ = v___y_2075_;
v_isShared_2086_ = v_isSharedCheck_2157_;
goto v_resetjp_2084_;
}
else
{
lean_inc(v_buildTime_2083_);
lean_inc(v_trace_2082_);
lean_inc(v_log_2078_);
lean_dec(v___y_2075_);
v___x_2085_ = lean_box(0);
v_isShared_2086_ = v_isSharedCheck_2157_;
goto v_resetjp_2084_;
}
v_resetjp_2084_:
{
lean_object* v_maxRevs_2087_; lean_object* v___x_2088_; 
v_maxRevs_2087_ = lean_ctor_get(v_toBuildConfig_2077_, 5);
lean_inc(v_maxRevs_2087_);
v___x_2088_ = l_Lake_GitRepo_getHeadRevisions(v_dir_2061_, v_maxRevs_2087_, v_log_2078_);
if (lean_obj_tag(v___x_2088_) == 0)
{
lean_object* v_a_2089_; lean_object* v_a_2090_; lean_object* v___x_2092_; uint8_t v_isShared_2093_; uint8_t v_isSharedCheck_2144_; 
v_a_2089_ = lean_ctor_get(v___x_2088_, 0);
v_a_2090_ = lean_ctor_get(v___x_2088_, 1);
v_isSharedCheck_2144_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2144_ == 0)
{
v___x_2092_ = v___x_2088_;
v_isShared_2093_ = v_isSharedCheck_2144_;
goto v_resetjp_2091_;
}
else
{
lean_inc(v_a_2090_);
lean_inc(v_a_2089_);
lean_dec(v___x_2088_);
v___x_2092_ = lean_box(0);
v_isShared_2093_ = v_isSharedCheck_2144_;
goto v_resetjp_2091_;
}
v_resetjp_2091_:
{
lean_object* v___x_2094_; lean_object* v___x_2095_; size_t v_sz_2096_; size_t v___x_2097_; lean_object* v_startPos_2098_; lean_object* v___x_2099_; lean_object* v_val_2101_; lean_object* v_a_2129_; lean_object* v___f_2131_; lean_object* v___x_2132_; 
v___x_2094_ = lean_box(0);
v___x_2095_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0___closed__0));
v_sz_2096_ = lean_array_size(v_a_2089_);
v___x_2097_ = ((size_t)0ULL);
v_startPos_2098_ = lean_array_get_size(v_a_2090_);
v___x_2099_ = lean_st_mk_ref(v_a_2090_);
lean_inc(v___x_2099_);
v___f_2131_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__0___boxed), 3, 1);
lean_closure_set(v___f_2131_, 0, v___x_2099_);
lean_inc(v_a_2063_);
lean_inc_ref(v_val_2062_);
v___x_2132_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__0(v_pkg_2064_, v_lakeCache_2065_, v_val_2062_, v_a_2063_, v___y_2066_, v___y_2067_, v___y_2068_, v_a_2089_, v_sz_2096_, v___x_2097_, v___x_2095_, v___f_2131_);
lean_dec_ref(v___f_2131_);
if (lean_obj_tag(v___x_2132_) == 0)
{
lean_object* v_a_2133_; lean_object* v_fst_2134_; 
v_a_2133_ = lean_ctor_get(v___x_2132_, 0);
lean_inc(v_a_2133_);
lean_dec_ref_known(v___x_2132_, 1);
v_fst_2134_ = lean_ctor_get(v_a_2133_, 0);
lean_inc(v_fst_2134_);
lean_dec(v_a_2133_);
if (lean_obj_tag(v_fst_2134_) == 0)
{
v_a_2129_ = v___x_2094_;
goto v___jp_2128_;
}
else
{
lean_object* v_val_2135_; 
v_val_2135_ = lean_ctor_get(v_fst_2134_, 0);
lean_inc(v_val_2135_);
lean_dec_ref_known(v_fst_2134_, 1);
v_a_2129_ = v_val_2135_;
goto v___jp_2128_;
}
}
else
{
lean_object* v_a_2136_; lean_object* v___x_2138_; uint8_t v_isShared_2139_; uint8_t v_isSharedCheck_2143_; 
v_a_2136_ = lean_ctor_get(v___x_2132_, 0);
v_isSharedCheck_2143_ = !lean_is_exclusive(v___x_2132_);
if (v_isSharedCheck_2143_ == 0)
{
v___x_2138_ = v___x_2132_;
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
else
{
lean_inc(v_a_2136_);
lean_dec(v___x_2132_);
v___x_2138_ = lean_box(0);
v_isShared_2139_ = v_isSharedCheck_2143_;
goto v_resetjp_2137_;
}
v_resetjp_2137_:
{
lean_object* v___x_2141_; 
if (v_isShared_2139_ == 0)
{
lean_ctor_set_tag(v___x_2138_, 0);
v___x_2141_ = v___x_2138_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2142_; 
v_reuseFailAlloc_2142_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2142_, 0, v_a_2136_);
v___x_2141_ = v_reuseFailAlloc_2142_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
v_val_2101_ = v___x_2141_;
goto v___jp_2100_;
}
}
}
v___jp_2100_:
{
lean_object* v___x_2102_; 
v___x_2102_ = lean_st_ref_get(v___x_2099_);
lean_dec(v___x_2099_);
if (lean_obj_tag(v_val_2101_) == 0)
{
lean_object* v___x_2104_; 
lean_dec_ref_known(v_val_2101_, 1);
lean_dec(v_a_2089_);
lean_dec(v_a_2063_);
lean_dec_ref(v_val_2062_);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 0, v___x_2102_);
v___x_2104_ = v___x_2085_;
goto v_reusejp_2103_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v___x_2102_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_trace_2082_);
lean_ctor_set(v_reuseFailAlloc_2108_, 2, v_buildTime_2083_);
lean_ctor_set_uint8(v_reuseFailAlloc_2108_, sizeof(void*)*3, v_action_2079_);
lean_ctor_set_uint8(v_reuseFailAlloc_2108_, sizeof(void*)*3 + 1, v_wantsRebuild_2080_);
lean_ctor_set_uint8(v_reuseFailAlloc_2108_, sizeof(void*)*3 + 2, v_canceled_2081_);
v___x_2104_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2103_;
}
v_reusejp_2103_:
{
lean_object* v___x_2106_; 
if (v_isShared_2093_ == 0)
{
lean_ctor_set_tag(v___x_2092_, 1);
lean_ctor_set(v___x_2092_, 1, v___x_2104_);
lean_ctor_set(v___x_2092_, 0, v_startPos_2098_);
v___x_2106_ = v___x_2092_;
goto v_reusejp_2105_;
}
else
{
lean_object* v_reuseFailAlloc_2107_; 
v_reuseFailAlloc_2107_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2107_, 0, v_startPos_2098_);
lean_ctor_set(v_reuseFailAlloc_2107_, 1, v___x_2104_);
v___x_2106_ = v_reuseFailAlloc_2107_;
goto v_reusejp_2105_;
}
v_reusejp_2105_:
{
return v___x_2106_;
}
}
}
else
{
lean_object* v_a_2109_; 
v_a_2109_ = lean_ctor_get(v_val_2101_, 0);
lean_inc(v_a_2109_);
lean_dec_ref_known(v_val_2101_, 1);
if (lean_obj_tag(v_a_2109_) == 1)
{
lean_object* v_val_2110_; lean_object* v___x_2112_; 
lean_dec(v_a_2089_);
lean_dec(v_a_2063_);
lean_dec_ref(v_val_2062_);
v_val_2110_ = lean_ctor_get(v_a_2109_, 0);
lean_inc(v_val_2110_);
lean_dec_ref_known(v_a_2109_, 1);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 0, v___x_2102_);
v___x_2112_ = v___x_2085_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2116_; 
v_reuseFailAlloc_2116_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2116_, 0, v___x_2102_);
lean_ctor_set(v_reuseFailAlloc_2116_, 1, v_trace_2082_);
lean_ctor_set(v_reuseFailAlloc_2116_, 2, v_buildTime_2083_);
lean_ctor_set_uint8(v_reuseFailAlloc_2116_, sizeof(void*)*3, v_action_2079_);
lean_ctor_set_uint8(v_reuseFailAlloc_2116_, sizeof(void*)*3 + 1, v_wantsRebuild_2080_);
lean_ctor_set_uint8(v_reuseFailAlloc_2116_, sizeof(void*)*3 + 2, v_canceled_2081_);
v___x_2112_ = v_reuseFailAlloc_2116_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2114_; 
if (v_isShared_2093_ == 0)
{
lean_ctor_set(v___x_2092_, 1, v___x_2112_);
lean_ctor_set(v___x_2092_, 0, v_val_2110_);
v___x_2114_ = v___x_2092_;
goto v_reusejp_2113_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_val_2110_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v___x_2112_);
v___x_2114_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2113_;
}
v_reusejp_2113_:
{
return v___x_2114_;
}
}
}
else
{
lean_object* v___x_2117_; uint8_t v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; lean_object* v___x_2123_; 
lean_dec(v_a_2109_);
lean_inc(v_maxRevs_2087_);
v___x_2117_ = l_Lake_Internal_noOutputs(v_val_2062_, v_a_2063_, v_maxRevs_2087_, v_a_2089_);
lean_dec(v_a_2089_);
lean_dec(v_a_2063_);
v___x_2118_ = 3;
v___x_2119_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2119_, 0, v___x_2117_);
lean_ctor_set_uint8(v___x_2119_, sizeof(void*)*1, v___x_2118_);
v___x_2120_ = lean_array_get_size(v___x_2102_);
v___x_2121_ = lean_array_push(v___x_2102_, v___x_2119_);
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 0, v___x_2121_);
v___x_2123_ = v___x_2085_;
goto v_reusejp_2122_;
}
else
{
lean_object* v_reuseFailAlloc_2127_; 
v_reuseFailAlloc_2127_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2127_, 0, v___x_2121_);
lean_ctor_set(v_reuseFailAlloc_2127_, 1, v_trace_2082_);
lean_ctor_set(v_reuseFailAlloc_2127_, 2, v_buildTime_2083_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3, v_action_2079_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 1, v_wantsRebuild_2080_);
lean_ctor_set_uint8(v_reuseFailAlloc_2127_, sizeof(void*)*3 + 2, v_canceled_2081_);
v___x_2123_ = v_reuseFailAlloc_2127_;
goto v_reusejp_2122_;
}
v_reusejp_2122_:
{
lean_object* v___x_2125_; 
if (v_isShared_2093_ == 0)
{
lean_ctor_set_tag(v___x_2092_, 1);
lean_ctor_set(v___x_2092_, 1, v___x_2123_);
lean_ctor_set(v___x_2092_, 0, v___x_2120_);
v___x_2125_ = v___x_2092_;
goto v_reusejp_2124_;
}
else
{
lean_object* v_reuseFailAlloc_2126_; 
v_reuseFailAlloc_2126_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2126_, 0, v___x_2120_);
lean_ctor_set(v_reuseFailAlloc_2126_, 1, v___x_2123_);
v___x_2125_ = v_reuseFailAlloc_2126_;
goto v_reusejp_2124_;
}
v_reusejp_2124_:
{
return v___x_2125_;
}
}
}
}
}
v___jp_2128_:
{
lean_object* v___x_2130_; 
v___x_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2130_, 0, v_a_2129_);
v_val_2101_ = v___x_2130_;
goto v___jp_2100_;
}
}
}
else
{
lean_object* v_a_2145_; lean_object* v_a_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2156_; 
lean_dec_ref(v_lakeCache_2065_);
lean_dec_ref(v_pkg_2064_);
lean_dec(v_a_2063_);
lean_dec_ref(v_val_2062_);
v_a_2145_ = lean_ctor_get(v___x_2088_, 0);
v_a_2146_ = lean_ctor_get(v___x_2088_, 1);
v_isSharedCheck_2156_ = !lean_is_exclusive(v___x_2088_);
if (v_isSharedCheck_2156_ == 0)
{
v___x_2148_ = v___x_2088_;
v_isShared_2149_ = v_isSharedCheck_2156_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_a_2146_);
lean_inc(v_a_2145_);
lean_dec(v___x_2088_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2156_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2151_; 
if (v_isShared_2086_ == 0)
{
lean_ctor_set(v___x_2085_, 0, v_a_2146_);
v___x_2151_ = v___x_2085_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2155_; 
v_reuseFailAlloc_2155_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2155_, 0, v_a_2146_);
lean_ctor_set(v_reuseFailAlloc_2155_, 1, v_trace_2082_);
lean_ctor_set(v_reuseFailAlloc_2155_, 2, v_buildTime_2083_);
lean_ctor_set_uint8(v_reuseFailAlloc_2155_, sizeof(void*)*3, v_action_2079_);
lean_ctor_set_uint8(v_reuseFailAlloc_2155_, sizeof(void*)*3 + 1, v_wantsRebuild_2080_);
lean_ctor_set_uint8(v_reuseFailAlloc_2155_, sizeof(void*)*3 + 2, v_canceled_2081_);
v___x_2151_ = v_reuseFailAlloc_2155_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
lean_object* v___x_2153_; 
if (v_isShared_2149_ == 0)
{
lean_ctor_set(v___x_2148_, 1, v___x_2151_);
v___x_2153_ = v___x_2148_;
goto v_reusejp_2152_;
}
else
{
lean_object* v_reuseFailAlloc_2154_; 
v_reuseFailAlloc_2154_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2154_, 0, v_a_2145_);
lean_ctor_set(v_reuseFailAlloc_2154_, 1, v___x_2151_);
v___x_2153_ = v_reuseFailAlloc_2154_;
goto v_reusejp_2152_;
}
v_reusejp_2152_:
{
return v___x_2153_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1___boxed(lean_object* v_dir_2158_, lean_object* v_val_2159_, lean_object* v_a_2160_, lean_object* v_pkg_2161_, lean_object* v_lakeCache_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v_____r_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_){
_start:
{
uint8_t v___y_121537__boxed_2174_; lean_object* v_res_2175_; 
v___y_121537__boxed_2174_ = lean_unbox(v___y_2165_);
v_res_2175_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(v_dir_2158_, v_val_2159_, v_a_2160_, v_pkg_2161_, v_lakeCache_2162_, v___y_2163_, v___y_2164_, v___y_121537__boxed_2174_, v_____r_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec_ref(v___y_2170_);
lean_dec(v___y_2169_);
lean_dec(v___y_2168_);
lean_dec_ref(v___y_2167_);
lean_dec_ref(v___y_2164_);
lean_dec_ref(v___y_2163_);
return v_res_2175_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(lean_object* v___x_2179_, lean_object* v_as_2180_, size_t v_sz_2181_, size_t v_i_2182_, lean_object* v_b_2183_){
_start:
{
uint8_t v___x_2184_; 
v___x_2184_ = lean_usize_dec_lt(v_i_2182_, v_sz_2181_);
if (v___x_2184_ == 0)
{
lean_inc_ref(v_b_2183_);
return v_b_2183_;
}
else
{
lean_object* v_a_2185_; lean_object* v_cacheServices_2186_; lean_object* v___x_2187_; lean_object* v___x_2188_; 
v_a_2185_ = lean_array_uget_borrowed(v_as_2180_, v_i_2182_);
v_cacheServices_2186_ = lean_ctor_get(v_a_2185_, 18);
v___x_2187_ = lean_box(0);
v___x_2188_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_cacheServices_2186_, v___x_2179_);
if (lean_obj_tag(v___x_2188_) == 1)
{
lean_object* v___x_2189_; lean_object* v___x_2190_; 
v___x_2189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2189_, 0, v___x_2188_);
v___x_2190_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2190_, 0, v___x_2189_);
lean_ctor_set(v___x_2190_, 1, v___x_2187_);
return v___x_2190_;
}
else
{
lean_object* v___x_2191_; size_t v___x_2192_; size_t v___x_2193_; 
lean_dec(v___x_2188_);
v___x_2191_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0));
v___x_2192_ = ((size_t)1ULL);
v___x_2193_ = lean_usize_add(v_i_2182_, v___x_2192_);
v_i_2182_ = v___x_2193_;
v_b_2183_ = v___x_2191_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___boxed(lean_object* v___x_2195_, lean_object* v_as_2196_, lean_object* v_sz_2197_, lean_object* v_i_2198_, lean_object* v_b_2199_){
_start:
{
size_t v_sz_boxed_2200_; size_t v_i_boxed_2201_; lean_object* v_res_2202_; 
v_sz_boxed_2200_ = lean_unbox_usize(v_sz_2197_);
lean_dec(v_sz_2197_);
v_i_boxed_2201_ = lean_unbox_usize(v_i_2198_);
lean_dec(v_i_2198_);
v_res_2202_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(v___x_2195_, v_as_2196_, v_sz_boxed_2200_, v_i_boxed_2201_, v_b_2199_);
lean_dec_ref(v_b_2199_);
lean_dec_ref(v_as_2196_);
lean_dec(v___x_2195_);
return v_res_2202_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(lean_object* v_pkg_2212_, lean_object* v_a_2213_, lean_object* v_a_2214_, lean_object* v_a_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_){
_start:
{
lean_object* v___y_2221_; uint8_t v___y_2222_; lean_object* v___y_2223_; lean_object* v___y_2224_; lean_object* v___y_2225_; lean_object* v_baseName_2274_; lean_object* v_dir_2275_; lean_object* v_config_2276_; lean_object* v_scope_2277_; lean_object* v___y_2279_; lean_object* v___y_2280_; uint8_t v___y_2281_; lean_object* v___y_2282_; uint8_t v___y_2283_; uint8_t v___y_2284_; lean_object* v___y_2285_; uint8_t v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v_downloadCacheService_x3f_2298_; 
v_baseName_2274_ = lean_ctor_get(v_pkg_2212_, 1);
v_dir_2275_ = lean_ctor_get(v_pkg_2212_, 4);
v_config_2276_ = lean_ctor_get(v_pkg_2212_, 6);
v_scope_2277_ = lean_ctor_get(v_pkg_2212_, 10);
v_downloadCacheService_x3f_2298_ = lean_ctor_get(v_config_2276_, 12);
if (lean_obj_tag(v_downloadCacheService_x3f_2298_) == 0)
{
lean_object* v_log_2299_; uint8_t v_action_2300_; uint8_t v_wantsRebuild_2301_; uint8_t v_canceled_2302_; lean_object* v_trace_2303_; lean_object* v_buildTime_2304_; lean_object* v___x_2306_; uint8_t v_isShared_2307_; uint8_t v_isSharedCheck_2315_; 
lean_dec_ref(v_a_2213_);
lean_dec_ref(v_pkg_2212_);
v_log_2299_ = lean_ctor_get(v_a_2218_, 0);
v_action_2300_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*3);
v_wantsRebuild_2301_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*3 + 1);
v_canceled_2302_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*3 + 2);
v_trace_2303_ = lean_ctor_get(v_a_2218_, 1);
v_buildTime_2304_ = lean_ctor_get(v_a_2218_, 2);
v_isSharedCheck_2315_ = !lean_is_exclusive(v_a_2218_);
if (v_isSharedCheck_2315_ == 0)
{
v___x_2306_ = v_a_2218_;
v_isShared_2307_ = v_isSharedCheck_2315_;
goto v_resetjp_2305_;
}
else
{
lean_inc(v_buildTime_2304_);
lean_inc(v_trace_2303_);
lean_inc(v_log_2299_);
lean_dec(v_a_2218_);
v___x_2306_ = lean_box(0);
v_isShared_2307_ = v_isSharedCheck_2315_;
goto v_resetjp_2305_;
}
v_resetjp_2305_:
{
lean_object* v___x_2308_; lean_object* v___x_2309_; lean_object* v___x_2310_; lean_object* v___x_2312_; 
v___x_2308_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__1));
v___x_2309_ = lean_array_get_size(v_log_2299_);
v___x_2310_ = lean_array_push(v_log_2299_, v___x_2308_);
if (v_isShared_2307_ == 0)
{
lean_ctor_set(v___x_2306_, 0, v___x_2310_);
v___x_2312_ = v___x_2306_;
goto v_reusejp_2311_;
}
else
{
lean_object* v_reuseFailAlloc_2314_; 
v_reuseFailAlloc_2314_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2314_, 0, v___x_2310_);
lean_ctor_set(v_reuseFailAlloc_2314_, 1, v_trace_2303_);
lean_ctor_set(v_reuseFailAlloc_2314_, 2, v_buildTime_2304_);
lean_ctor_set_uint8(v_reuseFailAlloc_2314_, sizeof(void*)*3, v_action_2300_);
lean_ctor_set_uint8(v_reuseFailAlloc_2314_, sizeof(void*)*3 + 1, v_wantsRebuild_2301_);
lean_ctor_set_uint8(v_reuseFailAlloc_2314_, sizeof(void*)*3 + 2, v_canceled_2302_);
v___x_2312_ = v_reuseFailAlloc_2314_;
goto v_reusejp_2311_;
}
v_reusejp_2311_:
{
lean_object* v___x_2313_; 
v___x_2313_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2313_, 0, v___x_2309_);
lean_ctor_set(v___x_2313_, 1, v___x_2312_);
return v___x_2313_;
}
}
}
else
{
lean_object* v_toLeanConfig_2316_; uint8_t v_bootstrap_2317_; uint8_t v_fixedToolchain_2318_; lean_object* v_val_2319_; lean_object* v_log_2320_; uint8_t v_action_2321_; uint8_t v_wantsRebuild_2322_; uint8_t v_canceled_2323_; lean_object* v_trace_2324_; lean_object* v_buildTime_2325_; lean_object* v_toContext_2337_; lean_object* v_lakeEnv_2338_; lean_object* v_lakeConfig_2339_; lean_object* v_lakeCache_2340_; lean_object* v_packages_2341_; uint8_t v___y_2343_; lean_object* v___y_2344_; lean_object* v___y_2345_; lean_object* v___y_2346_; lean_object* v___y_2347_; uint8_t v___y_2348_; lean_object* v___y_2349_; lean_object* v_a_2350_; lean_object* v_a_2351_; uint8_t v___y_2364_; uint8_t v___y_2365_; lean_object* v___y_2366_; lean_object* v___y_2367_; lean_object* v___y_2368_; lean_object* v___y_2369_; lean_object* v___y_2370_; lean_object* v___y_2371_; uint8_t v___y_2387_; lean_object* v___y_2388_; lean_object* v___y_2389_; uint8_t v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2398_; lean_object* v___y_2399_; uint8_t v___y_2400_; lean_object* v_val_2407_; lean_object* v_cacheServices_2428_; lean_object* v___x_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v_toLeanConfig_2316_ = lean_ctor_get(v_config_2276_, 1);
v_bootstrap_2317_ = lean_ctor_get_uint8(v_config_2276_, sizeof(void*)*29);
v_fixedToolchain_2318_ = lean_ctor_get_uint8(v_config_2276_, sizeof(void*)*29 + 6);
v_val_2319_ = lean_ctor_get(v_downloadCacheService_x3f_2298_, 0);
v_log_2320_ = lean_ctor_get(v_a_2218_, 0);
lean_inc_ref(v_log_2320_);
v_action_2321_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*3);
v_wantsRebuild_2322_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*3 + 1);
v_canceled_2323_ = lean_ctor_get_uint8(v_a_2218_, sizeof(void*)*3 + 2);
v_trace_2324_ = lean_ctor_get(v_a_2218_, 1);
lean_inc_ref(v_trace_2324_);
v_buildTime_2325_ = lean_ctor_get(v_a_2218_, 2);
lean_inc(v_buildTime_2325_);
v_toContext_2337_ = lean_ctor_get(v_a_2217_, 1);
v_lakeEnv_2338_ = lean_ctor_get(v_toContext_2337_, 0);
v_lakeConfig_2339_ = lean_ctor_get(v_toContext_2337_, 1);
v_lakeCache_2340_ = lean_ctor_get(v_toContext_2337_, 2);
v_packages_2341_ = lean_ctor_get(v_toContext_2337_, 4);
v_cacheServices_2428_ = lean_ctor_get(v_lakeConfig_2339_, 3);
v___x_2429_ = lean_box(0);
lean_inc(v_val_2319_);
v___x_2430_ = l_Lean_Name_str___override(v___x_2429_, v_val_2319_);
v___x_2431_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_cacheServices_2428_, v___x_2430_);
if (lean_obj_tag(v___x_2431_) == 0)
{
lean_object* v___x_2432_; size_t v_sz_2433_; size_t v___x_2434_; lean_object* v___x_2435_; lean_object* v_fst_2436_; 
v___x_2432_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2___closed__0));
v_sz_2433_ = lean_array_size(v_packages_2341_);
v___x_2434_ = ((size_t)0ULL);
v___x_2435_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__2(v___x_2430_, v_packages_2341_, v_sz_2433_, v___x_2434_, v___x_2432_);
lean_dec(v___x_2430_);
v_fst_2436_ = lean_ctor_get(v___x_2435_, 0);
lean_inc(v_fst_2436_);
lean_dec_ref(v___x_2435_);
if (lean_obj_tag(v_fst_2436_) == 0)
{
lean_inc(v_val_2319_);
lean_dec_ref(v_a_2218_);
lean_dec_ref(v_a_2213_);
lean_dec_ref(v_pkg_2212_);
goto v___jp_2326_;
}
else
{
lean_object* v_val_2437_; 
v_val_2437_ = lean_ctor_get(v_fst_2436_, 0);
lean_inc(v_val_2437_);
lean_dec_ref_known(v_fst_2436_, 1);
if (lean_obj_tag(v_val_2437_) == 1)
{
lean_object* v_val_2438_; 
v_val_2438_ = lean_ctor_get(v_val_2437_, 0);
lean_inc(v_val_2438_);
lean_dec_ref_known(v_val_2437_, 1);
v_val_2407_ = v_val_2438_;
goto v___jp_2406_;
}
else
{
lean_inc(v_val_2319_);
lean_dec(v_val_2437_);
lean_dec_ref(v_a_2218_);
lean_dec_ref(v_a_2213_);
lean_dec_ref(v_pkg_2212_);
goto v___jp_2326_;
}
}
}
else
{
lean_object* v_val_2439_; 
lean_dec(v___x_2430_);
v_val_2439_ = lean_ctor_get(v___x_2431_, 0);
lean_inc(v_val_2439_);
lean_dec_ref_known(v___x_2431_, 1);
v_val_2407_ = v_val_2439_;
goto v___jp_2406_;
}
v___jp_2326_:
{
lean_object* v___x_2327_; lean_object* v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; uint8_t v___x_2331_; lean_object* v___x_2332_; lean_object* v___x_2333_; lean_object* v___x_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v___x_2327_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__2));
v___x_2328_ = lean_string_append(v___x_2327_, v_val_2319_);
lean_dec(v_val_2319_);
v___x_2329_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__3));
v___x_2330_ = lean_string_append(v___x_2328_, v___x_2329_);
v___x_2331_ = 3;
v___x_2332_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2332_, 0, v___x_2330_);
lean_ctor_set_uint8(v___x_2332_, sizeof(void*)*1, v___x_2331_);
v___x_2333_ = lean_array_get_size(v_log_2320_);
v___x_2334_ = lean_array_push(v_log_2320_, v___x_2332_);
v___x_2335_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2335_, 0, v___x_2334_);
lean_ctor_set(v___x_2335_, 1, v_trace_2324_);
lean_ctor_set(v___x_2335_, 2, v_buildTime_2325_);
lean_ctor_set_uint8(v___x_2335_, sizeof(void*)*3, v_action_2321_);
lean_ctor_set_uint8(v___x_2335_, sizeof(void*)*3 + 1, v_wantsRebuild_2322_);
lean_ctor_set_uint8(v___x_2335_, sizeof(void*)*3 + 2, v_canceled_2323_);
v___x_2336_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2336_, 0, v___x_2333_);
lean_ctor_set(v___x_2336_, 1, v___x_2335_);
return v___x_2336_;
}
v___jp_2342_:
{
lean_object* v_log_2352_; uint8_t v_action_2353_; uint8_t v_wantsRebuild_2354_; uint8_t v_canceled_2355_; lean_object* v_trace_2356_; lean_object* v_buildTime_2357_; lean_object* v___x_2358_; lean_object* v___f_2359_; uint8_t v___x_2360_; 
v_log_2352_ = lean_ctor_get(v_a_2351_, 0);
v_action_2353_ = lean_ctor_get_uint8(v_a_2351_, sizeof(void*)*3);
v_wantsRebuild_2354_ = lean_ctor_get_uint8(v_a_2351_, sizeof(void*)*3 + 1);
v_canceled_2355_ = lean_ctor_get_uint8(v_a_2351_, sizeof(void*)*3 + 2);
v_trace_2356_ = lean_ctor_get(v_a_2351_, 1);
v_buildTime_2357_ = lean_ctor_get(v_a_2351_, 2);
v___x_2358_ = lean_box(v___y_2343_);
lean_inc_ref(v___y_2345_);
lean_inc_ref(v___y_2344_);
lean_inc_ref(v_lakeCache_2340_);
lean_inc_ref(v_pkg_2212_);
lean_inc(v_a_2350_);
lean_inc_ref(v___y_2346_);
lean_inc_ref_n(v_dir_2275_, 2);
v___f_2359_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1___boxed), 16, 8);
lean_closure_set(v___f_2359_, 0, v_dir_2275_);
lean_closure_set(v___f_2359_, 1, v___y_2346_);
lean_closure_set(v___f_2359_, 2, v_a_2350_);
lean_closure_set(v___f_2359_, 3, v_pkg_2212_);
lean_closure_set(v___f_2359_, 4, v_lakeCache_2340_);
lean_closure_set(v___f_2359_, 5, v___y_2344_);
lean_closure_set(v___f_2359_, 6, v___y_2345_);
lean_closure_set(v___f_2359_, 7, v___x_2358_);
v___x_2360_ = l_Lake_GitRepo_hasNoDiff(v_dir_2275_);
if (v___x_2360_ == 0)
{
lean_inc(v_buildTime_2357_);
lean_inc_ref(v_trace_2356_);
lean_inc_ref(v_log_2352_);
lean_dec_ref(v_a_2351_);
lean_dec_ref(v___y_2346_);
lean_dec_ref(v___y_2345_);
v___y_2279_ = v___y_2347_;
v___y_2280_ = v_trace_2356_;
v___y_2281_ = v_wantsRebuild_2354_;
v___y_2282_ = v_a_2350_;
v___y_2283_ = v___y_2348_;
v___y_2284_ = v_action_2353_;
v___y_2285_ = v_log_2352_;
v___y_2286_ = v_canceled_2355_;
v___y_2287_ = v___f_2359_;
v___y_2288_ = v_buildTime_2357_;
v___y_2289_ = v___y_2349_;
goto v___jp_2278_;
}
else
{
if (v___y_2348_ == 0)
{
lean_object* v___x_2361_; lean_object* v___x_2362_; 
lean_dec_ref(v___f_2359_);
v___x_2361_ = lean_box(0);
lean_inc_ref(v_lakeCache_2340_);
lean_inc_ref(v_pkg_2212_);
lean_inc(v_a_2350_);
lean_inc_ref(v_dir_2275_);
v___x_2362_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___lam__1(v_dir_2275_, v___y_2346_, v_a_2350_, v_pkg_2212_, v_lakeCache_2340_, v___y_2344_, v___y_2345_, v___y_2343_, v___x_2361_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v_a_2351_);
lean_dec_ref(v_a_2213_);
lean_dec_ref(v___y_2345_);
v___y_2221_ = v___y_2347_;
v___y_2222_ = v___y_2348_;
v___y_2223_ = v_a_2350_;
v___y_2224_ = v___y_2349_;
v___y_2225_ = v___x_2362_;
goto v___jp_2220_;
}
else
{
lean_inc(v_buildTime_2357_);
lean_inc_ref(v_trace_2356_);
lean_inc_ref(v_log_2352_);
lean_dec_ref(v_a_2351_);
lean_dec_ref(v___y_2346_);
lean_dec_ref(v___y_2345_);
v___y_2279_ = v___y_2347_;
v___y_2280_ = v_trace_2356_;
v___y_2281_ = v_wantsRebuild_2354_;
v___y_2282_ = v_a_2350_;
v___y_2283_ = v___y_2348_;
v___y_2284_ = v_action_2353_;
v___y_2285_ = v_log_2352_;
v___y_2286_ = v_canceled_2355_;
v___y_2287_ = v___f_2359_;
v___y_2288_ = v_buildTime_2357_;
v___y_2289_ = v___y_2349_;
goto v___jp_2278_;
}
}
}
v___jp_2363_:
{
uint8_t v_isReservoir_2372_; 
v_isReservoir_2372_ = lean_ctor_get_uint8(v___y_2367_, sizeof(void*)*5 + 1);
if (v_isReservoir_2372_ == 0)
{
lean_object* v___x_2373_; 
lean_dec(v_buildTime_2325_);
lean_dec_ref(v_trace_2324_);
lean_dec_ref(v_log_2320_);
v___x_2373_ = lean_box(0);
v___y_2343_ = v___y_2364_;
v___y_2344_ = v___y_2366_;
v___y_2345_ = v___y_2371_;
v___y_2346_ = v___y_2369_;
v___y_2347_ = v___y_2368_;
v___y_2348_ = v___y_2365_;
v___y_2349_ = v___y_2367_;
v_a_2350_ = v___x_2373_;
v_a_2351_ = v___y_2370_;
goto v___jp_2342_;
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; uint8_t v___x_2376_; 
v___x_2374_ = lean_string_utf8_byte_size(v_scope_2277_);
v___x_2375_ = lean_unsigned_to_nat(0u);
v___x_2376_ = lean_nat_dec_eq(v___x_2374_, v___x_2375_);
if (v___x_2376_ == 0)
{
lean_object* v___x_2377_; 
lean_dec(v_buildTime_2325_);
lean_dec_ref(v_trace_2324_);
lean_dec_ref(v_log_2320_);
lean_inc_ref(v_pkg_2212_);
v___x_2377_ = l___private_Lake_Config_Package_0__Lake_Package_reservoirScope(v_pkg_2212_);
v___y_2343_ = v___y_2364_;
v___y_2344_ = v___y_2366_;
v___y_2345_ = v___y_2371_;
v___y_2346_ = v___y_2369_;
v___y_2347_ = v___y_2368_;
v___y_2348_ = v___y_2365_;
v___y_2349_ = v___y_2367_;
v_a_2350_ = v___x_2377_;
v_a_2351_ = v___y_2370_;
goto v___jp_2342_;
}
else
{
lean_object* v___x_2378_; lean_object* v___x_2379_; uint8_t v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
lean_inc(v_baseName_2274_);
lean_dec_ref(v___y_2371_);
lean_dec_ref(v___y_2370_);
lean_dec_ref(v___y_2369_);
lean_dec_ref(v___y_2368_);
lean_dec_ref(v___y_2367_);
lean_dec_ref(v_a_2213_);
lean_dec_ref(v_pkg_2212_);
v___x_2378_ = l_Lean_Name_toString(v_baseName_2274_, v___y_2365_);
v___x_2379_ = l_Lake_Internal_packageNotReservoir(v___x_2378_);
v___x_2380_ = 3;
v___x_2381_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2381_, 0, v___x_2379_);
lean_ctor_set_uint8(v___x_2381_, sizeof(void*)*1, v___x_2380_);
v___x_2382_ = lean_array_get_size(v_log_2320_);
v___x_2383_ = lean_array_push(v_log_2320_, v___x_2381_);
v___x_2384_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
lean_ctor_set(v___x_2384_, 1, v_trace_2324_);
lean_ctor_set(v___x_2384_, 2, v_buildTime_2325_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3, v_action_2321_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 1, v_wantsRebuild_2322_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*3 + 2, v_canceled_2323_);
v___x_2385_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2385_, 0, v___x_2382_);
lean_ctor_set(v___x_2385_, 1, v___x_2384_);
return v___x_2385_;
}
}
}
v___jp_2386_:
{
if (v_fixedToolchain_2318_ == 0)
{
if (v_bootstrap_2317_ == 0)
{
lean_object* v_toolchain_2394_; 
v_toolchain_2394_ = lean_ctor_get(v___y_2391_, 19);
lean_inc_ref(v_toolchain_2394_);
lean_dec_ref(v___y_2391_);
v___y_2364_ = v___y_2387_;
v___y_2365_ = v___y_2390_;
v___y_2366_ = v___y_2393_;
v___y_2367_ = v___y_2392_;
v___y_2368_ = v___y_2389_;
v___y_2369_ = v___y_2388_;
v___y_2370_ = v_a_2218_;
v___y_2371_ = v_toolchain_2394_;
goto v___jp_2363_;
}
else
{
lean_object* v___x_2395_; 
lean_dec_ref(v___y_2391_);
v___x_2395_ = l_Lake_CacheToolchain_none;
v___y_2364_ = v___y_2387_;
v___y_2365_ = v___y_2390_;
v___y_2366_ = v___y_2393_;
v___y_2367_ = v___y_2392_;
v___y_2368_ = v___y_2389_;
v___y_2369_ = v___y_2388_;
v___y_2370_ = v_a_2218_;
v___y_2371_ = v___x_2395_;
goto v___jp_2363_;
}
}
else
{
lean_object* v___x_2396_; 
lean_dec_ref(v___y_2391_);
v___x_2396_ = l_Lake_CacheToolchain_none;
v___y_2364_ = v___y_2387_;
v___y_2365_ = v___y_2390_;
v___y_2366_ = v___y_2393_;
v___y_2367_ = v___y_2392_;
v___y_2368_ = v___y_2389_;
v___y_2369_ = v___y_2388_;
v___y_2370_ = v_a_2218_;
v___y_2371_ = v___x_2396_;
goto v___jp_2363_;
}
}
v___jp_2397_:
{
lean_object* v_platformIndependent_2401_; lean_object* v___x_2402_; uint8_t v___x_2403_; 
v_platformIndependent_2401_ = lean_ctor_get(v_toLeanConfig_2316_, 10);
v___x_2402_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___closed__4));
v___x_2403_ = l_instBEqOption_beq___at___00__private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache_spec__1(v_platformIndependent_2401_, v___x_2402_);
if (v___x_2403_ == 0)
{
lean_object* v___x_2404_; 
v___x_2404_ = l_Lake_CachePlatform_system;
lean_inc_ref(v_lakeEnv_2338_);
lean_inc_ref(v_lakeCache_2340_);
v___y_2387_ = v___y_2400_;
v___y_2388_ = v___y_2398_;
v___y_2389_ = v_lakeCache_2340_;
v___y_2390_ = v___y_2400_;
v___y_2391_ = v_lakeEnv_2338_;
v___y_2392_ = v___y_2399_;
v___y_2393_ = v___x_2404_;
goto v___jp_2386_;
}
else
{
lean_object* v___x_2405_; 
v___x_2405_ = l_Lake_CachePlatform_none;
lean_inc_ref(v_lakeEnv_2338_);
lean_inc_ref(v_lakeCache_2340_);
v___y_2387_ = v___y_2400_;
v___y_2388_ = v___y_2398_;
v___y_2389_ = v_lakeCache_2340_;
v___y_2390_ = v___y_2400_;
v___y_2391_ = v_lakeEnv_2338_;
v___y_2392_ = v___y_2399_;
v___y_2393_ = v___x_2405_;
goto v___jp_2386_;
}
}
v___jp_2406_:
{
uint8_t v_hasPackageScopes_2408_; 
v_hasPackageScopes_2408_ = lean_ctor_get_uint8(v_val_2407_, sizeof(void*)*5);
if (v_hasPackageScopes_2408_ == 0)
{
lean_inc_ref(v_val_2407_);
v___y_2398_ = v_val_2407_;
v___y_2399_ = v_val_2407_;
v___y_2400_ = v_hasPackageScopes_2408_;
goto v___jp_2397_;
}
else
{
uint8_t v_isReservoir_2409_; 
v_isReservoir_2409_ = lean_ctor_get_uint8(v_val_2407_, sizeof(void*)*5 + 1);
if (v_isReservoir_2409_ == 0)
{
lean_object* v___x_2411_; uint8_t v_isShared_2412_; uint8_t v_isSharedCheck_2423_; 
lean_inc(v_val_2319_);
lean_inc(v_baseName_2274_);
lean_dec_ref(v_val_2407_);
lean_dec_ref(v_a_2213_);
lean_dec_ref(v_pkg_2212_);
v_isSharedCheck_2423_ = !lean_is_exclusive(v_a_2218_);
if (v_isSharedCheck_2423_ == 0)
{
lean_object* v_unused_2424_; lean_object* v_unused_2425_; lean_object* v_unused_2426_; 
v_unused_2424_ = lean_ctor_get(v_a_2218_, 2);
lean_dec(v_unused_2424_);
v_unused_2425_ = lean_ctor_get(v_a_2218_, 1);
lean_dec(v_unused_2425_);
v_unused_2426_ = lean_ctor_get(v_a_2218_, 0);
lean_dec(v_unused_2426_);
v___x_2411_ = v_a_2218_;
v_isShared_2412_ = v_isSharedCheck_2423_;
goto v_resetjp_2410_;
}
else
{
lean_dec(v_a_2218_);
v___x_2411_ = lean_box(0);
v_isShared_2412_ = v_isSharedCheck_2423_;
goto v_resetjp_2410_;
}
v_resetjp_2410_:
{
lean_object* v___x_2413_; lean_object* v___x_2414_; uint8_t v___x_2415_; lean_object* v___x_2416_; lean_object* v___x_2417_; lean_object* v___x_2418_; lean_object* v___x_2420_; 
v___x_2413_ = l_Lean_Name_toString(v_baseName_2274_, v_isReservoir_2409_);
v___x_2414_ = l_Lake_Internal_packageServiceRequiresScope(v___x_2413_, v_val_2319_);
lean_dec(v_val_2319_);
v___x_2415_ = 3;
v___x_2416_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2416_, 0, v___x_2414_);
lean_ctor_set_uint8(v___x_2416_, sizeof(void*)*1, v___x_2415_);
v___x_2417_ = lean_array_get_size(v_log_2320_);
v___x_2418_ = lean_array_push(v_log_2320_, v___x_2416_);
if (v_isShared_2412_ == 0)
{
lean_ctor_set(v___x_2411_, 0, v___x_2418_);
v___x_2420_ = v___x_2411_;
goto v_reusejp_2419_;
}
else
{
lean_object* v_reuseFailAlloc_2422_; 
v_reuseFailAlloc_2422_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2422_, 0, v___x_2418_);
lean_ctor_set(v_reuseFailAlloc_2422_, 1, v_trace_2324_);
lean_ctor_set(v_reuseFailAlloc_2422_, 2, v_buildTime_2325_);
lean_ctor_set_uint8(v_reuseFailAlloc_2422_, sizeof(void*)*3, v_action_2321_);
lean_ctor_set_uint8(v_reuseFailAlloc_2422_, sizeof(void*)*3 + 1, v_wantsRebuild_2322_);
lean_ctor_set_uint8(v_reuseFailAlloc_2422_, sizeof(void*)*3 + 2, v_canceled_2323_);
v___x_2420_ = v_reuseFailAlloc_2422_;
goto v_reusejp_2419_;
}
v_reusejp_2419_:
{
lean_object* v___x_2421_; 
v___x_2421_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2421_, 0, v___x_2417_);
lean_ctor_set(v___x_2421_, 1, v___x_2420_);
return v___x_2421_;
}
}
}
else
{
uint8_t v___x_2427_; 
v___x_2427_ = 0;
lean_inc_ref(v_val_2407_);
v___y_2398_ = v_val_2407_;
v___y_2399_ = v_val_2407_;
v___y_2400_ = v___x_2427_;
goto v___jp_2397_;
}
}
}
}
v___jp_2220_:
{
if (lean_obj_tag(v___y_2225_) == 0)
{
lean_object* v_a_2226_; lean_object* v_a_2227_; lean_object* v___x_2229_; uint8_t v_isShared_2230_; uint8_t v_isSharedCheck_2264_; 
v_a_2226_ = lean_ctor_get(v___y_2225_, 1);
v_a_2227_ = lean_ctor_get(v___y_2225_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v___y_2225_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2229_ = v___y_2225_;
v_isShared_2230_ = v_isSharedCheck_2264_;
goto v_resetjp_2228_;
}
else
{
lean_inc(v_a_2226_);
lean_inc(v_a_2227_);
lean_dec(v___y_2225_);
v___x_2229_ = lean_box(0);
v_isShared_2230_ = v_isSharedCheck_2264_;
goto v_resetjp_2228_;
}
v_resetjp_2228_:
{
lean_object* v_name_x3f_2231_; lean_object* v_log_2232_; uint8_t v_action_2233_; uint8_t v_wantsRebuild_2234_; uint8_t v_canceled_2235_; lean_object* v_trace_2236_; lean_object* v_buildTime_2237_; lean_object* v___x_2238_; lean_object* v___x_2239_; lean_object* v___x_2240_; 
v_name_x3f_2231_ = lean_ctor_get(v___y_2224_, 0);
lean_inc(v_name_x3f_2231_);
lean_dec_ref(v___y_2224_);
v_log_2232_ = lean_ctor_get(v_a_2226_, 0);
v_action_2233_ = lean_ctor_get_uint8(v_a_2226_, sizeof(void*)*3);
v_wantsRebuild_2234_ = lean_ctor_get_uint8(v_a_2226_, sizeof(void*)*3 + 1);
v_canceled_2235_ = lean_ctor_get_uint8(v_a_2226_, sizeof(void*)*3 + 2);
v_trace_2236_ = lean_ctor_get(v_a_2226_, 1);
v_buildTime_2237_ = lean_ctor_get(v_a_2226_, 2);
v___x_2238_ = l_Lake_Package_cacheScope(v_pkg_2212_);
v___x_2239_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2239_, 0, v___y_2223_);
v___x_2240_ = l_Lake_Cache_writeMap(v___y_2221_, v___x_2238_, v_a_2227_, v_name_x3f_2231_, v___x_2239_, v___y_2222_);
lean_dec(v_a_2227_);
if (lean_obj_tag(v___x_2240_) == 0)
{
lean_object* v_a_2241_; lean_object* v___x_2243_; 
v_a_2241_ = lean_ctor_get(v___x_2240_, 0);
lean_inc(v_a_2241_);
lean_dec_ref_known(v___x_2240_, 1);
if (v_isShared_2230_ == 0)
{
lean_ctor_set(v___x_2229_, 0, v_a_2241_);
v___x_2243_ = v___x_2229_;
goto v_reusejp_2242_;
}
else
{
lean_object* v_reuseFailAlloc_2244_; 
v_reuseFailAlloc_2244_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2244_, 0, v_a_2241_);
lean_ctor_set(v_reuseFailAlloc_2244_, 1, v_a_2226_);
v___x_2243_ = v_reuseFailAlloc_2244_;
goto v_reusejp_2242_;
}
v_reusejp_2242_:
{
return v___x_2243_;
}
}
else
{
lean_object* v___x_2246_; uint8_t v_isShared_2247_; uint8_t v_isSharedCheck_2260_; 
lean_inc(v_buildTime_2237_);
lean_inc_ref(v_trace_2236_);
lean_inc_ref(v_log_2232_);
v_isSharedCheck_2260_ = !lean_is_exclusive(v_a_2226_);
if (v_isSharedCheck_2260_ == 0)
{
lean_object* v_unused_2261_; lean_object* v_unused_2262_; lean_object* v_unused_2263_; 
v_unused_2261_ = lean_ctor_get(v_a_2226_, 2);
lean_dec(v_unused_2261_);
v_unused_2262_ = lean_ctor_get(v_a_2226_, 1);
lean_dec(v_unused_2262_);
v_unused_2263_ = lean_ctor_get(v_a_2226_, 0);
lean_dec(v_unused_2263_);
v___x_2246_ = v_a_2226_;
v_isShared_2247_ = v_isSharedCheck_2260_;
goto v_resetjp_2245_;
}
else
{
lean_dec(v_a_2226_);
v___x_2246_ = lean_box(0);
v_isShared_2247_ = v_isSharedCheck_2260_;
goto v_resetjp_2245_;
}
v_resetjp_2245_:
{
lean_object* v_a_2248_; lean_object* v___x_2249_; uint8_t v___x_2250_; lean_object* v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2253_; lean_object* v___x_2255_; 
v_a_2248_ = lean_ctor_get(v___x_2240_, 0);
lean_inc(v_a_2248_);
lean_dec_ref_known(v___x_2240_, 1);
v___x_2249_ = lean_io_error_to_string(v_a_2248_);
v___x_2250_ = 3;
v___x_2251_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2251_, 0, v___x_2249_);
lean_ctor_set_uint8(v___x_2251_, sizeof(void*)*1, v___x_2250_);
v___x_2252_ = lean_array_get_size(v_log_2232_);
v___x_2253_ = lean_array_push(v_log_2232_, v___x_2251_);
if (v_isShared_2247_ == 0)
{
lean_ctor_set(v___x_2246_, 0, v___x_2253_);
v___x_2255_ = v___x_2246_;
goto v_reusejp_2254_;
}
else
{
lean_object* v_reuseFailAlloc_2259_; 
v_reuseFailAlloc_2259_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2259_, 0, v___x_2253_);
lean_ctor_set(v_reuseFailAlloc_2259_, 1, v_trace_2236_);
lean_ctor_set(v_reuseFailAlloc_2259_, 2, v_buildTime_2237_);
lean_ctor_set_uint8(v_reuseFailAlloc_2259_, sizeof(void*)*3, v_action_2233_);
lean_ctor_set_uint8(v_reuseFailAlloc_2259_, sizeof(void*)*3 + 1, v_wantsRebuild_2234_);
lean_ctor_set_uint8(v_reuseFailAlloc_2259_, sizeof(void*)*3 + 2, v_canceled_2235_);
v___x_2255_ = v_reuseFailAlloc_2259_;
goto v_reusejp_2254_;
}
v_reusejp_2254_:
{
lean_object* v___x_2257_; 
if (v_isShared_2230_ == 0)
{
lean_ctor_set_tag(v___x_2229_, 1);
lean_ctor_set(v___x_2229_, 1, v___x_2255_);
lean_ctor_set(v___x_2229_, 0, v___x_2252_);
v___x_2257_ = v___x_2229_;
goto v_reusejp_2256_;
}
else
{
lean_object* v_reuseFailAlloc_2258_; 
v_reuseFailAlloc_2258_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2258_, 0, v___x_2252_);
lean_ctor_set(v_reuseFailAlloc_2258_, 1, v___x_2255_);
v___x_2257_ = v_reuseFailAlloc_2258_;
goto v_reusejp_2256_;
}
v_reusejp_2256_:
{
return v___x_2257_;
}
}
}
}
}
}
else
{
lean_object* v_a_2265_; lean_object* v_a_2266_; lean_object* v___x_2268_; uint8_t v_isShared_2269_; uint8_t v_isSharedCheck_2273_; 
lean_dec_ref(v___y_2224_);
lean_dec(v___y_2223_);
lean_dec_ref(v___y_2221_);
lean_dec_ref(v_pkg_2212_);
v_a_2265_ = lean_ctor_get(v___y_2225_, 0);
v_a_2266_ = lean_ctor_get(v___y_2225_, 1);
v_isSharedCheck_2273_ = !lean_is_exclusive(v___y_2225_);
if (v_isSharedCheck_2273_ == 0)
{
v___x_2268_ = v___y_2225_;
v_isShared_2269_ = v_isSharedCheck_2273_;
goto v_resetjp_2267_;
}
else
{
lean_inc(v_a_2266_);
lean_inc(v_a_2265_);
lean_dec(v___y_2225_);
v___x_2268_ = lean_box(0);
v_isShared_2269_ = v_isSharedCheck_2273_;
goto v_resetjp_2267_;
}
v_resetjp_2267_:
{
lean_object* v___x_2271_; 
if (v_isShared_2269_ == 0)
{
v___x_2271_ = v___x_2268_;
goto v_reusejp_2270_;
}
else
{
lean_object* v_reuseFailAlloc_2272_; 
v_reuseFailAlloc_2272_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2272_, 0, v_a_2265_);
lean_ctor_set(v_reuseFailAlloc_2272_, 1, v_a_2266_);
v___x_2271_ = v_reuseFailAlloc_2272_;
goto v_reusejp_2270_;
}
v_reusejp_2270_:
{
return v___x_2271_;
}
}
}
}
v___jp_2278_:
{
lean_object* v___x_2290_; lean_object* v___x_2291_; uint8_t v___x_2292_; lean_object* v___x_2293_; lean_object* v___x_2294_; lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
lean_inc(v_baseName_2274_);
v___x_2290_ = l_Lean_Name_toString(v_baseName_2274_, v___y_2283_);
v___x_2291_ = l_Lake_Internal_packageHasChanges(v___x_2290_);
v___x_2292_ = 2;
v___x_2293_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2293_, 0, v___x_2291_);
lean_ctor_set_uint8(v___x_2293_, sizeof(void*)*1, v___x_2292_);
v___x_2294_ = lean_box(0);
v___x_2295_ = lean_array_push(v___y_2285_, v___x_2293_);
v___x_2296_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2296_, 0, v___x_2295_);
lean_ctor_set(v___x_2296_, 1, v___y_2280_);
lean_ctor_set(v___x_2296_, 2, v___y_2288_);
lean_ctor_set_uint8(v___x_2296_, sizeof(void*)*3, v___y_2284_);
lean_ctor_set_uint8(v___x_2296_, sizeof(void*)*3 + 1, v___y_2281_);
lean_ctor_set_uint8(v___x_2296_, sizeof(void*)*3 + 2, v___y_2286_);
lean_inc_ref(v_a_2217_);
lean_inc_ref(v_a_2216_);
lean_inc(v_a_2215_);
lean_inc(v_a_2214_);
v___x_2297_ = lean_apply_8(v___y_2287_, v___x_2294_, v_a_2213_, v_a_2214_, v_a_2215_, v_a_2216_, v_a_2217_, v___x_2296_, lean_box(0));
v___y_2221_ = v___y_2279_;
v___y_2222_ = v___y_2283_;
v___y_2223_ = v___y_2282_;
v___y_2224_ = v___y_2289_;
v___y_2225_ = v___x_2297_;
goto v___jp_2220_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache___boxed(lean_object* v_pkg_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_){
_start:
{
lean_object* v_res_2448_; 
v_res_2448_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(v_pkg_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_);
lean_dec_ref(v_a_2445_);
lean_dec_ref(v_a_2444_);
lean_dec(v_a_2443_);
lean_dec(v_a_2442_);
return v_res_2448_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__0(lean_object* v_pkg_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_){
_start:
{
uint8_t v_r_2458_; lean_object* v___y_2459_; lean_object* v___x_2462_; 
v___x_2462_ = l___private_Lake_Build_Package_0__Lake_Package_fetchArtifactCache(v_pkg_2449_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_);
if (lean_obj_tag(v___x_2462_) == 0)
{
lean_object* v_a_2463_; uint8_t v___x_2464_; 
v_a_2463_ = lean_ctor_get(v___x_2462_, 1);
lean_inc(v_a_2463_);
lean_dec_ref_known(v___x_2462_, 2);
v___x_2464_ = 1;
v_r_2458_ = v___x_2464_;
v___y_2459_ = v_a_2463_;
goto v___jp_2457_;
}
else
{
lean_object* v_a_2465_; lean_object* v_log_2466_; uint8_t v_action_2467_; uint8_t v_wantsRebuild_2468_; uint8_t v_canceled_2469_; lean_object* v_trace_2470_; lean_object* v_buildTime_2471_; lean_object* v___x_2473_; uint8_t v_isShared_2474_; uint8_t v_isSharedCheck_2481_; 
v_a_2465_ = lean_ctor_get(v___x_2462_, 1);
lean_inc(v_a_2465_);
lean_dec_ref_known(v___x_2462_, 2);
v_log_2466_ = lean_ctor_get(v_a_2465_, 0);
v_action_2467_ = lean_ctor_get_uint8(v_a_2465_, sizeof(void*)*3);
v_wantsRebuild_2468_ = lean_ctor_get_uint8(v_a_2465_, sizeof(void*)*3 + 1);
v_canceled_2469_ = lean_ctor_get_uint8(v_a_2465_, sizeof(void*)*3 + 2);
v_trace_2470_ = lean_ctor_get(v_a_2465_, 1);
v_buildTime_2471_ = lean_ctor_get(v_a_2465_, 2);
v_isSharedCheck_2481_ = !lean_is_exclusive(v_a_2465_);
if (v_isSharedCheck_2481_ == 0)
{
v___x_2473_ = v_a_2465_;
v_isShared_2474_ = v_isSharedCheck_2481_;
goto v_resetjp_2472_;
}
else
{
lean_inc(v_buildTime_2471_);
lean_inc(v_trace_2470_);
lean_inc(v_log_2466_);
lean_dec(v_a_2465_);
v___x_2473_ = lean_box(0);
v_isShared_2474_ = v_isSharedCheck_2481_;
goto v_resetjp_2472_;
}
v_resetjp_2472_:
{
uint8_t v___x_2475_; uint8_t v___x_2476_; lean_object* v___x_2478_; 
v___x_2475_ = 4;
v___x_2476_ = l_Lake_JobAction_merge(v_action_2467_, v___x_2475_);
if (v_isShared_2474_ == 0)
{
v___x_2478_ = v___x_2473_;
goto v_reusejp_2477_;
}
else
{
lean_object* v_reuseFailAlloc_2480_; 
v_reuseFailAlloc_2480_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2480_, 0, v_log_2466_);
lean_ctor_set(v_reuseFailAlloc_2480_, 1, v_trace_2470_);
lean_ctor_set(v_reuseFailAlloc_2480_, 2, v_buildTime_2471_);
lean_ctor_set_uint8(v_reuseFailAlloc_2480_, sizeof(void*)*3 + 1, v_wantsRebuild_2468_);
lean_ctor_set_uint8(v_reuseFailAlloc_2480_, sizeof(void*)*3 + 2, v_canceled_2469_);
v___x_2478_ = v_reuseFailAlloc_2480_;
goto v_reusejp_2477_;
}
v_reusejp_2477_:
{
uint8_t v___x_2479_; 
lean_ctor_set_uint8(v___x_2478_, sizeof(void*)*3, v___x_2476_);
v___x_2479_ = 0;
v_r_2458_ = v___x_2479_;
v___y_2459_ = v___x_2478_;
goto v___jp_2457_;
}
}
}
v___jp_2457_:
{
lean_object* v___x_2460_; lean_object* v___x_2461_; 
v___x_2460_ = lean_box(v_r_2458_);
v___x_2461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2461_, 0, v___x_2460_);
lean_ctor_set(v___x_2461_, 1, v___y_2459_);
return v___x_2461_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__0___boxed(lean_object* v_pkg_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_, lean_object* v___y_2485_, lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_){
_start:
{
lean_object* v_res_2490_; 
v_res_2490_ = l_Lake_Package_optArtifactCacheFacetConfig___lam__0(v_pkg_2482_, v___y_2483_, v___y_2484_, v___y_2485_, v___y_2486_, v___y_2487_, v___y_2488_);
lean_dec_ref(v___y_2487_);
lean_dec_ref(v___y_2486_);
lean_dec(v___y_2485_);
lean_dec(v___y_2484_);
return v_res_2490_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__1(lean_object* v___x_2491_, lean_object* v___f_2492_, lean_object* v___x_2493_, lean_object* v___x_2494_, lean_object* v___y_2495_, lean_object* v___y_2496_, lean_object* v___y_2497_, lean_object* v___y_2498_, lean_object* v___y_2499_, lean_object* v___y_2500_){
_start:
{
lean_object* v___x_2502_; lean_object* v___x_2503_; 
v___x_2502_ = l_Lake_Job_async___redArg(v___x_2491_, v___f_2492_, v___x_2493_, v___x_2494_, v___y_2495_, v___y_2496_, v___y_2497_, v___y_2498_, v___y_2499_);
v___x_2503_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2503_, 0, v___x_2502_);
lean_ctor_set(v___x_2503_, 1, v___y_2500_);
return v___x_2503_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed(lean_object* v___x_2504_, lean_object* v___f_2505_, lean_object* v___x_2506_, lean_object* v___x_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_, lean_object* v___y_2510_, lean_object* v___y_2511_, lean_object* v___y_2512_, lean_object* v___y_2513_, lean_object* v___y_2514_){
_start:
{
lean_object* v_res_2515_; 
v_res_2515_ = l_Lake_Package_optArtifactCacheFacetConfig___lam__1(v___x_2504_, v___f_2505_, v___x_2506_, v___x_2507_, v___y_2508_, v___y_2509_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
lean_dec_ref(v___y_2512_);
lean_dec_ref(v___y_2511_);
lean_dec(v___y_2510_);
lean_dec(v___y_2509_);
return v_res_2515_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__2(lean_object* v___x_2516_, lean_object* v___x_2517_, lean_object* v_pkg_2518_, lean_object* v___y_2519_, lean_object* v___y_2520_, lean_object* v___y_2521_, lean_object* v___y_2522_, lean_object* v___y_2523_, lean_object* v___y_2524_){
_start:
{
lean_object* v_baseName_2526_; lean_object* v___f_2527_; uint8_t v___x_2528_; lean_object* v___x_2529_; lean_object* v___x_2530_; lean_object* v___x_2531_; lean_object* v___x_2532_; lean_object* v___x_2533_; lean_object* v___x_2534_; lean_object* v___x_2535_; lean_object* v___x_2536_; lean_object* v___f_2537_; lean_object* v___x_2538_; 
v_baseName_2526_ = lean_ctor_get(v_pkg_2518_, 1);
lean_inc(v_baseName_2526_);
v___f_2527_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__0___boxed), 8, 1);
lean_closure_set(v___f_2527_, 0, v_pkg_2518_);
v___x_2528_ = 1;
v___x_2529_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_2526_, v___x_2528_);
v___x_2530_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_2531_ = lean_string_append(v___x_2529_, v___x_2530_);
v___x_2532_ = l_Lake_Name_eraseHead(v___x_2516_);
v___x_2533_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_2532_, v___x_2528_);
v___x_2534_ = lean_string_append(v___x_2531_, v___x_2533_);
lean_dec_ref(v___x_2533_);
v___x_2535_ = lean_unsigned_to_nat(0u);
v___x_2536_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_2517_);
v___f_2537_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed), 11, 4);
lean_closure_set(v___f_2537_, 0, v___x_2517_);
lean_closure_set(v___f_2537_, 1, v___f_2527_);
lean_closure_set(v___f_2537_, 2, v___x_2535_);
lean_closure_set(v___f_2537_, 3, v___x_2536_);
v___x_2538_ = l_Lake_ensureJob___redArg(v___x_2517_, v___f_2537_, v___y_2519_, v___y_2520_, v___y_2521_, v___y_2522_, v___y_2523_, v___y_2524_);
if (lean_obj_tag(v___x_2538_) == 0)
{
lean_object* v_a_2539_; lean_object* v_a_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2563_; 
v_a_2539_ = lean_ctor_get(v___x_2538_, 0);
v_a_2540_ = lean_ctor_get(v___x_2538_, 1);
v_isSharedCheck_2563_ = !lean_is_exclusive(v___x_2538_);
if (v_isSharedCheck_2563_ == 0)
{
v___x_2542_ = v___x_2538_;
v_isShared_2543_ = v_isSharedCheck_2563_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_a_2540_);
lean_inc(v_a_2539_);
lean_dec(v___x_2538_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2563_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
lean_object* v_task_2544_; lean_object* v_kind_2545_; lean_object* v___x_2547_; uint8_t v_isShared_2548_; uint8_t v_isSharedCheck_2561_; 
v_task_2544_ = lean_ctor_get(v_a_2539_, 0);
v_kind_2545_ = lean_ctor_get(v_a_2539_, 1);
v_isSharedCheck_2561_ = !lean_is_exclusive(v_a_2539_);
if (v_isSharedCheck_2561_ == 0)
{
lean_object* v_unused_2562_; 
v_unused_2562_ = lean_ctor_get(v_a_2539_, 2);
lean_dec(v_unused_2562_);
v___x_2547_ = v_a_2539_;
v_isShared_2548_ = v_isSharedCheck_2561_;
goto v_resetjp_2546_;
}
else
{
lean_inc(v_kind_2545_);
lean_inc(v_task_2544_);
lean_dec(v_a_2539_);
v___x_2547_ = lean_box(0);
v_isShared_2548_ = v_isSharedCheck_2561_;
goto v_resetjp_2546_;
}
v_resetjp_2546_:
{
lean_object* v_registeredJobs_2549_; lean_object* v_job_2551_; 
v_registeredJobs_2549_ = lean_ctor_get(v___y_2523_, 4);
if (v_isShared_2548_ == 0)
{
lean_ctor_set(v___x_2547_, 2, v___x_2534_);
v_job_2551_ = v___x_2547_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v_task_2544_);
lean_ctor_set(v_reuseFailAlloc_2560_, 1, v_kind_2545_);
lean_ctor_set(v_reuseFailAlloc_2560_, 2, v___x_2534_);
v_job_2551_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
lean_object* v___x_2552_; lean_object* v___x_2553_; lean_object* v___x_2554_; lean_object* v___x_2555_; lean_object* v___x_2556_; lean_object* v___x_2558_; 
lean_ctor_set_uint8(v_job_2551_, sizeof(void*)*3, v___x_2528_);
v___x_2552_ = lean_st_ref_take(v_registeredJobs_2549_);
lean_inc_ref(v_job_2551_);
v___x_2553_ = l_Lake_Job_toOpaque___redArg(v_job_2551_);
v___x_2554_ = lean_array_push(v___x_2552_, v___x_2553_);
v___x_2555_ = lean_st_ref_put(v_registeredJobs_2549_, v___x_2554_);
v___x_2556_ = l_Lake_Job_renew___redArg(v_job_2551_);
if (v_isShared_2543_ == 0)
{
lean_ctor_set(v___x_2542_, 0, v___x_2556_);
v___x_2558_ = v___x_2542_;
goto v_reusejp_2557_;
}
else
{
lean_object* v_reuseFailAlloc_2559_; 
v_reuseFailAlloc_2559_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2559_, 0, v___x_2556_);
lean_ctor_set(v_reuseFailAlloc_2559_, 1, v_a_2540_);
v___x_2558_ = v_reuseFailAlloc_2559_;
goto v_reusejp_2557_;
}
v_reusejp_2557_:
{
return v___x_2558_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_2534_);
return v___x_2538_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optArtifactCacheFacetConfig___lam__2___boxed(lean_object* v___x_2564_, lean_object* v___x_2565_, lean_object* v_pkg_2566_, lean_object* v___y_2567_, lean_object* v___y_2568_, lean_object* v___y_2569_, lean_object* v___y_2570_, lean_object* v___y_2571_, lean_object* v___y_2572_, lean_object* v___y_2573_){
_start:
{
lean_object* v_res_2574_; 
v_res_2574_ = l_Lake_Package_optArtifactCacheFacetConfig___lam__2(v___x_2564_, v___x_2565_, v_pkg_2566_, v___y_2567_, v___y_2568_, v___y_2569_, v___y_2570_, v___y_2571_, v___y_2572_);
lean_dec_ref(v___y_2571_);
lean_dec_ref(v___y_2570_);
lean_dec(v___y_2569_);
lean_dec(v___y_2568_);
return v_res_2574_;
}
}
static lean_object* _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_2575_; lean_object* v___x_2576_; lean_object* v___f_2577_; 
v___x_2575_ = l_Lake_instDataKindBool;
v___x_2576_ = l_Lake_Package_optArtifactCacheFacet;
v___f_2577_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__2___boxed), 10, 2);
lean_closure_set(v___f_2577_, 0, v___x_2576_);
lean_closure_set(v___f_2577_, 1, v___x_2575_);
return v___f_2577_;
}
}
static lean_object* _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_2578_; uint8_t v___x_2579_; lean_object* v___x_2580_; lean_object* v___f_2581_; lean_object* v___x_2582_; lean_object* v___x_2583_; 
v___f_2578_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_2579_ = 1;
v___x_2580_ = l_Lake_instDataKindBool;
v___f_2581_ = lean_obj_once(&l_Lake_Package_optArtifactCacheFacetConfig___closed__0, &l_Lake_Package_optArtifactCacheFacetConfig___closed__0_once, _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__0);
v___x_2582_ = l_Lake_Package_keyword;
v___x_2583_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_2583_, 0, v___x_2582_);
lean_ctor_set(v___x_2583_, 1, v___f_2581_);
lean_ctor_set(v___x_2583_, 2, v___x_2580_);
lean_ctor_set(v___x_2583_, 3, v___f_2578_);
lean_ctor_set_uint8(v___x_2583_, sizeof(void*)*4, v___x_2579_);
lean_ctor_set_uint8(v___x_2583_, sizeof(void*)*4 + 1, v___x_2579_);
return v___x_2583_;
}
}
static lean_object* _init_l_Lake_Package_optArtifactCacheFacetConfig(void){
_start:
{
lean_object* v___x_2584_; 
v___x_2584_ = lean_obj_once(&l_Lake_Package_optArtifactCacheFacetConfig___closed__1, &l_Lake_Package_optArtifactCacheFacetConfig___closed__1_once, _init_l_Lake_Package_optArtifactCacheFacetConfig___closed__1);
return v___x_2584_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(lean_object* v_self_2594_, lean_object* v_a_2595_){
_start:
{
lean_object* v_rev_2598_; lean_object* v_log_2599_; uint8_t v_action_2600_; uint8_t v_wantsRebuild_2601_; uint8_t v_canceled_2602_; lean_object* v_trace_2603_; lean_object* v_buildTime_2604_; lean_object* v_dir_2613_; lean_object* v_config_2614_; lean_object* v_remoteUrl_2615_; lean_object* v_buildArchive_2616_; lean_object* v___y_2618_; uint8_t v___y_2619_; lean_object* v___y_2620_; uint8_t v___y_2621_; uint8_t v___y_2622_; lean_object* v___y_2623_; lean_object* v_val_2624_; lean_object* v___y_2644_; lean_object* v_releaseRepo_2666_; 
v_dir_2613_ = lean_ctor_get(v_self_2594_, 4);
lean_inc_ref(v_dir_2613_);
v_config_2614_ = lean_ctor_get(v_self_2594_, 6);
lean_inc_ref(v_config_2614_);
v_remoteUrl_2615_ = lean_ctor_get(v_self_2594_, 11);
lean_inc_ref(v_remoteUrl_2615_);
v_buildArchive_2616_ = lean_ctor_get(v_self_2594_, 22);
lean_inc_ref(v_buildArchive_2616_);
lean_dec_ref(v_self_2594_);
v_releaseRepo_2666_ = lean_ctor_get(v_config_2614_, 10);
lean_inc(v_releaseRepo_2666_);
lean_dec_ref(v_config_2614_);
if (lean_obj_tag(v_releaseRepo_2666_) == 0)
{
lean_object* v___x_2667_; lean_object* v___x_2668_; uint8_t v___x_2669_; 
v___x_2667_ = lean_string_utf8_byte_size(v_remoteUrl_2615_);
v___x_2668_ = lean_unsigned_to_nat(0u);
v___x_2669_ = lean_nat_dec_eq(v___x_2667_, v___x_2668_);
if (v___x_2669_ == 0)
{
lean_object* v___x_2670_; 
v___x_2670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2670_, 0, v_remoteUrl_2615_);
v___y_2644_ = v___x_2670_;
goto v___jp_2643_;
}
else
{
lean_dec_ref(v_remoteUrl_2615_);
v___y_2644_ = v_releaseRepo_2666_;
goto v___jp_2643_;
}
}
else
{
lean_dec_ref(v_remoteUrl_2615_);
v___y_2644_ = v_releaseRepo_2666_;
goto v___jp_2643_;
}
v___jp_2597_:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; uint8_t v___x_2607_; lean_object* v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; 
v___x_2605_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__0));
v___x_2606_ = lean_string_append(v___x_2605_, v_rev_2598_);
lean_dec_ref(v_rev_2598_);
v___x_2607_ = 3;
v___x_2608_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2608_, 0, v___x_2606_);
lean_ctor_set_uint8(v___x_2608_, sizeof(void*)*1, v___x_2607_);
v___x_2609_ = lean_array_get_size(v_log_2599_);
v___x_2610_ = lean_array_push(v_log_2599_, v___x_2608_);
v___x_2611_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2611_, 0, v___x_2610_);
lean_ctor_set(v___x_2611_, 1, v_trace_2603_);
lean_ctor_set(v___x_2611_, 2, v_buildTime_2604_);
lean_ctor_set_uint8(v___x_2611_, sizeof(void*)*3, v_action_2600_);
lean_ctor_set_uint8(v___x_2611_, sizeof(void*)*3 + 1, v_wantsRebuild_2601_);
lean_ctor_set_uint8(v___x_2611_, sizeof(void*)*3 + 2, v_canceled_2602_);
v___x_2612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2612_, 0, v___x_2609_);
lean_ctor_set(v___x_2612_, 1, v___x_2611_);
return v___x_2612_;
}
v___jp_2617_:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___x_2625_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg___closed__0));
lean_inc_ref(v_dir_2613_);
v___x_2626_ = l_Lake_GitRepo_findTag_x3f(v___x_2625_, v_dir_2613_);
if (lean_obj_tag(v___x_2626_) == 1)
{
lean_object* v_val_2627_; lean_object* v___x_2628_; lean_object* v___x_2629_; lean_object* v___x_2630_; lean_object* v___x_2631_; lean_object* v___x_2632_; lean_object* v___x_2633_; lean_object* v___x_2634_; lean_object* v___x_2635_; 
lean_dec_ref(v_dir_2613_);
v_val_2627_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_val_2627_);
lean_dec_ref_known(v___x_2626_, 1);
v___x_2628_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2628_, 0, v___y_2620_);
lean_ctor_set(v___x_2628_, 1, v___y_2618_);
lean_ctor_set(v___x_2628_, 2, v___y_2623_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*3, v___y_2619_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*3 + 1, v___y_2621_);
lean_ctor_set_uint8(v___x_2628_, sizeof(void*)*3 + 2, v___y_2622_);
v___x_2629_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__1));
v___x_2630_ = lean_string_append(v_val_2624_, v___x_2629_);
v___x_2631_ = lean_string_append(v___x_2630_, v_val_2627_);
lean_dec(v_val_2627_);
v___x_2632_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__2));
v___x_2633_ = lean_string_append(v___x_2631_, v___x_2632_);
v___x_2634_ = lean_string_append(v___x_2633_, v_buildArchive_2616_);
lean_dec_ref(v_buildArchive_2616_);
v___x_2635_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2635_, 0, v___x_2634_);
lean_ctor_set(v___x_2635_, 1, v___x_2628_);
return v___x_2635_;
}
else
{
lean_object* v___x_2636_; 
lean_dec(v___x_2626_);
lean_dec_ref(v_val_2624_);
lean_dec_ref(v_buildArchive_2616_);
v___x_2636_ = l_Lake_GitRepo_resolveRevision_x3f(v___x_2625_, v_dir_2613_);
if (lean_obj_tag(v___x_2636_) == 1)
{
lean_object* v_val_2637_; lean_object* v___x_2638_; lean_object* v___x_2639_; lean_object* v___x_2640_; lean_object* v___x_2641_; 
v_val_2637_ = lean_ctor_get(v___x_2636_, 0);
lean_inc(v_val_2637_);
lean_dec_ref_known(v___x_2636_, 1);
v___x_2638_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__3));
v___x_2639_ = lean_string_append(v___x_2638_, v_val_2637_);
lean_dec(v_val_2637_);
v___x_2640_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__4));
v___x_2641_ = lean_string_append(v___x_2639_, v___x_2640_);
v_rev_2598_ = v___x_2641_;
v_log_2599_ = v___y_2620_;
v_action_2600_ = v___y_2619_;
v_wantsRebuild_2601_ = v___y_2621_;
v_canceled_2602_ = v___y_2622_;
v_trace_2603_ = v___y_2618_;
v_buildTime_2604_ = v___y_2623_;
goto v___jp_2597_;
}
else
{
lean_object* v___x_2642_; 
lean_dec(v___x_2636_);
v___x_2642_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v_rev_2598_ = v___x_2642_;
v_log_2599_ = v___y_2620_;
v_action_2600_ = v___y_2619_;
v_wantsRebuild_2601_ = v___y_2621_;
v_canceled_2602_ = v___y_2622_;
v_trace_2603_ = v___y_2618_;
v_buildTime_2604_ = v___y_2623_;
goto v___jp_2597_;
}
}
}
v___jp_2643_:
{
lean_object* v_log_2645_; uint8_t v_action_2646_; uint8_t v_wantsRebuild_2647_; uint8_t v_canceled_2648_; lean_object* v_trace_2649_; lean_object* v_buildTime_2650_; lean_object* v___x_2652_; uint8_t v_isShared_2653_; uint8_t v_isSharedCheck_2665_; 
v_log_2645_ = lean_ctor_get(v_a_2595_, 0);
v_action_2646_ = lean_ctor_get_uint8(v_a_2595_, sizeof(void*)*3);
v_wantsRebuild_2647_ = lean_ctor_get_uint8(v_a_2595_, sizeof(void*)*3 + 1);
v_canceled_2648_ = lean_ctor_get_uint8(v_a_2595_, sizeof(void*)*3 + 2);
v_trace_2649_ = lean_ctor_get(v_a_2595_, 1);
v_buildTime_2650_ = lean_ctor_get(v_a_2595_, 2);
v_isSharedCheck_2665_ = !lean_is_exclusive(v_a_2595_);
if (v_isSharedCheck_2665_ == 0)
{
v___x_2652_ = v_a_2595_;
v_isShared_2653_ = v_isSharedCheck_2665_;
goto v_resetjp_2651_;
}
else
{
lean_inc(v_buildTime_2650_);
lean_inc(v_trace_2649_);
lean_inc(v_log_2645_);
lean_dec(v_a_2595_);
v___x_2652_ = lean_box(0);
v_isShared_2653_ = v_isSharedCheck_2665_;
goto v_resetjp_2651_;
}
v_resetjp_2651_:
{
lean_object* v___x_2654_; lean_object* v___x_2655_; 
v___x_2654_ = l_Lake_Git_defaultRemote;
lean_inc_ref(v_dir_2613_);
v___x_2655_ = l_Lake_GitRepo_getFilteredRemoteUrl_x3f(v___x_2654_, v_dir_2613_);
if (lean_obj_tag(v___y_2644_) == 0)
{
if (lean_obj_tag(v___x_2655_) == 1)
{
lean_object* v_val_2656_; 
lean_del_object(v___x_2652_);
v_val_2656_ = lean_ctor_get(v___x_2655_, 0);
lean_inc(v_val_2656_);
lean_dec_ref_known(v___x_2655_, 1);
v___y_2618_ = v_trace_2649_;
v___y_2619_ = v_action_2646_;
v___y_2620_ = v_log_2645_;
v___y_2621_ = v_wantsRebuild_2647_;
v___y_2622_ = v_canceled_2648_;
v___y_2623_ = v_buildTime_2650_;
v_val_2624_ = v_val_2656_;
goto v___jp_2617_;
}
else
{
lean_object* v___x_2657_; lean_object* v___x_2658_; lean_object* v___x_2659_; lean_object* v___x_2661_; 
lean_dec(v___x_2655_);
lean_dec_ref(v_buildArchive_2616_);
lean_dec_ref(v_dir_2613_);
v___x_2657_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___closed__6));
v___x_2658_ = lean_array_get_size(v_log_2645_);
v___x_2659_ = lean_array_push(v_log_2645_, v___x_2657_);
if (v_isShared_2653_ == 0)
{
lean_ctor_set(v___x_2652_, 0, v___x_2659_);
v___x_2661_ = v___x_2652_;
goto v_reusejp_2660_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v___x_2659_);
lean_ctor_set(v_reuseFailAlloc_2663_, 1, v_trace_2649_);
lean_ctor_set(v_reuseFailAlloc_2663_, 2, v_buildTime_2650_);
lean_ctor_set_uint8(v_reuseFailAlloc_2663_, sizeof(void*)*3, v_action_2646_);
lean_ctor_set_uint8(v_reuseFailAlloc_2663_, sizeof(void*)*3 + 1, v_wantsRebuild_2647_);
lean_ctor_set_uint8(v_reuseFailAlloc_2663_, sizeof(void*)*3 + 2, v_canceled_2648_);
v___x_2661_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2660_;
}
v_reusejp_2660_:
{
lean_object* v___x_2662_; 
v___x_2662_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2662_, 0, v___x_2658_);
lean_ctor_set(v___x_2662_, 1, v___x_2661_);
return v___x_2662_;
}
}
}
else
{
lean_object* v_val_2664_; 
lean_dec(v___x_2655_);
lean_del_object(v___x_2652_);
v_val_2664_ = lean_ctor_get(v___y_2644_, 0);
lean_inc(v_val_2664_);
lean_dec_ref_known(v___y_2644_, 1);
v___y_2618_ = v_trace_2649_;
v___y_2619_ = v_action_2646_;
v___y_2620_ = v_log_2645_;
v___y_2621_ = v_wantsRebuild_2647_;
v___y_2622_ = v_canceled_2648_;
v___y_2623_ = v_buildTime_2650_;
v_val_2624_ = v_val_2664_;
goto v___jp_2617_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg___boxed(lean_object* v_self_2671_, lean_object* v_a_2672_, lean_object* v_a_2673_){
_start:
{
lean_object* v_res_2674_; 
v_res_2674_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(v_self_2671_, v_a_2672_);
return v_res_2674_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl(lean_object* v_self_2675_, lean_object* v_a_2676_, lean_object* v_a_2677_, lean_object* v_a_2678_, lean_object* v_a_2679_, lean_object* v_a_2680_, lean_object* v_a_2681_){
_start:
{
lean_object* v___x_2683_; 
v___x_2683_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(v_self_2675_, v_a_2681_);
return v___x_2683_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___boxed(lean_object* v_self_2684_, lean_object* v_a_2685_, lean_object* v_a_2686_, lean_object* v_a_2687_, lean_object* v_a_2688_, lean_object* v_a_2689_, lean_object* v_a_2690_, lean_object* v_a_2691_){
_start:
{
lean_object* v_res_2692_; 
v_res_2692_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl(v_self_2684_, v_a_2685_, v_a_2686_, v_a_2687_, v_a_2688_, v_a_2689_, v_a_2690_);
lean_dec_ref(v_a_2689_);
lean_dec_ref(v_a_2688_);
lean_dec(v_a_2687_);
lean_dec(v_a_2686_);
lean_dec_ref(v_a_2685_);
return v_res_2692_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(lean_object* v_val_2693_, lean_object* v_a_x3f_2694_, lean_object* v___y_2695_){
_start:
{
lean_object* v_log_2697_; uint8_t v_action_2698_; uint8_t v_wantsRebuild_2699_; uint8_t v_canceled_2700_; lean_object* v_trace_2701_; lean_object* v_buildTime_2702_; lean_object* v___x_2704_; uint8_t v_isShared_2705_; uint8_t v_isSharedCheck_2714_; 
v_log_2697_ = lean_ctor_get(v___y_2695_, 0);
v_action_2698_ = lean_ctor_get_uint8(v___y_2695_, sizeof(void*)*3);
v_wantsRebuild_2699_ = lean_ctor_get_uint8(v___y_2695_, sizeof(void*)*3 + 1);
v_canceled_2700_ = lean_ctor_get_uint8(v___y_2695_, sizeof(void*)*3 + 2);
v_trace_2701_ = lean_ctor_get(v___y_2695_, 1);
v_buildTime_2702_ = lean_ctor_get(v___y_2695_, 2);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___y_2695_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2704_ = v___y_2695_;
v_isShared_2705_ = v_isSharedCheck_2714_;
goto v_resetjp_2703_;
}
else
{
lean_inc(v_buildTime_2702_);
lean_inc(v_trace_2701_);
lean_inc(v_log_2697_);
lean_dec(v___y_2695_);
v___x_2704_ = lean_box(0);
v_isShared_2705_ = v_isSharedCheck_2714_;
goto v_resetjp_2703_;
}
v_resetjp_2703_:
{
lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2711_; 
v___x_2706_ = lean_io_mono_ms_now();
v___x_2707_ = lean_nat_sub(v___x_2706_, v_val_2693_);
lean_dec(v___x_2706_);
v___x_2708_ = lean_box(0);
v___x_2709_ = lean_nat_add(v_buildTime_2702_, v___x_2707_);
lean_dec(v___x_2707_);
lean_dec(v_buildTime_2702_);
if (v_isShared_2705_ == 0)
{
lean_ctor_set(v___x_2704_, 2, v___x_2709_);
v___x_2711_ = v___x_2704_;
goto v_reusejp_2710_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_log_2697_);
lean_ctor_set(v_reuseFailAlloc_2713_, 1, v_trace_2701_);
lean_ctor_set(v_reuseFailAlloc_2713_, 2, v___x_2709_);
lean_ctor_set_uint8(v_reuseFailAlloc_2713_, sizeof(void*)*3, v_action_2698_);
lean_ctor_set_uint8(v_reuseFailAlloc_2713_, sizeof(void*)*3 + 1, v_wantsRebuild_2699_);
lean_ctor_set_uint8(v_reuseFailAlloc_2713_, sizeof(void*)*3 + 2, v_canceled_2700_);
v___x_2711_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2710_;
}
v_reusejp_2710_:
{
lean_object* v___x_2712_; 
v___x_2712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2712_, 0, v___x_2708_);
lean_ctor_set(v___x_2712_, 1, v___x_2711_);
return v___x_2712_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0___boxed(lean_object* v_val_2715_, lean_object* v_a_x3f_2716_, lean_object* v___y_2717_, lean_object* v___y_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(v_val_2715_, v_a_x3f_2716_, v___y_2717_);
lean_dec(v_a_x3f_2716_);
lean_dec(v_val_2715_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(lean_object* v_url_2725_, lean_object* v_archiveFile_2726_, lean_object* v_headers_2727_, lean_object* v_depTrace_2728_, lean_object* v_traceFile_2729_, uint8_t v_action_2730_, lean_object* v_a_2731_, lean_object* v_a_2732_){
_start:
{
lean_object* v_a_2735_; lean_object* v_a_2736_; lean_object* v_log_2739_; uint8_t v_action_2740_; uint8_t v_wantsRebuild_2741_; uint8_t v_canceled_2742_; lean_object* v_trace_2743_; lean_object* v_buildTime_2744_; lean_object* v_toBuildConfig_2750_; lean_object* v_log_2751_; uint8_t v_action_2752_; uint8_t v_wantsRebuild_2753_; uint8_t v_canceled_2754_; lean_object* v_trace_2755_; lean_object* v_buildTime_2756_; lean_object* v___x_2758_; uint8_t v_isShared_2759_; uint8_t v_isSharedCheck_2857_; 
v_toBuildConfig_2750_ = lean_ctor_get(v_a_2731_, 0);
v_log_2751_ = lean_ctor_get(v_a_2732_, 0);
v_action_2752_ = lean_ctor_get_uint8(v_a_2732_, sizeof(void*)*3);
v_wantsRebuild_2753_ = lean_ctor_get_uint8(v_a_2732_, sizeof(void*)*3 + 1);
v_canceled_2754_ = lean_ctor_get_uint8(v_a_2732_, sizeof(void*)*3 + 2);
v_trace_2755_ = lean_ctor_get(v_a_2732_, 1);
v_buildTime_2756_ = lean_ctor_get(v_a_2732_, 2);
v_isSharedCheck_2857_ = !lean_is_exclusive(v_a_2732_);
if (v_isSharedCheck_2857_ == 0)
{
v___x_2758_ = v_a_2732_;
v_isShared_2759_ = v_isSharedCheck_2857_;
goto v_resetjp_2757_;
}
else
{
lean_inc(v_buildTime_2756_);
lean_inc(v_trace_2755_);
lean_inc(v_log_2751_);
lean_dec(v_a_2732_);
v___x_2758_ = lean_box(0);
v_isShared_2759_ = v_isSharedCheck_2857_;
goto v_resetjp_2757_;
}
v___jp_2734_:
{
lean_object* v___x_2737_; 
v___x_2737_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2737_, 0, v_a_2735_);
lean_ctor_set(v___x_2737_, 1, v_a_2736_);
return v___x_2737_;
}
v___jp_2738_:
{
lean_object* v___x_2745_; lean_object* v___x_2746_; lean_object* v___x_2747_; lean_object* v___x_2748_; lean_object* v___x_2749_; 
v___x_2745_ = ((lean_object*)(l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__1));
v___x_2746_ = lean_array_get_size(v_log_2739_);
v___x_2747_ = lean_array_push(v_log_2739_, v___x_2745_);
v___x_2748_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_2748_, 0, v___x_2747_);
lean_ctor_set(v___x_2748_, 1, v_trace_2743_);
lean_ctor_set(v___x_2748_, 2, v_buildTime_2744_);
lean_ctor_set_uint8(v___x_2748_, sizeof(void*)*3, v_action_2740_);
lean_ctor_set_uint8(v___x_2748_, sizeof(void*)*3 + 1, v_wantsRebuild_2741_);
lean_ctor_set_uint8(v___x_2748_, sizeof(void*)*3 + 2, v_canceled_2742_);
v___x_2749_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2749_, 0, v___x_2746_);
lean_ctor_set(v___x_2749_, 1, v___x_2748_);
return v___x_2749_;
}
v_resetjp_2757_:
{
uint8_t v_noBuild_2760_; uint8_t v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; 
v_noBuild_2760_ = lean_ctor_get_uint8(v_toBuildConfig_2750_, sizeof(void*)*6 + 2);
v___x_2761_ = l_Lake_JobAction_merge(v_action_2752_, v_action_2730_);
v___x_2762_ = ((lean_object*)(l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___closed__2));
lean_inc_ref(v_traceFile_2729_);
v___x_2763_ = l_System_FilePath_addExtension(v_traceFile_2729_, v___x_2762_);
if (v_noBuild_2760_ == 0)
{
lean_object* v___x_2764_; 
v___x_2764_ = l_Lake_removeFileIfExists(v_traceFile_2729_);
if (lean_obj_tag(v___x_2764_) == 0)
{
lean_object* v___x_2765_; lean_object* v_a_2767_; lean_object* v_a_2768_; lean_object* v___x_2772_; lean_object* v___x_2773_; 
lean_dec_ref_known(v___x_2764_, 1);
v___x_2765_ = lean_io_mono_ms_now();
v___x_2772_ = lean_array_get_size(v_log_2751_);
v___x_2773_ = l_Lake_download(v_url_2725_, v_archiveFile_2726_, v_headers_2727_, v_log_2751_);
if (lean_obj_tag(v___x_2773_) == 0)
{
lean_object* v_a_2774_; lean_object* v_a_2775_; lean_object* v___x_2776_; lean_object* v___x_2777_; lean_object* v___x_2778_; lean_object* v___x_2779_; lean_object* v___x_2780_; 
v_a_2774_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_a_2774_);
v_a_2775_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_a_2775_);
lean_dec_ref_known(v___x_2773_, 2);
v___x_2776_ = lean_array_get_size(v_a_2775_);
v___x_2777_ = l_Array_extract___redArg(v_a_2775_, v___x_2772_, v___x_2776_);
v___x_2778_ = lean_box(0);
v___x_2779_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_2728_, v___x_2778_, v___x_2777_);
v___x_2780_ = l_Lake_BuildMetadata_writeFile(v_traceFile_2729_, v___x_2779_);
if (lean_obj_tag(v___x_2780_) == 0)
{
lean_object* v___x_2782_; uint8_t v_isShared_2783_; uint8_t v_isSharedCheck_2817_; 
v_isSharedCheck_2817_ = !lean_is_exclusive(v___x_2780_);
if (v_isSharedCheck_2817_ == 0)
{
lean_object* v_unused_2818_; 
v_unused_2818_ = lean_ctor_get(v___x_2780_, 0);
lean_dec(v_unused_2818_);
v___x_2782_ = v___x_2780_;
v_isShared_2783_ = v_isSharedCheck_2817_;
goto v_resetjp_2781_;
}
else
{
lean_dec(v___x_2780_);
v___x_2782_ = lean_box(0);
v_isShared_2783_ = v_isSharedCheck_2817_;
goto v_resetjp_2781_;
}
v_resetjp_2781_:
{
lean_object* v___x_2784_; 
v___x_2784_ = l_Lake_removeFileIfExists(v___x_2763_);
lean_dec_ref(v___x_2763_);
if (lean_obj_tag(v___x_2784_) == 0)
{
lean_object* v___x_2786_; uint8_t v_isShared_2787_; uint8_t v_isSharedCheck_2807_; 
v_isSharedCheck_2807_ = !lean_is_exclusive(v___x_2784_);
if (v_isSharedCheck_2807_ == 0)
{
lean_object* v_unused_2808_; 
v_unused_2808_ = lean_ctor_get(v___x_2784_, 0);
lean_dec(v_unused_2808_);
v___x_2786_ = v___x_2784_;
v_isShared_2787_ = v_isSharedCheck_2807_;
goto v_resetjp_2785_;
}
else
{
lean_dec(v___x_2784_);
v___x_2786_ = lean_box(0);
v_isShared_2787_ = v_isSharedCheck_2807_;
goto v_resetjp_2785_;
}
v_resetjp_2785_:
{
lean_object* v___x_2789_; 
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v_a_2775_);
v___x_2789_ = v___x_2758_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v_a_2775_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v_trace_2755_);
lean_ctor_set(v_reuseFailAlloc_2806_, 2, v_buildTime_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2806_, sizeof(void*)*3 + 1, v_wantsRebuild_2753_);
lean_ctor_set_uint8(v_reuseFailAlloc_2806_, sizeof(void*)*3 + 2, v_canceled_2754_);
v___x_2789_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
lean_object* v___x_2791_; 
lean_ctor_set_uint8(v___x_2789_, sizeof(void*)*3, v___x_2761_);
lean_inc(v_a_2774_);
if (v_isShared_2787_ == 0)
{
lean_ctor_set(v___x_2786_, 0, v_a_2774_);
v___x_2791_ = v___x_2786_;
goto v_reusejp_2790_;
}
else
{
lean_object* v_reuseFailAlloc_2805_; 
v_reuseFailAlloc_2805_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2805_, 0, v_a_2774_);
v___x_2791_ = v_reuseFailAlloc_2805_;
goto v_reusejp_2790_;
}
v_reusejp_2790_:
{
lean_object* v___x_2793_; 
if (v_isShared_2783_ == 0)
{
lean_ctor_set_tag(v___x_2782_, 1);
lean_ctor_set(v___x_2782_, 0, v___x_2791_);
v___x_2793_ = v___x_2782_;
goto v_reusejp_2792_;
}
else
{
lean_object* v_reuseFailAlloc_2804_; 
v_reuseFailAlloc_2804_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2804_, 0, v___x_2791_);
v___x_2793_ = v_reuseFailAlloc_2804_;
goto v_reusejp_2792_;
}
v_reusejp_2792_:
{
lean_object* v___x_2794_; lean_object* v_a_2795_; lean_object* v___x_2797_; uint8_t v_isShared_2798_; uint8_t v_isSharedCheck_2802_; 
v___x_2794_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(v___x_2765_, v___x_2793_, v___x_2789_);
lean_dec_ref(v___x_2793_);
lean_dec(v___x_2765_);
v_a_2795_ = lean_ctor_get(v___x_2794_, 1);
v_isSharedCheck_2802_ = !lean_is_exclusive(v___x_2794_);
if (v_isSharedCheck_2802_ == 0)
{
lean_object* v_unused_2803_; 
v_unused_2803_ = lean_ctor_get(v___x_2794_, 0);
lean_dec(v_unused_2803_);
v___x_2797_ = v___x_2794_;
v_isShared_2798_ = v_isSharedCheck_2802_;
goto v_resetjp_2796_;
}
else
{
lean_inc(v_a_2795_);
lean_dec(v___x_2794_);
v___x_2797_ = lean_box(0);
v_isShared_2798_ = v_isSharedCheck_2802_;
goto v_resetjp_2796_;
}
v_resetjp_2796_:
{
lean_object* v___x_2800_; 
if (v_isShared_2798_ == 0)
{
lean_ctor_set(v___x_2797_, 0, v_a_2774_);
v___x_2800_ = v___x_2797_;
goto v_reusejp_2799_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v_a_2774_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v_a_2795_);
v___x_2800_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2799_;
}
v_reusejp_2799_:
{
return v___x_2800_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_2809_; lean_object* v___x_2810_; uint8_t v___x_2811_; lean_object* v___x_2812_; lean_object* v___x_2813_; lean_object* v___x_2815_; 
lean_del_object(v___x_2782_);
lean_dec(v_a_2774_);
v_a_2809_ = lean_ctor_get(v___x_2784_, 0);
lean_inc(v_a_2809_);
lean_dec_ref_known(v___x_2784_, 1);
v___x_2810_ = lean_io_error_to_string(v_a_2809_);
v___x_2811_ = 3;
v___x_2812_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2812_, 0, v___x_2810_);
lean_ctor_set_uint8(v___x_2812_, sizeof(void*)*1, v___x_2811_);
v___x_2813_ = lean_array_push(v_a_2775_, v___x_2812_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v___x_2813_);
v___x_2815_ = v___x_2758_;
goto v_reusejp_2814_;
}
else
{
lean_object* v_reuseFailAlloc_2816_; 
v_reuseFailAlloc_2816_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2816_, 0, v___x_2813_);
lean_ctor_set(v_reuseFailAlloc_2816_, 1, v_trace_2755_);
lean_ctor_set(v_reuseFailAlloc_2816_, 2, v_buildTime_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2816_, sizeof(void*)*3 + 1, v_wantsRebuild_2753_);
lean_ctor_set_uint8(v_reuseFailAlloc_2816_, sizeof(void*)*3 + 2, v_canceled_2754_);
v___x_2815_ = v_reuseFailAlloc_2816_;
goto v_reusejp_2814_;
}
v_reusejp_2814_:
{
lean_ctor_set_uint8(v___x_2815_, sizeof(void*)*3, v___x_2761_);
v_a_2767_ = v___x_2776_;
v_a_2768_ = v___x_2815_;
goto v___jp_2766_;
}
}
}
}
else
{
lean_object* v_a_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; lean_object* v___x_2822_; lean_object* v___x_2823_; lean_object* v___x_2825_; 
lean_dec(v_a_2774_);
lean_dec_ref(v___x_2763_);
v_a_2819_ = lean_ctor_get(v___x_2780_, 0);
lean_inc(v_a_2819_);
lean_dec_ref_known(v___x_2780_, 1);
v___x_2820_ = lean_io_error_to_string(v_a_2819_);
v___x_2821_ = 3;
v___x_2822_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2822_, 0, v___x_2820_);
lean_ctor_set_uint8(v___x_2822_, sizeof(void*)*1, v___x_2821_);
v___x_2823_ = lean_array_push(v_a_2775_, v___x_2822_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v___x_2823_);
v___x_2825_ = v___x_2758_;
goto v_reusejp_2824_;
}
else
{
lean_object* v_reuseFailAlloc_2826_; 
v_reuseFailAlloc_2826_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2826_, 0, v___x_2823_);
lean_ctor_set(v_reuseFailAlloc_2826_, 1, v_trace_2755_);
lean_ctor_set(v_reuseFailAlloc_2826_, 2, v_buildTime_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2826_, sizeof(void*)*3 + 1, v_wantsRebuild_2753_);
lean_ctor_set_uint8(v_reuseFailAlloc_2826_, sizeof(void*)*3 + 2, v_canceled_2754_);
v___x_2825_ = v_reuseFailAlloc_2826_;
goto v_reusejp_2824_;
}
v_reusejp_2824_:
{
lean_ctor_set_uint8(v___x_2825_, sizeof(void*)*3, v___x_2761_);
v_a_2767_ = v___x_2776_;
v_a_2768_ = v___x_2825_;
goto v___jp_2766_;
}
}
}
else
{
lean_object* v_a_2827_; lean_object* v_a_2828_; lean_object* v___x_2830_; 
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_traceFile_2729_);
lean_dec_ref(v_depTrace_2728_);
v_a_2827_ = lean_ctor_get(v___x_2773_, 0);
lean_inc(v_a_2827_);
v_a_2828_ = lean_ctor_get(v___x_2773_, 1);
lean_inc(v_a_2828_);
lean_dec_ref_known(v___x_2773_, 2);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v_a_2828_);
v___x_2830_ = v___x_2758_;
goto v_reusejp_2829_;
}
else
{
lean_object* v_reuseFailAlloc_2831_; 
v_reuseFailAlloc_2831_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2831_, 0, v_a_2828_);
lean_ctor_set(v_reuseFailAlloc_2831_, 1, v_trace_2755_);
lean_ctor_set(v_reuseFailAlloc_2831_, 2, v_buildTime_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2831_, sizeof(void*)*3 + 1, v_wantsRebuild_2753_);
lean_ctor_set_uint8(v_reuseFailAlloc_2831_, sizeof(void*)*3 + 2, v_canceled_2754_);
v___x_2830_ = v_reuseFailAlloc_2831_;
goto v_reusejp_2829_;
}
v_reusejp_2829_:
{
lean_ctor_set_uint8(v___x_2830_, sizeof(void*)*3, v___x_2761_);
v_a_2767_ = v_a_2827_;
v_a_2768_ = v___x_2830_;
goto v___jp_2766_;
}
}
v___jp_2766_:
{
lean_object* v___x_2769_; lean_object* v___x_2770_; lean_object* v_a_2771_; 
v___x_2769_ = lean_box(0);
v___x_2770_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___lam__0(v___x_2765_, v___x_2769_, v_a_2768_);
lean_dec(v___x_2765_);
v_a_2771_ = lean_ctor_get(v___x_2770_, 1);
lean_inc(v_a_2771_);
lean_dec_ref(v___x_2770_);
v_a_2735_ = v_a_2767_;
v_a_2736_ = v_a_2771_;
goto v___jp_2734_;
}
}
else
{
lean_object* v_a_2832_; lean_object* v___x_2833_; uint8_t v___x_2834_; lean_object* v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2839_; 
lean_dec_ref(v___x_2763_);
lean_dec_ref(v_traceFile_2729_);
lean_dec_ref(v_depTrace_2728_);
lean_dec_ref(v_archiveFile_2726_);
lean_dec_ref(v_url_2725_);
v_a_2832_ = lean_ctor_get(v___x_2764_, 0);
lean_inc(v_a_2832_);
lean_dec_ref_known(v___x_2764_, 1);
v___x_2833_ = lean_io_error_to_string(v_a_2832_);
v___x_2834_ = 3;
v___x_2835_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2835_, 0, v___x_2833_);
lean_ctor_set_uint8(v___x_2835_, sizeof(void*)*1, v___x_2834_);
v___x_2836_ = lean_array_get_size(v_log_2751_);
v___x_2837_ = lean_array_push(v_log_2751_, v___x_2835_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v___x_2837_);
v___x_2839_ = v___x_2758_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2841_; 
v_reuseFailAlloc_2841_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2841_, 0, v___x_2837_);
lean_ctor_set(v_reuseFailAlloc_2841_, 1, v_trace_2755_);
lean_ctor_set(v_reuseFailAlloc_2841_, 2, v_buildTime_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2841_, sizeof(void*)*3 + 1, v_wantsRebuild_2753_);
lean_ctor_set_uint8(v_reuseFailAlloc_2841_, sizeof(void*)*3 + 2, v_canceled_2754_);
v___x_2839_ = v_reuseFailAlloc_2841_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
lean_object* v___x_2840_; 
lean_ctor_set_uint8(v___x_2839_, sizeof(void*)*3, v___x_2761_);
v___x_2840_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2840_, 0, v___x_2836_);
lean_ctor_set(v___x_2840_, 1, v___x_2839_);
return v___x_2840_;
}
}
}
else
{
uint8_t v___x_2842_; 
lean_dec_ref(v_archiveFile_2726_);
lean_dec_ref(v_url_2725_);
v___x_2842_ = l_System_FilePath_pathExists(v_traceFile_2729_);
lean_dec_ref(v_traceFile_2729_);
if (v___x_2842_ == 0)
{
lean_dec_ref(v___x_2763_);
lean_del_object(v___x_2758_);
lean_dec_ref(v_depTrace_2728_);
v_log_2739_ = v_log_2751_;
v_action_2740_ = v___x_2761_;
v_wantsRebuild_2741_ = v_noBuild_2760_;
v_canceled_2742_ = v_canceled_2754_;
v_trace_2743_ = v_trace_2755_;
v_buildTime_2744_ = v_buildTime_2756_;
goto v___jp_2738_;
}
else
{
lean_object* v___x_2843_; lean_object* v___x_2844_; lean_object* v___x_2845_; lean_object* v___x_2846_; 
v___x_2843_ = lean_box(0);
v___x_2844_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__0));
v___x_2845_ = l___private_Lake_Build_Common_0__Lake_BuildMetadata_ofBuildCore(v_depTrace_2728_, v___x_2843_, v___x_2844_);
v___x_2846_ = l_Lake_BuildMetadata_writeFile(v___x_2763_, v___x_2845_);
if (lean_obj_tag(v___x_2846_) == 0)
{
lean_dec_ref_known(v___x_2846_, 1);
lean_del_object(v___x_2758_);
v_log_2739_ = v_log_2751_;
v_action_2740_ = v___x_2761_;
v_wantsRebuild_2741_ = v_noBuild_2760_;
v_canceled_2742_ = v_canceled_2754_;
v_trace_2743_ = v_trace_2755_;
v_buildTime_2744_ = v_buildTime_2756_;
goto v___jp_2738_;
}
else
{
lean_object* v_a_2847_; lean_object* v___x_2848_; uint8_t v___x_2849_; lean_object* v___x_2850_; lean_object* v___x_2851_; lean_object* v___x_2852_; lean_object* v___x_2854_; 
v_a_2847_ = lean_ctor_get(v___x_2846_, 0);
lean_inc(v_a_2847_);
lean_dec_ref_known(v___x_2846_, 1);
v___x_2848_ = lean_io_error_to_string(v_a_2847_);
v___x_2849_ = 3;
v___x_2850_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_2850_, 0, v___x_2848_);
lean_ctor_set_uint8(v___x_2850_, sizeof(void*)*1, v___x_2849_);
v___x_2851_ = lean_array_get_size(v_log_2751_);
v___x_2852_ = lean_array_push(v_log_2751_, v___x_2850_);
if (v_isShared_2759_ == 0)
{
lean_ctor_set(v___x_2758_, 0, v___x_2852_);
v___x_2854_ = v___x_2758_;
goto v_reusejp_2853_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v___x_2852_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_trace_2755_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_buildTime_2756_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*3 + 2, v_canceled_2754_);
v___x_2854_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2853_;
}
v_reusejp_2853_:
{
lean_object* v___x_2855_; 
lean_ctor_set_uint8(v___x_2854_, sizeof(void*)*3, v___x_2761_);
lean_ctor_set_uint8(v___x_2854_, sizeof(void*)*3 + 1, v_noBuild_2760_);
v___x_2855_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2855_, 0, v___x_2851_);
lean_ctor_set(v___x_2855_, 1, v___x_2854_);
return v___x_2855_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg___boxed(lean_object* v_url_2858_, lean_object* v_archiveFile_2859_, lean_object* v_headers_2860_, lean_object* v_depTrace_2861_, lean_object* v_traceFile_2862_, lean_object* v_action_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_){
_start:
{
uint8_t v_action_boxed_2867_; lean_object* v_res_2868_; 
v_action_boxed_2867_ = lean_unbox(v_action_2863_);
v_res_2868_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(v_url_2858_, v_archiveFile_2859_, v_headers_2860_, v_depTrace_2861_, v_traceFile_2862_, v_action_boxed_2867_, v_a_2864_, v_a_2865_);
lean_dec_ref(v_a_2864_);
lean_dec_ref(v_headers_2860_);
return v_res_2868_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1(lean_object* v_url_2869_, lean_object* v_archiveFile_2870_, lean_object* v_headers_2871_, lean_object* v_a_2872_, lean_object* v_depTrace_2873_, lean_object* v_traceFile_2874_, uint8_t v_action_2875_, lean_object* v_a_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_){
_start:
{
lean_object* v___x_2882_; 
v___x_2882_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(v_url_2869_, v_archiveFile_2870_, v_headers_2871_, v_depTrace_2873_, v_traceFile_2874_, v_action_2875_, v_a_2879_, v_a_2880_);
return v___x_2882_;
}
}
LEAN_EXPORT lean_object* l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___boxed(lean_object* v_url_2883_, lean_object* v_archiveFile_2884_, lean_object* v_headers_2885_, lean_object* v_a_2886_, lean_object* v_depTrace_2887_, lean_object* v_traceFile_2888_, lean_object* v_action_2889_, lean_object* v_a_2890_, lean_object* v_a_2891_, lean_object* v_a_2892_, lean_object* v_a_2893_, lean_object* v_a_2894_, lean_object* v_a_2895_){
_start:
{
uint8_t v_action_boxed_2896_; lean_object* v_res_2897_; 
v_action_boxed_2896_ = lean_unbox(v_action_2889_);
v_res_2897_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1(v_url_2883_, v_archiveFile_2884_, v_headers_2885_, v_a_2886_, v_depTrace_2887_, v_traceFile_2888_, v_action_boxed_2896_, v_a_2890_, v_a_2891_, v_a_2892_, v_a_2893_, v_a_2894_);
lean_dec_ref(v_a_2893_);
lean_dec_ref(v_a_2892_);
lean_dec(v_a_2891_);
lean_dec(v_a_2890_);
lean_dec_ref(v_a_2886_);
lean_dec_ref(v_headers_2885_);
return v_res_2897_;
}
}
LEAN_EXPORT uint8_t l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(lean_object* v_info_2898_, lean_object* v_self_2899_){
_start:
{
lean_object* v___x_2901_; 
v___x_2901_ = lean_io_metadata(v_info_2898_);
if (lean_obj_tag(v___x_2901_) == 0)
{
lean_object* v_a_2902_; lean_object* v_modified_2903_; uint8_t v___x_2904_; 
v_a_2902_ = lean_ctor_get(v___x_2901_, 0);
lean_inc(v_a_2902_);
lean_dec_ref_known(v___x_2901_, 1);
v_modified_2903_ = lean_ctor_get(v_a_2902_, 1);
lean_inc_ref(v_modified_2903_);
lean_dec(v_a_2902_);
v___x_2904_ = l_IO_FS_instOrdSystemTime_ord(v_self_2899_, v_modified_2903_);
lean_dec_ref(v_modified_2903_);
if (v___x_2904_ == 0)
{
uint8_t v___x_2905_; 
v___x_2905_ = 1;
return v___x_2905_;
}
else
{
uint8_t v___x_2906_; 
v___x_2906_ = 0;
return v___x_2906_;
}
}
else
{
uint8_t v___x_2907_; 
lean_dec_ref_known(v___x_2901_, 1);
v___x_2907_ = 0;
return v___x_2907_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1___boxed(lean_object* v_info_2908_, lean_object* v_self_2909_, lean_object* v_a_2910_){
_start:
{
uint8_t v_res_2911_; lean_object* v_r_2912_; 
v_res_2911_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(v_info_2908_, v_self_2909_);
lean_dec_ref(v_self_2909_);
lean_dec_ref(v_info_2908_);
v_r_2912_ = lean_box(v_res_2911_);
return v_r_2912_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(lean_object* v_x_2913_, lean_object* v_x_2914_){
_start:
{
if (lean_obj_tag(v_x_2913_) == 0)
{
if (lean_obj_tag(v_x_2914_) == 0)
{
uint8_t v___x_2915_; 
v___x_2915_ = 1;
return v___x_2915_;
}
else
{
uint8_t v___x_2916_; 
v___x_2916_ = 0;
return v___x_2916_;
}
}
else
{
if (lean_obj_tag(v_x_2914_) == 0)
{
uint8_t v___x_2917_; 
v___x_2917_ = 0;
return v___x_2917_;
}
else
{
lean_object* v_val_2918_; lean_object* v_val_2919_; uint64_t v___x_2920_; uint64_t v___x_2921_; uint8_t v___x_2922_; 
v_val_2918_ = lean_ctor_get(v_x_2913_, 0);
v_val_2919_ = lean_ctor_get(v_x_2914_, 0);
v___x_2920_ = lean_unbox_uint64(v_val_2918_);
v___x_2921_ = lean_unbox_uint64(v_val_2919_);
v___x_2922_ = lean_uint64_dec_eq(v___x_2920_, v___x_2921_);
return v___x_2922_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2___boxed(lean_object* v_x_2923_, lean_object* v_x_2924_){
_start:
{
uint8_t v_res_2925_; lean_object* v_r_2926_; 
v_res_2925_ = l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(v_x_2923_, v_x_2924_);
lean_dec(v_x_2924_);
lean_dec(v_x_2923_);
v_r_2926_ = lean_box(v_res_2925_);
return v_r_2926_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(lean_object* v_info_2927_, lean_object* v_depTrace_2928_, lean_object* v_depHash_2929_, lean_object* v_oldTrace_2930_, lean_object* v_a_2931_, lean_object* v_a_2932_){
_start:
{
uint64_t v_hash_2934_; lean_object* v___x_2935_; lean_object* v___x_2936_; uint8_t v___x_2937_; 
v_hash_2934_ = lean_ctor_get_uint64(v_depTrace_2928_, sizeof(void*)*3);
v___x_2935_ = lean_box_uint64(v_hash_2934_);
v___x_2936_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2936_, 0, v___x_2935_);
v___x_2937_ = l_instBEqOption_beq___at___00__private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0_spec__2(v___x_2936_, v_depHash_2929_);
lean_dec_ref_known(v___x_2936_, 1);
if (v___x_2937_ == 0)
{
lean_object* v_toBuildConfig_2938_; uint8_t v_oldMode_2939_; 
v_toBuildConfig_2938_ = lean_ctor_get(v_a_2931_, 0);
v_oldMode_2939_ = lean_ctor_get_uint8(v_toBuildConfig_2938_, sizeof(void*)*6);
if (v_oldMode_2939_ == 0)
{
uint8_t v___x_2940_; lean_object* v___x_2941_; lean_object* v___x_2942_; 
v___x_2940_ = 0;
v___x_2941_ = lean_box(v___x_2940_);
v___x_2942_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2942_, 0, v___x_2941_);
lean_ctor_set(v___x_2942_, 1, v_a_2932_);
return v___x_2942_;
}
else
{
uint8_t v___x_2943_; 
v___x_2943_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(v_info_2927_, v_oldTrace_2930_);
if (v___x_2943_ == 0)
{
uint8_t v___x_2944_; lean_object* v___x_2945_; lean_object* v___x_2946_; 
v___x_2944_ = 0;
v___x_2945_ = lean_box(v___x_2944_);
v___x_2946_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2946_, 0, v___x_2945_);
lean_ctor_set(v___x_2946_, 1, v_a_2932_);
return v___x_2946_;
}
else
{
uint8_t v___x_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v___x_2947_ = 1;
v___x_2948_ = lean_box(v___x_2947_);
v___x_2949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v_a_2932_);
return v___x_2949_;
}
}
}
else
{
uint8_t v___x_2950_; 
v___x_2950_ = l_System_FilePath_pathExists(v_info_2927_);
if (v___x_2950_ == 0)
{
uint8_t v___x_2951_; lean_object* v___x_2952_; lean_object* v___x_2953_; 
v___x_2951_ = 0;
v___x_2952_ = lean_box(v___x_2951_);
v___x_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2953_, 0, v___x_2952_);
lean_ctor_set(v___x_2953_, 1, v_a_2932_);
return v___x_2953_;
}
else
{
uint8_t v___x_2954_; lean_object* v___x_2955_; lean_object* v___x_2956_; 
v___x_2954_ = 2;
v___x_2955_ = lean_box(v___x_2954_);
v___x_2956_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2956_, 0, v___x_2955_);
lean_ctor_set(v___x_2956_, 1, v_a_2932_);
return v___x_2956_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg___boxed(lean_object* v_info_2957_, lean_object* v_depTrace_2958_, lean_object* v_depHash_2959_, lean_object* v_oldTrace_2960_, lean_object* v_a_2961_, lean_object* v_a_2962_, lean_object* v_a_2963_){
_start:
{
lean_object* v_res_2964_; 
v_res_2964_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(v_info_2957_, v_depTrace_2958_, v_depHash_2959_, v_oldTrace_2960_, v_a_2961_, v_a_2962_);
lean_dec_ref(v_a_2961_);
lean_dec_ref(v_oldTrace_2960_);
lean_dec(v_depHash_2959_);
lean_dec_ref(v_depTrace_2958_);
lean_dec_ref(v_info_2957_);
return v_res_2964_;
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(lean_object* v_a_2965_, lean_object* v_info_2966_, lean_object* v_depTrace_2967_, lean_object* v_savedTrace_2968_, lean_object* v_oldTrace_2969_, lean_object* v_a_2970_, lean_object* v_a_2971_, lean_object* v_a_2972_, lean_object* v_a_2973_, lean_object* v_a_2974_){
_start:
{
if (lean_obj_tag(v_savedTrace_2968_) == 2)
{
lean_object* v_data_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_3027_; 
v_data_2976_ = lean_ctor_get(v_savedTrace_2968_, 0);
v_isSharedCheck_3027_ = !lean_is_exclusive(v_savedTrace_2968_);
if (v_isSharedCheck_3027_ == 0)
{
v___x_2978_ = v_savedTrace_2968_;
v_isShared_2979_ = v_isSharedCheck_3027_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_data_2976_);
lean_dec(v_savedTrace_2968_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_3027_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
uint64_t v_depHash_2980_; lean_object* v_log_2981_; lean_object* v___x_2982_; lean_object* v___x_2984_; 
v_depHash_2980_ = lean_ctor_get_uint64(v_data_2976_, sizeof(void*)*3);
v_log_2981_ = lean_ctor_get(v_data_2976_, 2);
lean_inc_ref(v_log_2981_);
lean_dec_ref(v_data_2976_);
v___x_2982_ = lean_box_uint64(v_depHash_2980_);
if (v_isShared_2979_ == 0)
{
lean_ctor_set_tag(v___x_2978_, 1);
lean_ctor_set(v___x_2978_, 0, v___x_2982_);
v___x_2984_ = v___x_2978_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v___x_2982_);
v___x_2984_ = v_reuseFailAlloc_3026_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
lean_object* v___x_2985_; lean_object* v_a_2986_; lean_object* v_a_2987_; lean_object* v___x_2989_; uint8_t v_isShared_2990_; uint8_t v_isSharedCheck_3025_; 
v___x_2985_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(v_info_2966_, v_depTrace_2967_, v___x_2984_, v_oldTrace_2969_, v_a_2973_, v_a_2974_);
lean_dec_ref(v___x_2984_);
v_a_2986_ = lean_ctor_get(v___x_2985_, 0);
v_a_2987_ = lean_ctor_get(v___x_2985_, 1);
v_isSharedCheck_3025_ = !lean_is_exclusive(v___x_2985_);
if (v_isSharedCheck_3025_ == 0)
{
v___x_2989_ = v___x_2985_;
v_isShared_2990_ = v_isSharedCheck_3025_;
goto v_resetjp_2988_;
}
else
{
lean_inc(v_a_2987_);
lean_inc(v_a_2986_);
lean_dec(v___x_2985_);
v___x_2989_ = lean_box(0);
v_isShared_2990_ = v_isSharedCheck_3025_;
goto v_resetjp_2988_;
}
v_resetjp_2988_:
{
lean_object* v___y_2992_; lean_object* v___x_2996_; lean_object* v___x_2997_; uint8_t v___x_2998_; 
v___x_2996_ = lean_obj_tag_nat(v_a_2986_);
v___x_2997_ = lean_unsigned_to_nat(0u);
v___x_2998_ = lean_nat_dec_eq(v___x_2996_, v___x_2997_);
if (v___x_2998_ == 0)
{
lean_object* v_log_2999_; uint8_t v_action_3000_; uint8_t v_wantsRebuild_3001_; uint8_t v_canceled_3002_; lean_object* v_trace_3003_; lean_object* v_buildTime_3004_; lean_object* v___x_3006_; uint8_t v_isShared_3007_; uint8_t v_isSharedCheck_3024_; 
v_log_2999_ = lean_ctor_get(v_a_2987_, 0);
v_action_3000_ = lean_ctor_get_uint8(v_a_2987_, sizeof(void*)*3);
v_wantsRebuild_3001_ = lean_ctor_get_uint8(v_a_2987_, sizeof(void*)*3 + 1);
v_canceled_3002_ = lean_ctor_get_uint8(v_a_2987_, sizeof(void*)*3 + 2);
v_trace_3003_ = lean_ctor_get(v_a_2987_, 1);
v_buildTime_3004_ = lean_ctor_get(v_a_2987_, 2);
v_isSharedCheck_3024_ = !lean_is_exclusive(v_a_2987_);
if (v_isSharedCheck_3024_ == 0)
{
v___x_3006_ = v_a_2987_;
v_isShared_3007_ = v_isSharedCheck_3024_;
goto v_resetjp_3005_;
}
else
{
lean_inc(v_buildTime_3004_);
lean_inc(v_trace_3003_);
lean_inc(v_log_2999_);
lean_dec(v_a_2987_);
v___x_3006_ = lean_box(0);
v_isShared_3007_ = v_isSharedCheck_3024_;
goto v_resetjp_3005_;
}
v_resetjp_3005_:
{
uint8_t v___x_3008_; uint8_t v___x_3009_; lean_object* v___x_3011_; 
v___x_3008_ = 2;
v___x_3009_ = l_Lake_JobAction_merge(v_action_3000_, v___x_3008_);
if (v_isShared_3007_ == 0)
{
v___x_3011_ = v___x_3006_;
goto v_reusejp_3010_;
}
else
{
lean_object* v_reuseFailAlloc_3023_; 
v_reuseFailAlloc_3023_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3023_, 0, v_log_2999_);
lean_ctor_set(v_reuseFailAlloc_3023_, 1, v_trace_3003_);
lean_ctor_set(v_reuseFailAlloc_3023_, 2, v_buildTime_3004_);
lean_ctor_set_uint8(v_reuseFailAlloc_3023_, sizeof(void*)*3 + 1, v_wantsRebuild_3001_);
lean_ctor_set_uint8(v_reuseFailAlloc_3023_, sizeof(void*)*3 + 2, v_canceled_3002_);
v___x_3011_ = v_reuseFailAlloc_3023_;
goto v_reusejp_3010_;
}
v_reusejp_3010_:
{
lean_object* v___x_3012_; 
lean_ctor_set_uint8(v___x_3011_, sizeof(void*)*3, v___x_3009_);
v___x_3012_ = l___private_Lake_Build_Common_0__Lake_SavedTrace_replayIfUpToDate_x27_replay(v_log_2981_, v_a_2965_, v_a_2970_, v_a_2971_, v_a_2972_, v_a_2973_, v___x_3011_);
lean_dec_ref(v_log_2981_);
if (lean_obj_tag(v___x_3012_) == 0)
{
lean_object* v_a_3013_; 
v_a_3013_ = lean_ctor_get(v___x_3012_, 1);
lean_inc(v_a_3013_);
lean_dec_ref_known(v___x_3012_, 2);
v___y_2992_ = v_a_3013_;
goto v___jp_2991_;
}
else
{
lean_object* v_a_3014_; lean_object* v_a_3015_; lean_object* v___x_3017_; uint8_t v_isShared_3018_; uint8_t v_isSharedCheck_3022_; 
lean_del_object(v___x_2989_);
lean_dec(v_a_2986_);
v_a_3014_ = lean_ctor_get(v___x_3012_, 0);
v_a_3015_ = lean_ctor_get(v___x_3012_, 1);
v_isSharedCheck_3022_ = !lean_is_exclusive(v___x_3012_);
if (v_isSharedCheck_3022_ == 0)
{
v___x_3017_ = v___x_3012_;
v_isShared_3018_ = v_isSharedCheck_3022_;
goto v_resetjp_3016_;
}
else
{
lean_inc(v_a_3015_);
lean_inc(v_a_3014_);
lean_dec(v___x_3012_);
v___x_3017_ = lean_box(0);
v_isShared_3018_ = v_isSharedCheck_3022_;
goto v_resetjp_3016_;
}
v_resetjp_3016_:
{
lean_object* v___x_3020_; 
if (v_isShared_3018_ == 0)
{
v___x_3020_ = v___x_3017_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3021_; 
v_reuseFailAlloc_3021_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3021_, 0, v_a_3014_);
lean_ctor_set(v_reuseFailAlloc_3021_, 1, v_a_3015_);
v___x_3020_ = v_reuseFailAlloc_3021_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
return v___x_3020_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_log_2981_);
v___y_2992_ = v_a_2987_;
goto v___jp_2991_;
}
v___jp_2991_:
{
lean_object* v___x_2994_; 
if (v_isShared_2990_ == 0)
{
lean_ctor_set(v___x_2989_, 1, v___y_2992_);
v___x_2994_ = v___x_2989_;
goto v_reusejp_2993_;
}
else
{
lean_object* v_reuseFailAlloc_2995_; 
v_reuseFailAlloc_2995_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2995_, 0, v_a_2986_);
lean_ctor_set(v_reuseFailAlloc_2995_, 1, v___y_2992_);
v___x_2994_ = v_reuseFailAlloc_2995_;
goto v_reusejp_2993_;
}
v_reusejp_2993_:
{
return v___x_2994_;
}
}
}
}
}
}
else
{
lean_object* v_toBuildConfig_3028_; uint8_t v_oldMode_3029_; 
lean_dec(v_savedTrace_2968_);
v_toBuildConfig_3028_ = lean_ctor_get(v_a_2973_, 0);
v_oldMode_3029_ = lean_ctor_get_uint8(v_toBuildConfig_3028_, sizeof(void*)*6);
if (v_oldMode_3029_ == 0)
{
uint8_t v___x_3030_; lean_object* v___x_3031_; lean_object* v___x_3032_; 
v___x_3030_ = 0;
v___x_3031_ = lean_box(v___x_3030_);
v___x_3032_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3032_, 0, v___x_3031_);
lean_ctor_set(v___x_3032_, 1, v_a_2974_);
return v___x_3032_;
}
else
{
uint8_t v___x_3033_; 
v___x_3033_ = l_Lake_MTime_checkUpToDate___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__1(v_info_2966_, v_oldTrace_2969_);
if (v___x_3033_ == 0)
{
uint8_t v___x_3034_; lean_object* v___x_3035_; lean_object* v___x_3036_; 
v___x_3034_ = 0;
v___x_3035_ = lean_box(v___x_3034_);
v___x_3036_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3036_, 0, v___x_3035_);
lean_ctor_set(v___x_3036_, 1, v_a_2974_);
return v___x_3036_;
}
else
{
uint8_t v___x_3037_; lean_object* v___x_3038_; lean_object* v___x_3039_; 
v___x_3037_ = 1;
v___x_3038_ = lean_box(v___x_3037_);
v___x_3039_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3039_, 0, v___x_3038_);
lean_ctor_set(v___x_3039_, 1, v_a_2974_);
return v___x_3039_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0___boxed(lean_object* v_a_3040_, lean_object* v_info_3041_, lean_object* v_depTrace_3042_, lean_object* v_savedTrace_3043_, lean_object* v_oldTrace_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_){
_start:
{
lean_object* v_res_3051_; 
v_res_3051_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(v_a_3040_, v_info_3041_, v_depTrace_3042_, v_savedTrace_3043_, v_oldTrace_3044_, v_a_3045_, v_a_3046_, v_a_3047_, v_a_3048_, v_a_3049_);
lean_dec_ref(v_a_3048_);
lean_dec_ref(v_a_3047_);
lean_dec(v_a_3046_);
lean_dec(v_a_3045_);
lean_dec_ref(v_oldTrace_3044_);
lean_dec_ref(v_depTrace_3042_);
lean_dec_ref(v_info_3041_);
lean_dec_ref(v_a_3040_);
return v_res_3051_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2(void){
_start:
{
lean_object* v___x_3054_; lean_object* v___x_3055_; 
v___x_3054_ = lean_unsigned_to_nat(0u);
v___x_3055_ = lean_nat_to_int(v___x_3054_);
return v___x_3055_;
}
}
static lean_object* _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3(void){
_start:
{
uint32_t v___x_3056_; lean_object* v___x_3057_; lean_object* v___x_3058_; 
v___x_3056_ = 0;
v___x_3057_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2, &l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2_once, _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__2);
v___x_3058_ = lean_alloc_ctor(0, 1, 4);
lean_ctor_set(v___x_3058_, 0, v___x_3057_);
lean_ctor_set_uint32(v___x_3058_, sizeof(void*)*1, v___x_3056_);
return v___x_3058_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(lean_object* v_self_3059_, lean_object* v_url_3060_, lean_object* v_archiveFile_3061_, lean_object* v_headers_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_){
_start:
{
lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; lean_object* v___y_3074_; uint8_t v___y_3075_; uint8_t v___y_3076_; uint8_t v___y_3077_; uint8_t v_a_3103_; lean_object* v_a_3104_; lean_object* v_a_3120_; lean_object* v_a_3121_; lean_object* v_log_3123_; uint8_t v_action_3124_; uint8_t v_wantsRebuild_3125_; uint8_t v_canceled_3126_; lean_object* v_trace_3127_; lean_object* v_buildTime_3128_; lean_object* v___x_3130_; uint8_t v_isShared_3131_; uint8_t v_isSharedCheck_3167_; 
v_log_3123_ = lean_ctor_get(v_a_3068_, 0);
v_action_3124_ = lean_ctor_get_uint8(v_a_3068_, sizeof(void*)*3);
v_wantsRebuild_3125_ = lean_ctor_get_uint8(v_a_3068_, sizeof(void*)*3 + 1);
v_canceled_3126_ = lean_ctor_get_uint8(v_a_3068_, sizeof(void*)*3 + 2);
v_trace_3127_ = lean_ctor_get(v_a_3068_, 1);
v_buildTime_3128_ = lean_ctor_get(v_a_3068_, 2);
v_isSharedCheck_3167_ = !lean_is_exclusive(v_a_3068_);
if (v_isSharedCheck_3167_ == 0)
{
v___x_3130_ = v_a_3068_;
v_isShared_3131_ = v_isSharedCheck_3167_;
goto v_resetjp_3129_;
}
else
{
lean_inc(v_buildTime_3128_);
lean_inc(v_trace_3127_);
lean_inc(v_log_3123_);
lean_dec(v_a_3068_);
v___x_3130_ = lean_box(0);
v_isShared_3131_ = v_isSharedCheck_3167_;
goto v_resetjp_3129_;
}
v___jp_3070_:
{
uint8_t v___x_3078_; uint8_t v___x_3079_; uint8_t v___x_3080_; lean_object* v___x_3081_; 
v___x_3078_ = 1;
v___x_3079_ = 3;
v___x_3080_ = l_Lake_JobAction_merge(v___y_3075_, v___x_3079_);
v___x_3081_ = l_Lake_untar(v_archiveFile_3061_, v___y_3072_, v___x_3078_, v___y_3073_);
if (lean_obj_tag(v___x_3081_) == 0)
{
lean_object* v_a_3082_; lean_object* v_a_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3091_; 
v_a_3082_ = lean_ctor_get(v___x_3081_, 0);
v_a_3083_ = lean_ctor_get(v___x_3081_, 1);
v_isSharedCheck_3091_ = !lean_is_exclusive(v___x_3081_);
if (v_isSharedCheck_3091_ == 0)
{
v___x_3085_ = v___x_3081_;
v_isShared_3086_ = v_isSharedCheck_3091_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_a_3083_);
lean_inc(v_a_3082_);
lean_dec(v___x_3081_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3091_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v___x_3087_; lean_object* v___x_3089_; 
v___x_3087_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3087_, 0, v_a_3083_);
lean_ctor_set(v___x_3087_, 1, v___y_3074_);
lean_ctor_set(v___x_3087_, 2, v___y_3071_);
lean_ctor_set_uint8(v___x_3087_, sizeof(void*)*3, v___x_3080_);
lean_ctor_set_uint8(v___x_3087_, sizeof(void*)*3 + 1, v___y_3077_);
lean_ctor_set_uint8(v___x_3087_, sizeof(void*)*3 + 2, v___y_3076_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 1, v___x_3087_);
v___x_3089_ = v___x_3085_;
goto v_reusejp_3088_;
}
else
{
lean_object* v_reuseFailAlloc_3090_; 
v_reuseFailAlloc_3090_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3090_, 0, v_a_3082_);
lean_ctor_set(v_reuseFailAlloc_3090_, 1, v___x_3087_);
v___x_3089_ = v_reuseFailAlloc_3090_;
goto v_reusejp_3088_;
}
v_reusejp_3088_:
{
return v___x_3089_;
}
}
}
else
{
lean_object* v_a_3092_; lean_object* v_a_3093_; lean_object* v___x_3095_; uint8_t v_isShared_3096_; uint8_t v_isSharedCheck_3101_; 
v_a_3092_ = lean_ctor_get(v___x_3081_, 0);
v_a_3093_ = lean_ctor_get(v___x_3081_, 1);
v_isSharedCheck_3101_ = !lean_is_exclusive(v___x_3081_);
if (v_isSharedCheck_3101_ == 0)
{
v___x_3095_ = v___x_3081_;
v_isShared_3096_ = v_isSharedCheck_3101_;
goto v_resetjp_3094_;
}
else
{
lean_inc(v_a_3093_);
lean_inc(v_a_3092_);
lean_dec(v___x_3081_);
v___x_3095_ = lean_box(0);
v_isShared_3096_ = v_isSharedCheck_3101_;
goto v_resetjp_3094_;
}
v_resetjp_3094_:
{
lean_object* v___x_3097_; lean_object* v___x_3099_; 
v___x_3097_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_3097_, 0, v_a_3093_);
lean_ctor_set(v___x_3097_, 1, v___y_3074_);
lean_ctor_set(v___x_3097_, 2, v___y_3071_);
lean_ctor_set_uint8(v___x_3097_, sizeof(void*)*3, v___x_3080_);
lean_ctor_set_uint8(v___x_3097_, sizeof(void*)*3 + 1, v___y_3077_);
lean_ctor_set_uint8(v___x_3097_, sizeof(void*)*3 + 2, v___y_3076_);
if (v_isShared_3096_ == 0)
{
lean_ctor_set(v___x_3095_, 1, v___x_3097_);
v___x_3099_ = v___x_3095_;
goto v_reusejp_3098_;
}
else
{
lean_object* v_reuseFailAlloc_3100_; 
v_reuseFailAlloc_3100_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3100_, 0, v_a_3092_);
lean_ctor_set(v_reuseFailAlloc_3100_, 1, v___x_3097_);
v___x_3099_ = v_reuseFailAlloc_3100_;
goto v_reusejp_3098_;
}
v_reusejp_3098_:
{
return v___x_3099_;
}
}
}
}
v___jp_3102_:
{
lean_object* v_config_3105_; lean_object* v_dir_3106_; lean_object* v_buildDir_3107_; lean_object* v_log_3108_; uint8_t v_action_3109_; uint8_t v_wantsRebuild_3110_; uint8_t v_canceled_3111_; lean_object* v_trace_3112_; lean_object* v_buildTime_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; uint8_t v___x_3116_; 
v_config_3105_ = lean_ctor_get(v_self_3059_, 6);
lean_inc_ref(v_config_3105_);
v_dir_3106_ = lean_ctor_get(v_self_3059_, 4);
lean_inc_ref(v_dir_3106_);
lean_dec_ref(v_self_3059_);
v_buildDir_3107_ = lean_ctor_get(v_config_3105_, 5);
lean_inc_ref(v_buildDir_3107_);
lean_dec_ref(v_config_3105_);
v_log_3108_ = lean_ctor_get(v_a_3104_, 0);
v_action_3109_ = lean_ctor_get_uint8(v_a_3104_, sizeof(void*)*3);
v_wantsRebuild_3110_ = lean_ctor_get_uint8(v_a_3104_, sizeof(void*)*3 + 1);
v_canceled_3111_ = lean_ctor_get_uint8(v_a_3104_, sizeof(void*)*3 + 2);
v_trace_3112_ = lean_ctor_get(v_a_3104_, 1);
v_buildTime_3113_ = lean_ctor_get(v_a_3104_, 2);
v___x_3114_ = l_System_FilePath_normalize(v_buildDir_3107_);
v___x_3115_ = l_Lake_joinRelative(v_dir_3106_, v___x_3114_);
v___x_3116_ = l_System_FilePath_pathExists(v___x_3115_);
if (v_a_3103_ == 0)
{
lean_inc(v_buildTime_3113_);
lean_inc_ref(v_trace_3112_);
lean_inc_ref(v_log_3108_);
lean_dec_ref(v_a_3104_);
v___y_3071_ = v_buildTime_3113_;
v___y_3072_ = v___x_3115_;
v___y_3073_ = v_log_3108_;
v___y_3074_ = v_trace_3112_;
v___y_3075_ = v_action_3109_;
v___y_3076_ = v_canceled_3111_;
v___y_3077_ = v_wantsRebuild_3110_;
goto v___jp_3070_;
}
else
{
if (v___x_3116_ == 0)
{
lean_inc(v_buildTime_3113_);
lean_inc_ref(v_trace_3112_);
lean_inc_ref(v_log_3108_);
lean_dec_ref(v_a_3104_);
v___y_3071_ = v_buildTime_3113_;
v___y_3072_ = v___x_3115_;
v___y_3073_ = v_log_3108_;
v___y_3074_ = v_trace_3112_;
v___y_3075_ = v_action_3109_;
v___y_3076_ = v_canceled_3111_;
v___y_3077_ = v_wantsRebuild_3110_;
goto v___jp_3070_;
}
else
{
lean_object* v___x_3117_; lean_object* v___x_3118_; 
lean_dec_ref(v___x_3115_);
lean_dec_ref(v_archiveFile_3061_);
v___x_3117_ = lean_box(0);
v___x_3118_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3118_, 0, v___x_3117_);
lean_ctor_set(v___x_3118_, 1, v_a_3104_);
return v___x_3118_;
}
}
}
v___jp_3119_:
{
lean_object* v___x_3122_; 
v___x_3122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3122_, 0, v_a_3120_);
lean_ctor_set(v___x_3122_, 1, v_a_3121_);
return v___x_3122_;
}
v_resetjp_3129_:
{
uint64_t v___x_3132_; uint64_t v___x_3133_; uint64_t v_depTrace_3134_; lean_object* v___x_3135_; lean_object* v_traceFile_3136_; lean_object* v___x_3137_; lean_object* v___x_3138_; lean_object* v___x_3139_; lean_object* v___x_3140_; lean_object* v___x_3141_; uint8_t v___x_3142_; lean_object* v___x_3143_; 
v___x_3132_ = l_Lake_Hash_nil;
v___x_3133_ = lean_string_hash(v_url_3060_);
v_depTrace_3134_ = lean_uint64_mix_hash(v___x_3132_, v___x_3133_);
v___x_3135_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__0));
lean_inc_ref(v_archiveFile_3061_);
v_traceFile_3136_ = l_System_FilePath_addExtension(v_archiveFile_3061_, v___x_3135_);
v___x_3137_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__1));
v___x_3138_ = lean_box(0);
v___x_3139_ = lean_unsigned_to_nat(0u);
v___x_3140_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___closed__3);
v___x_3141_ = lean_alloc_ctor(0, 3, 8);
lean_ctor_set(v___x_3141_, 0, v___x_3137_);
lean_ctor_set(v___x_3141_, 1, v___x_3138_);
lean_ctor_set(v___x_3141_, 2, v___x_3140_);
lean_ctor_set_uint64(v___x_3141_, sizeof(void*)*3, v_depTrace_3134_);
v___x_3142_ = 4;
lean_inc_ref(v_traceFile_3136_);
v___x_3143_ = l_Lake_readTraceFile(v_traceFile_3136_, v_log_3123_);
if (lean_obj_tag(v___x_3143_) == 0)
{
lean_object* v_a_3144_; lean_object* v_a_3145_; lean_object* v___x_3147_; 
v_a_3144_ = lean_ctor_get(v___x_3143_, 0);
lean_inc(v_a_3144_);
v_a_3145_ = lean_ctor_get(v___x_3143_, 1);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3143_, 2);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 0, v_a_3145_);
v___x_3147_ = v___x_3130_;
goto v_reusejp_3146_;
}
else
{
lean_object* v_reuseFailAlloc_3161_; 
v_reuseFailAlloc_3161_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3161_, 0, v_a_3145_);
lean_ctor_set(v_reuseFailAlloc_3161_, 1, v_trace_3127_);
lean_ctor_set(v_reuseFailAlloc_3161_, 2, v_buildTime_3128_);
lean_ctor_set_uint8(v_reuseFailAlloc_3161_, sizeof(void*)*3, v_action_3124_);
lean_ctor_set_uint8(v_reuseFailAlloc_3161_, sizeof(void*)*3 + 1, v_wantsRebuild_3125_);
lean_ctor_set_uint8(v_reuseFailAlloc_3161_, sizeof(void*)*3 + 2, v_canceled_3126_);
v___x_3147_ = v_reuseFailAlloc_3161_;
goto v_reusejp_3146_;
}
v_reusejp_3146_:
{
lean_object* v___x_3148_; 
v___x_3148_ = l_Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0(v_a_3063_, v_archiveFile_3061_, v___x_3141_, v_a_3144_, v___x_3140_, v_a_3064_, v_a_3065_, v_a_3066_, v_a_3067_, v___x_3147_);
if (lean_obj_tag(v___x_3148_) == 0)
{
lean_object* v_a_3149_; lean_object* v_a_3150_; lean_object* v___x_3151_; uint8_t v___x_3152_; 
v_a_3149_ = lean_ctor_get(v___x_3148_, 0);
lean_inc(v_a_3149_);
v_a_3150_ = lean_ctor_get(v___x_3148_, 1);
lean_inc(v_a_3150_);
lean_dec_ref_known(v___x_3148_, 2);
v___x_3151_ = lean_obj_tag_nat(v_a_3149_);
lean_dec(v_a_3149_);
v___x_3152_ = lean_nat_dec_eq(v___x_3151_, v___x_3139_);
if (v___x_3152_ == 0)
{
uint8_t v___x_3153_; 
lean_dec_ref_known(v___x_3141_, 3);
lean_dec_ref(v_traceFile_3136_);
lean_dec_ref(v_url_3060_);
v___x_3153_ = 1;
v_a_3103_ = v___x_3153_;
v_a_3104_ = v_a_3150_;
goto v___jp_3102_;
}
else
{
uint8_t v___x_3154_; lean_object* v___x_3155_; 
v___x_3154_ = 0;
lean_inc_ref(v_archiveFile_3061_);
v___x_3155_ = l_Lake_buildAction___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__1___redArg(v_url_3060_, v_archiveFile_3061_, v_headers_3062_, v___x_3141_, v_traceFile_3136_, v___x_3142_, v_a_3067_, v_a_3150_);
if (lean_obj_tag(v___x_3155_) == 0)
{
lean_object* v_a_3156_; 
v_a_3156_ = lean_ctor_get(v___x_3155_, 1);
lean_inc(v_a_3156_);
lean_dec_ref_known(v___x_3155_, 2);
v_a_3103_ = v___x_3154_;
v_a_3104_ = v_a_3156_;
goto v___jp_3102_;
}
else
{
lean_object* v_a_3157_; lean_object* v_a_3158_; 
lean_dec_ref(v_archiveFile_3061_);
lean_dec_ref(v_self_3059_);
v_a_3157_ = lean_ctor_get(v___x_3155_, 0);
lean_inc(v_a_3157_);
v_a_3158_ = lean_ctor_get(v___x_3155_, 1);
lean_inc(v_a_3158_);
lean_dec_ref_known(v___x_3155_, 2);
v_a_3120_ = v_a_3157_;
v_a_3121_ = v_a_3158_;
goto v___jp_3119_;
}
}
}
else
{
lean_object* v_a_3159_; lean_object* v_a_3160_; 
lean_dec_ref_known(v___x_3141_, 3);
lean_dec_ref(v_traceFile_3136_);
lean_dec_ref(v_archiveFile_3061_);
lean_dec_ref(v_url_3060_);
lean_dec_ref(v_self_3059_);
v_a_3159_ = lean_ctor_get(v___x_3148_, 0);
lean_inc(v_a_3159_);
v_a_3160_ = lean_ctor_get(v___x_3148_, 1);
lean_inc(v_a_3160_);
lean_dec_ref_known(v___x_3148_, 2);
v_a_3120_ = v_a_3159_;
v_a_3121_ = v_a_3160_;
goto v___jp_3119_;
}
}
}
else
{
lean_object* v_a_3162_; lean_object* v_a_3163_; lean_object* v___x_3165_; 
lean_dec_ref_known(v___x_3141_, 3);
lean_dec_ref(v_traceFile_3136_);
lean_dec_ref(v_archiveFile_3061_);
lean_dec_ref(v_url_3060_);
lean_dec_ref(v_self_3059_);
v_a_3162_ = lean_ctor_get(v___x_3143_, 0);
lean_inc(v_a_3162_);
v_a_3163_ = lean_ctor_get(v___x_3143_, 1);
lean_inc(v_a_3163_);
lean_dec_ref_known(v___x_3143_, 2);
if (v_isShared_3131_ == 0)
{
lean_ctor_set(v___x_3130_, 0, v_a_3163_);
v___x_3165_ = v___x_3130_;
goto v_reusejp_3164_;
}
else
{
lean_object* v_reuseFailAlloc_3166_; 
v_reuseFailAlloc_3166_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3166_, 0, v_a_3163_);
lean_ctor_set(v_reuseFailAlloc_3166_, 1, v_trace_3127_);
lean_ctor_set(v_reuseFailAlloc_3166_, 2, v_buildTime_3128_);
lean_ctor_set_uint8(v_reuseFailAlloc_3166_, sizeof(void*)*3, v_action_3124_);
lean_ctor_set_uint8(v_reuseFailAlloc_3166_, sizeof(void*)*3 + 1, v_wantsRebuild_3125_);
lean_ctor_set_uint8(v_reuseFailAlloc_3166_, sizeof(void*)*3 + 2, v_canceled_3126_);
v___x_3165_ = v_reuseFailAlloc_3166_;
goto v_reusejp_3164_;
}
v_reusejp_3164_:
{
v_a_3120_ = v_a_3162_;
v_a_3121_ = v___x_3165_;
goto v___jp_3119_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive___boxed(lean_object* v_self_3168_, lean_object* v_url_3169_, lean_object* v_archiveFile_3170_, lean_object* v_headers_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_){
_start:
{
lean_object* v_res_3179_; 
v_res_3179_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_self_3168_, v_url_3169_, v_archiveFile_3170_, v_headers_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_, v_a_3176_, v_a_3177_);
lean_dec_ref(v_a_3176_);
lean_dec_ref(v_a_3175_);
lean_dec(v_a_3174_);
lean_dec(v_a_3173_);
lean_dec_ref(v_a_3172_);
lean_dec_ref(v_headers_3171_);
return v_res_3179_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0(lean_object* v_a_3180_, lean_object* v_info_3181_, lean_object* v_depTrace_3182_, lean_object* v_depHash_3183_, lean_object* v_oldTrace_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_, lean_object* v_a_3188_, lean_object* v_a_3189_){
_start:
{
lean_object* v___x_3191_; 
v___x_3191_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___redArg(v_info_3181_, v_depTrace_3182_, v_depHash_3183_, v_oldTrace_3184_, v_a_3188_, v_a_3189_);
return v___x_3191_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0___boxed(lean_object* v_a_3192_, lean_object* v_info_3193_, lean_object* v_depTrace_3194_, lean_object* v_depHash_3195_, lean_object* v_oldTrace_3196_, lean_object* v_a_3197_, lean_object* v_a_3198_, lean_object* v_a_3199_, lean_object* v_a_3200_, lean_object* v_a_3201_, lean_object* v_a_3202_){
_start:
{
lean_object* v_res_3203_; 
v_res_3203_ = l___private_Lake_Build_Common_0__Lake_checkHashUpToDate_x27___at___00Lake_SavedTrace_replayIfUpToDate_x27___at___00__private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive_spec__0_spec__0(v_a_3192_, v_info_3193_, v_depTrace_3194_, v_depHash_3195_, v_oldTrace_3196_, v_a_3197_, v_a_3198_, v_a_3199_, v_a_3200_, v_a_3201_);
lean_dec_ref(v_a_3200_);
lean_dec_ref(v_a_3199_);
lean_dec(v_a_3198_);
lean_dec(v_a_3197_);
lean_dec_ref(v_oldTrace_3196_);
lean_dec(v_depHash_3195_);
lean_dec_ref(v_depTrace_3194_);
lean_dec_ref(v_info_3193_);
lean_dec_ref(v_a_3192_);
return v_res_3203_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0(lean_object* v_getUrl_3204_, lean_object* v_pkg_3205_, lean_object* v_archiveFile_3206_, lean_object* v_headers_3207_, lean_object* v___y_3208_, lean_object* v___y_3209_, lean_object* v___y_3210_, lean_object* v___y_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_){
_start:
{
uint8_t v_r_3216_; lean_object* v___y_3217_; lean_object* v_a_3221_; lean_object* v___x_3238_; 
lean_inc_ref(v___y_3212_);
lean_inc_ref(v___y_3211_);
lean_inc(v___y_3210_);
lean_inc(v___y_3209_);
lean_inc_ref(v___y_3208_);
lean_inc_ref(v_pkg_3205_);
v___x_3238_ = lean_apply_8(v_getUrl_3204_, v_pkg_3205_, v___y_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v___y_3213_, lean_box(0));
if (lean_obj_tag(v___x_3238_) == 0)
{
lean_object* v_a_3239_; lean_object* v_a_3240_; lean_object* v___x_3241_; lean_object* v___x_3242_; 
v_a_3239_ = lean_ctor_get(v___x_3238_, 0);
lean_inc(v_a_3239_);
v_a_3240_ = lean_ctor_get(v___x_3238_, 1);
lean_inc(v_a_3240_);
lean_dec_ref_known(v___x_3238_, 2);
lean_inc_ref(v_pkg_3205_);
v___x_3241_ = lean_apply_1(v_archiveFile_3206_, v_pkg_3205_);
v___x_3242_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_pkg_3205_, v_a_3239_, v___x_3241_, v_headers_3207_, v___y_3208_, v___y_3209_, v___y_3210_, v___y_3211_, v___y_3212_, v_a_3240_);
lean_dec_ref(v___y_3208_);
if (lean_obj_tag(v___x_3242_) == 0)
{
lean_object* v_a_3243_; uint8_t v___x_3244_; 
v_a_3243_ = lean_ctor_get(v___x_3242_, 1);
lean_inc(v_a_3243_);
lean_dec_ref_known(v___x_3242_, 2);
v___x_3244_ = 1;
v_r_3216_ = v___x_3244_;
v___y_3217_ = v_a_3243_;
goto v___jp_3215_;
}
else
{
lean_object* v_a_3245_; 
v_a_3245_ = lean_ctor_get(v___x_3242_, 1);
lean_inc(v_a_3245_);
lean_dec_ref_known(v___x_3242_, 2);
v_a_3221_ = v_a_3245_;
goto v___jp_3220_;
}
}
else
{
lean_object* v_a_3246_; 
lean_dec_ref(v___y_3208_);
lean_dec_ref(v_archiveFile_3206_);
lean_dec_ref(v_pkg_3205_);
v_a_3246_ = lean_ctor_get(v___x_3238_, 1);
lean_inc(v_a_3246_);
lean_dec_ref_known(v___x_3238_, 2);
v_a_3221_ = v_a_3246_;
goto v___jp_3220_;
}
v___jp_3215_:
{
lean_object* v___x_3218_; lean_object* v___x_3219_; 
v___x_3218_ = lean_box(v_r_3216_);
v___x_3219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3219_, 0, v___x_3218_);
lean_ctor_set(v___x_3219_, 1, v___y_3217_);
return v___x_3219_;
}
v___jp_3220_:
{
lean_object* v_log_3222_; uint8_t v_action_3223_; uint8_t v_wantsRebuild_3224_; uint8_t v_canceled_3225_; lean_object* v_trace_3226_; lean_object* v_buildTime_3227_; lean_object* v___x_3229_; uint8_t v_isShared_3230_; uint8_t v_isSharedCheck_3237_; 
v_log_3222_ = lean_ctor_get(v_a_3221_, 0);
v_action_3223_ = lean_ctor_get_uint8(v_a_3221_, sizeof(void*)*3);
v_wantsRebuild_3224_ = lean_ctor_get_uint8(v_a_3221_, sizeof(void*)*3 + 1);
v_canceled_3225_ = lean_ctor_get_uint8(v_a_3221_, sizeof(void*)*3 + 2);
v_trace_3226_ = lean_ctor_get(v_a_3221_, 1);
v_buildTime_3227_ = lean_ctor_get(v_a_3221_, 2);
v_isSharedCheck_3237_ = !lean_is_exclusive(v_a_3221_);
if (v_isSharedCheck_3237_ == 0)
{
v___x_3229_ = v_a_3221_;
v_isShared_3230_ = v_isSharedCheck_3237_;
goto v_resetjp_3228_;
}
else
{
lean_inc(v_buildTime_3227_);
lean_inc(v_trace_3226_);
lean_inc(v_log_3222_);
lean_dec(v_a_3221_);
v___x_3229_ = lean_box(0);
v_isShared_3230_ = v_isSharedCheck_3237_;
goto v_resetjp_3228_;
}
v_resetjp_3228_:
{
uint8_t v___x_3231_; uint8_t v___x_3232_; lean_object* v___x_3234_; 
v___x_3231_ = 4;
v___x_3232_ = l_Lake_JobAction_merge(v_action_3223_, v___x_3231_);
if (v_isShared_3230_ == 0)
{
v___x_3234_ = v___x_3229_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3236_; 
v_reuseFailAlloc_3236_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3236_, 0, v_log_3222_);
lean_ctor_set(v_reuseFailAlloc_3236_, 1, v_trace_3226_);
lean_ctor_set(v_reuseFailAlloc_3236_, 2, v_buildTime_3227_);
lean_ctor_set_uint8(v_reuseFailAlloc_3236_, sizeof(void*)*3 + 1, v_wantsRebuild_3224_);
lean_ctor_set_uint8(v_reuseFailAlloc_3236_, sizeof(void*)*3 + 2, v_canceled_3225_);
v___x_3234_ = v_reuseFailAlloc_3236_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
uint8_t v___x_3235_; 
lean_ctor_set_uint8(v___x_3234_, sizeof(void*)*3, v___x_3232_);
v___x_3235_ = 0;
v_r_3216_ = v___x_3235_;
v___y_3217_ = v___x_3234_;
goto v___jp_3215_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0___boxed(lean_object* v_getUrl_3247_, lean_object* v_pkg_3248_, lean_object* v_archiveFile_3249_, lean_object* v_headers_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_){
_start:
{
lean_object* v_res_3258_; 
v_res_3258_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0(v_getUrl_3247_, v_pkg_3248_, v_archiveFile_3249_, v_headers_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_);
lean_dec_ref(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec(v___y_3253_);
lean_dec(v___y_3252_);
lean_dec_ref(v_headers_3250_);
return v_res_3258_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1(lean_object* v_getUrl_3259_, lean_object* v_archiveFile_3260_, lean_object* v_headers_3261_, lean_object* v_facet_3262_, lean_object* v___x_3263_, lean_object* v_pkg_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_){
_start:
{
lean_object* v_baseName_3272_; lean_object* v___f_3273_; uint8_t v___x_3274_; lean_object* v___x_3275_; lean_object* v___x_3276_; lean_object* v___x_3277_; lean_object* v___x_3278_; lean_object* v___x_3279_; lean_object* v___x_3280_; lean_object* v___x_3281_; lean_object* v___x_3282_; lean_object* v___x_3283_; lean_object* v___x_3284_; lean_object* v___x_3285_; lean_object* v___x_3286_; 
v_baseName_3272_ = lean_ctor_get(v_pkg_3264_, 1);
lean_inc(v_baseName_3272_);
v___f_3273_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__0___boxed), 11, 4);
lean_closure_set(v___f_3273_, 0, v_getUrl_3259_);
lean_closure_set(v___f_3273_, 1, v_pkg_3264_);
lean_closure_set(v___f_3273_, 2, v_archiveFile_3260_);
lean_closure_set(v___f_3273_, 3, v_headers_3261_);
v___x_3274_ = 1;
v___x_3275_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3272_, v___x_3274_);
v___x_3276_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3277_ = lean_string_append(v___x_3275_, v___x_3276_);
v___x_3278_ = l_Lake_Name_eraseHead(v_facet_3262_);
v___x_3279_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3278_, v___x_3274_);
v___x_3280_ = lean_string_append(v___x_3277_, v___x_3279_);
lean_dec_ref(v___x_3279_);
v___x_3281_ = lean_unsigned_to_nat(0u);
v___x_3282_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_3263_);
v___x_3283_ = lean_alloc_closure((void*)(l_Lake_Job_async___boxed), 12, 5);
lean_closure_set(v___x_3283_, 0, lean_box(0));
lean_closure_set(v___x_3283_, 1, v___x_3263_);
lean_closure_set(v___x_3283_, 2, v___f_3273_);
lean_closure_set(v___x_3283_, 3, v___x_3281_);
lean_closure_set(v___x_3283_, 4, v___x_3282_);
v___x_3284_ = lean_alloc_closure((void*)(l_Lake_JobM_runSpawnM___boxed), 9, 2);
lean_closure_set(v___x_3284_, 0, lean_box(0));
lean_closure_set(v___x_3284_, 1, v___x_3283_);
v___x_3285_ = lean_alloc_closure((void*)(l_Lake_FetchM_runJobM___boxed), 9, 2);
lean_closure_set(v___x_3285_, 0, lean_box(0));
lean_closure_set(v___x_3285_, 1, v___x_3284_);
v___x_3286_ = l_Lake_ensureJob___redArg(v___x_3263_, v___x_3285_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_, v___y_3270_);
if (lean_obj_tag(v___x_3286_) == 0)
{
lean_object* v_a_3287_; lean_object* v_a_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3311_; 
v_a_3287_ = lean_ctor_get(v___x_3286_, 0);
v_a_3288_ = lean_ctor_get(v___x_3286_, 1);
v_isSharedCheck_3311_ = !lean_is_exclusive(v___x_3286_);
if (v_isSharedCheck_3311_ == 0)
{
v___x_3290_ = v___x_3286_;
v_isShared_3291_ = v_isSharedCheck_3311_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_a_3288_);
lean_inc(v_a_3287_);
lean_dec(v___x_3286_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3311_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
lean_object* v_task_3292_; lean_object* v_kind_3293_; lean_object* v___x_3295_; uint8_t v_isShared_3296_; uint8_t v_isSharedCheck_3309_; 
v_task_3292_ = lean_ctor_get(v_a_3287_, 0);
v_kind_3293_ = lean_ctor_get(v_a_3287_, 1);
v_isSharedCheck_3309_ = !lean_is_exclusive(v_a_3287_);
if (v_isSharedCheck_3309_ == 0)
{
lean_object* v_unused_3310_; 
v_unused_3310_ = lean_ctor_get(v_a_3287_, 2);
lean_dec(v_unused_3310_);
v___x_3295_ = v_a_3287_;
v_isShared_3296_ = v_isSharedCheck_3309_;
goto v_resetjp_3294_;
}
else
{
lean_inc(v_kind_3293_);
lean_inc(v_task_3292_);
lean_dec(v_a_3287_);
v___x_3295_ = lean_box(0);
v_isShared_3296_ = v_isSharedCheck_3309_;
goto v_resetjp_3294_;
}
v_resetjp_3294_:
{
lean_object* v_registeredJobs_3297_; lean_object* v_job_3299_; 
v_registeredJobs_3297_ = lean_ctor_get(v___y_3269_, 4);
if (v_isShared_3296_ == 0)
{
lean_ctor_set(v___x_3295_, 2, v___x_3280_);
v_job_3299_ = v___x_3295_;
goto v_reusejp_3298_;
}
else
{
lean_object* v_reuseFailAlloc_3308_; 
v_reuseFailAlloc_3308_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3308_, 0, v_task_3292_);
lean_ctor_set(v_reuseFailAlloc_3308_, 1, v_kind_3293_);
lean_ctor_set(v_reuseFailAlloc_3308_, 2, v___x_3280_);
v_job_3299_ = v_reuseFailAlloc_3308_;
goto v_reusejp_3298_;
}
v_reusejp_3298_:
{
lean_object* v___x_3300_; lean_object* v___x_3301_; lean_object* v___x_3302_; lean_object* v___x_3303_; lean_object* v___x_3304_; lean_object* v___x_3306_; 
lean_ctor_set_uint8(v_job_3299_, sizeof(void*)*3, v___x_3274_);
v___x_3300_ = lean_st_ref_take(v_registeredJobs_3297_);
lean_inc_ref(v_job_3299_);
v___x_3301_ = l_Lake_Job_toOpaque___redArg(v_job_3299_);
v___x_3302_ = lean_array_push(v___x_3300_, v___x_3301_);
v___x_3303_ = lean_st_ref_put(v_registeredJobs_3297_, v___x_3302_);
v___x_3304_ = l_Lake_Job_renew___redArg(v_job_3299_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 0, v___x_3304_);
v___x_3306_ = v___x_3290_;
goto v_reusejp_3305_;
}
else
{
lean_object* v_reuseFailAlloc_3307_; 
v_reuseFailAlloc_3307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3307_, 0, v___x_3304_);
lean_ctor_set(v_reuseFailAlloc_3307_, 1, v_a_3288_);
v___x_3306_ = v_reuseFailAlloc_3307_;
goto v_reusejp_3305_;
}
v_reusejp_3305_:
{
return v___x_3306_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3280_);
return v___x_3286_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed(lean_object* v_getUrl_3312_, lean_object* v_archiveFile_3313_, lean_object* v_headers_3314_, lean_object* v_facet_3315_, lean_object* v___x_3316_, lean_object* v_pkg_3317_, lean_object* v___y_3318_, lean_object* v___y_3319_, lean_object* v___y_3320_, lean_object* v___y_3321_, lean_object* v___y_3322_, lean_object* v___y_3323_, lean_object* v___y_3324_){
_start:
{
lean_object* v_res_3325_; 
v_res_3325_ = l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1(v_getUrl_3312_, v_archiveFile_3313_, v_headers_3314_, v_facet_3315_, v___x_3316_, v_pkg_3317_, v___y_3318_, v___y_3319_, v___y_3320_, v___y_3321_, v___y_3322_, v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec_ref(v___y_3321_);
lean_dec(v___y_3320_);
lean_dec(v___y_3319_);
return v_res_3325_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg(lean_object* v_facet_3326_, lean_object* v_archiveFile_3327_, lean_object* v_getUrl_3328_, lean_object* v_headers_3329_){
_start:
{
lean_object* v___x_3330_; lean_object* v___f_3331_; lean_object* v___x_3332_; uint8_t v___x_3333_; lean_object* v___x_3334_; lean_object* v___x_3335_; 
v___x_3330_ = l_Lake_instDataKindBool;
v___f_3331_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed), 13, 5);
lean_closure_set(v___f_3331_, 0, v_getUrl_3328_);
lean_closure_set(v___f_3331_, 1, v_archiveFile_3327_);
lean_closure_set(v___f_3331_, 2, v_headers_3329_);
lean_closure_set(v___f_3331_, 3, v_facet_3326_);
lean_closure_set(v___f_3331_, 4, v___x_3330_);
v___x_3332_ = l_Lake_Package_keyword;
v___x_3333_ = 1;
v___x_3334_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_3335_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3335_, 0, v___x_3332_);
lean_ctor_set(v___x_3335_, 1, v___f_3331_);
lean_ctor_set(v___x_3335_, 2, v___x_3330_);
lean_ctor_set(v___x_3335_, 3, v___x_3334_);
lean_ctor_set_uint8(v___x_3335_, sizeof(void*)*4, v___x_3333_);
lean_ctor_set_uint8(v___x_3335_, sizeof(void*)*4 + 1, v___x_3333_);
return v___x_3335_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig(lean_object* v_facet_3336_, lean_object* v_archiveFile_3337_, lean_object* v_getUrl_3338_, lean_object* v_headers_3339_, lean_object* v_inst_3340_){
_start:
{
lean_object* v___x_3341_; lean_object* v___f_3342_; lean_object* v___x_3343_; uint8_t v___x_3344_; lean_object* v___x_3345_; lean_object* v___x_3346_; 
v___x_3341_ = l_Lake_instDataKindBool;
v___f_3342_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildArchiveFacetConfig___redArg___lam__1___boxed), 13, 5);
lean_closure_set(v___f_3342_, 0, v_getUrl_3338_);
lean_closure_set(v___f_3342_, 1, v_archiveFile_3337_);
lean_closure_set(v___f_3342_, 2, v_headers_3339_);
lean_closure_set(v___f_3342_, 3, v_facet_3336_);
lean_closure_set(v___f_3342_, 4, v___x_3341_);
v___x_3343_ = l_Lake_Package_keyword;
v___x_3344_ = 1;
v___x_3345_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkOptBuildCacheFacetConfig___redArg___closed__3));
v___x_3346_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3346_, 0, v___x_3343_);
lean_ctor_set(v___x_3346_, 1, v___f_3342_);
lean_ctor_set(v___x_3346_, 2, v___x_3341_);
lean_ctor_set(v___x_3346_, 3, v___x_3345_);
lean_ctor_set_uint8(v___x_3346_, sizeof(void*)*4, v___x_3344_);
lean_ctor_set_uint8(v___x_3346_, sizeof(void*)*4 + 1, v___x_3344_);
return v___x_3346_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0(lean_object* v_what_3348_, lean_object* v_baseName_3349_, lean_object* v_optFacet_3350_, uint8_t v_success_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_){
_start:
{
lean_object* v_a_3360_; lean_object* v_a_3361_; 
if (v_success_3351_ == 0)
{
lean_object* v_toBuildConfig_3383_; uint8_t v_verbosity_3384_; lean_object* v___x_3385_; lean_object* v___x_3386_; lean_object* v___x_3387_; uint8_t v___x_3388_; 
v_toBuildConfig_3383_ = lean_ctor_get(v___y_3356_, 0);
v_verbosity_3384_ = lean_ctor_get_uint8(v_toBuildConfig_3383_, sizeof(void*)*6 + 4);
v___x_3385_ = lean_box(v_verbosity_3384_);
v___x_3386_ = lean_obj_tag_nat(v___x_3385_);
lean_dec(v___x_3385_);
v___x_3387_ = lean_unsigned_to_nat(2u);
v___x_3388_ = lean_nat_dec_eq(v___x_3386_, v___x_3387_);
if (v___x_3388_ == 0)
{
lean_object* v___x_3389_; 
lean_dec(v_optFacet_3350_);
lean_dec(v_baseName_3349_);
v___x_3389_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3360_ = v___x_3389_;
v_a_3361_ = v___y_3357_;
goto v___jp_3359_;
}
else
{
lean_object* v___x_3390_; lean_object* v___x_3391_; lean_object* v___x_3392_; lean_object* v___x_3393_; lean_object* v___x_3394_; lean_object* v___x_3395_; lean_object* v___x_3396_; lean_object* v___x_3397_; lean_object* v___x_3398_; lean_object* v___x_3399_; 
v___x_3390_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3391_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3349_, v___x_3388_);
v___x_3392_ = lean_string_append(v___x_3390_, v___x_3391_);
lean_dec_ref(v___x_3391_);
v___x_3393_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3394_ = lean_string_append(v___x_3392_, v___x_3393_);
v___x_3395_ = l_Lake_Name_eraseHead(v_optFacet_3350_);
v___x_3396_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3395_, v___x_3388_);
v___x_3397_ = lean_string_append(v___x_3394_, v___x_3396_);
lean_dec_ref(v___x_3396_);
v___x_3398_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3399_ = lean_string_append(v___x_3397_, v___x_3398_);
v_a_3360_ = v___x_3399_;
v_a_3361_ = v___y_3357_;
goto v___jp_3359_;
}
}
else
{
lean_object* v___x_3400_; lean_object* v___x_3401_; 
lean_dec(v_optFacet_3350_);
lean_dec(v_baseName_3349_);
v___x_3400_ = lean_box(0);
v___x_3401_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3401_, 0, v___x_3400_);
lean_ctor_set(v___x_3401_, 1, v___y_3357_);
return v___x_3401_;
}
v___jp_3359_:
{
lean_object* v_log_3362_; uint8_t v_action_3363_; uint8_t v_wantsRebuild_3364_; uint8_t v_canceled_3365_; lean_object* v_trace_3366_; lean_object* v_buildTime_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3382_; 
v_log_3362_ = lean_ctor_get(v_a_3361_, 0);
v_action_3363_ = lean_ctor_get_uint8(v_a_3361_, sizeof(void*)*3);
v_wantsRebuild_3364_ = lean_ctor_get_uint8(v_a_3361_, sizeof(void*)*3 + 1);
v_canceled_3365_ = lean_ctor_get_uint8(v_a_3361_, sizeof(void*)*3 + 2);
v_trace_3366_ = lean_ctor_get(v_a_3361_, 1);
v_buildTime_3367_ = lean_ctor_get(v_a_3361_, 2);
v_isSharedCheck_3382_ = !lean_is_exclusive(v_a_3361_);
if (v_isSharedCheck_3382_ == 0)
{
v___x_3369_ = v_a_3361_;
v_isShared_3370_ = v_isSharedCheck_3382_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_buildTime_3367_);
lean_inc(v_trace_3366_);
lean_inc(v_log_3362_);
lean_dec(v_a_3361_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3382_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3371_; lean_object* v___x_3372_; lean_object* v___x_3373_; uint8_t v___x_3374_; lean_object* v___x_3375_; lean_object* v___x_3376_; lean_object* v___x_3377_; lean_object* v___x_3379_; 
v___x_3371_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___closed__0));
v___x_3372_ = lean_string_append(v___x_3371_, v_what_3348_);
v___x_3373_ = lean_string_append(v___x_3372_, v_a_3360_);
lean_dec_ref(v_a_3360_);
v___x_3374_ = 3;
v___x_3375_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3375_, 0, v___x_3373_);
lean_ctor_set_uint8(v___x_3375_, sizeof(void*)*1, v___x_3374_);
v___x_3376_ = lean_array_get_size(v_log_3362_);
v___x_3377_ = lean_array_push(v_log_3362_, v___x_3375_);
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 0, v___x_3377_);
v___x_3379_ = v___x_3369_;
goto v_reusejp_3378_;
}
else
{
lean_object* v_reuseFailAlloc_3381_; 
v_reuseFailAlloc_3381_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3381_, 0, v___x_3377_);
lean_ctor_set(v_reuseFailAlloc_3381_, 1, v_trace_3366_);
lean_ctor_set(v_reuseFailAlloc_3381_, 2, v_buildTime_3367_);
lean_ctor_set_uint8(v_reuseFailAlloc_3381_, sizeof(void*)*3, v_action_3363_);
lean_ctor_set_uint8(v_reuseFailAlloc_3381_, sizeof(void*)*3 + 1, v_wantsRebuild_3364_);
lean_ctor_set_uint8(v_reuseFailAlloc_3381_, sizeof(void*)*3 + 2, v_canceled_3365_);
v___x_3379_ = v_reuseFailAlloc_3381_;
goto v_reusejp_3378_;
}
v_reusejp_3378_:
{
lean_object* v___x_3380_; 
v___x_3380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3380_, 0, v___x_3376_);
lean_ctor_set(v___x_3380_, 1, v___x_3379_);
return v___x_3380_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___boxed(lean_object* v_what_3402_, lean_object* v_baseName_3403_, lean_object* v_optFacet_3404_, lean_object* v_success_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_){
_start:
{
uint8_t v_success_boxed_3413_; lean_object* v_res_3414_; 
v_success_boxed_3413_ = lean_unbox(v_success_3405_);
v_res_3414_ = l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0(v_what_3402_, v_baseName_3403_, v_optFacet_3404_, v_success_boxed_3413_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_);
lean_dec_ref(v___y_3410_);
lean_dec_ref(v___y_3409_);
lean_dec(v___y_3408_);
lean_dec(v___y_3407_);
lean_dec_ref(v___y_3406_);
lean_dec_ref(v_what_3402_);
return v_res_3414_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1(lean_object* v___x_3415_, lean_object* v___x_3416_, lean_object* v___f_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_){
_start:
{
lean_object* v___x_3425_; 
lean_inc_ref(v___y_3418_);
lean_inc_ref(v___y_3422_);
lean_inc_ref(v___y_3421_);
lean_inc(v___y_3420_);
lean_inc(v___y_3419_);
v___x_3425_ = lean_apply_7(v___y_3418_, v___x_3415_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, v___y_3423_, lean_box(0));
if (lean_obj_tag(v___x_3425_) == 0)
{
lean_object* v_a_3426_; lean_object* v_a_3427_; lean_object* v___x_3429_; uint8_t v_isShared_3430_; uint8_t v_isSharedCheck_3438_; 
v_a_3426_ = lean_ctor_get(v___x_3425_, 0);
v_a_3427_ = lean_ctor_get(v___x_3425_, 1);
v_isSharedCheck_3438_ = !lean_is_exclusive(v___x_3425_);
if (v_isSharedCheck_3438_ == 0)
{
v___x_3429_ = v___x_3425_;
v_isShared_3430_ = v_isSharedCheck_3438_;
goto v_resetjp_3428_;
}
else
{
lean_inc(v_a_3427_);
lean_inc(v_a_3426_);
lean_dec(v___x_3425_);
v___x_3429_ = lean_box(0);
v_isShared_3430_ = v_isSharedCheck_3438_;
goto v_resetjp_3428_;
}
v_resetjp_3428_:
{
lean_object* v___x_3431_; uint8_t v___x_3432_; lean_object* v___x_3433_; lean_object* v___x_3434_; lean_object* v___x_3436_; 
v___x_3431_ = lean_unsigned_to_nat(0u);
v___x_3432_ = 0;
v___x_3433_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_3434_ = l_Lake_Job_mapM___redArg(v___x_3416_, v_a_3426_, v___f_3417_, v___x_3431_, v___x_3432_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, v___x_3433_);
if (v_isShared_3430_ == 0)
{
lean_ctor_set(v___x_3429_, 0, v___x_3434_);
v___x_3436_ = v___x_3429_;
goto v_reusejp_3435_;
}
else
{
lean_object* v_reuseFailAlloc_3437_; 
v_reuseFailAlloc_3437_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3437_, 0, v___x_3434_);
lean_ctor_set(v_reuseFailAlloc_3437_, 1, v_a_3427_);
v___x_3436_ = v_reuseFailAlloc_3437_;
goto v_reusejp_3435_;
}
v_reusejp_3435_:
{
return v___x_3436_;
}
}
}
else
{
lean_object* v_a_3439_; lean_object* v_a_3440_; lean_object* v___x_3442_; uint8_t v_isShared_3443_; uint8_t v_isSharedCheck_3447_; 
lean_dec_ref(v___y_3418_);
lean_dec_ref(v___f_3417_);
lean_dec(v___x_3416_);
v_a_3439_ = lean_ctor_get(v___x_3425_, 0);
v_a_3440_ = lean_ctor_get(v___x_3425_, 1);
v_isSharedCheck_3447_ = !lean_is_exclusive(v___x_3425_);
if (v_isSharedCheck_3447_ == 0)
{
v___x_3442_ = v___x_3425_;
v_isShared_3443_ = v_isSharedCheck_3447_;
goto v_resetjp_3441_;
}
else
{
lean_inc(v_a_3440_);
lean_inc(v_a_3439_);
lean_dec(v___x_3425_);
v___x_3442_ = lean_box(0);
v_isShared_3443_ = v_isSharedCheck_3447_;
goto v_resetjp_3441_;
}
v_resetjp_3441_:
{
lean_object* v___x_3445_; 
if (v_isShared_3443_ == 0)
{
v___x_3445_ = v___x_3442_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3446_; 
v_reuseFailAlloc_3446_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3446_, 0, v_a_3439_);
lean_ctor_set(v_reuseFailAlloc_3446_, 1, v_a_3440_);
v___x_3445_ = v_reuseFailAlloc_3446_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
return v___x_3445_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed(lean_object* v___x_3448_, lean_object* v___x_3449_, lean_object* v___f_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_, lean_object* v___y_3453_, lean_object* v___y_3454_, lean_object* v___y_3455_, lean_object* v___y_3456_, lean_object* v___y_3457_){
_start:
{
lean_object* v_res_3458_; 
v_res_3458_ = l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1(v___x_3448_, v___x_3449_, v___f_3450_, v___y_3451_, v___y_3452_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_);
lean_dec_ref(v___y_3455_);
lean_dec_ref(v___y_3454_);
lean_dec(v___y_3453_);
lean_dec(v___y_3452_);
return v_res_3458_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2(lean_object* v_what_3459_, lean_object* v_optFacet_3460_, lean_object* v_facet_3461_, lean_object* v___x_3462_, lean_object* v_pkg_3463_, lean_object* v___y_3464_, lean_object* v___y_3465_, lean_object* v___y_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_){
_start:
{
lean_object* v_baseName_3471_; lean_object* v_keyName_3472_; lean_object* v___f_3473_; uint8_t v___x_3474_; lean_object* v___x_3475_; lean_object* v___x_3476_; lean_object* v___x_3477_; lean_object* v___x_3478_; lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___x_3482_; lean_object* v___x_3483_; lean_object* v___f_3484_; uint8_t v___x_3485_; lean_object* v___x_3486_; 
v_baseName_3471_ = lean_ctor_get(v_pkg_3463_, 1);
v_keyName_3472_ = lean_ctor_get(v_pkg_3463_, 2);
lean_inc(v_optFacet_3460_);
lean_inc_n(v_baseName_3471_, 2);
v___f_3473_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__0___boxed), 11, 3);
lean_closure_set(v___f_3473_, 0, v_what_3459_);
lean_closure_set(v___f_3473_, 1, v_baseName_3471_);
lean_closure_set(v___f_3473_, 2, v_optFacet_3460_);
v___x_3474_ = 1;
v___x_3475_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3471_, v___x_3474_);
v___x_3476_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3477_ = lean_string_append(v___x_3475_, v___x_3476_);
v___x_3478_ = l_Lake_Name_eraseHead(v_facet_3461_);
v___x_3479_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3478_, v___x_3474_);
v___x_3480_ = lean_string_append(v___x_3477_, v___x_3479_);
lean_dec_ref(v___x_3479_);
lean_inc(v_keyName_3472_);
v___x_3481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3481_, 0, v_keyName_3472_);
v___x_3482_ = l_Lake_Package_keyword;
v___x_3483_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3483_, 0, v___x_3481_);
lean_ctor_set(v___x_3483_, 1, v___x_3482_);
lean_ctor_set(v___x_3483_, 2, v_pkg_3463_);
lean_ctor_set(v___x_3483_, 3, v_optFacet_3460_);
lean_inc(v___x_3462_);
v___f_3484_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3484_, 0, v___x_3483_);
lean_closure_set(v___f_3484_, 1, v___x_3462_);
lean_closure_set(v___f_3484_, 2, v___f_3473_);
v___x_3485_ = 0;
v___x_3486_ = l_Lake_ensureJob___redArg(v___x_3462_, v___f_3484_, v___y_3464_, v___y_3465_, v___y_3466_, v___y_3467_, v___y_3468_, v___y_3469_);
if (lean_obj_tag(v___x_3486_) == 0)
{
lean_object* v_a_3487_; lean_object* v_a_3488_; lean_object* v___x_3490_; uint8_t v_isShared_3491_; uint8_t v_isSharedCheck_3511_; 
v_a_3487_ = lean_ctor_get(v___x_3486_, 0);
v_a_3488_ = lean_ctor_get(v___x_3486_, 1);
v_isSharedCheck_3511_ = !lean_is_exclusive(v___x_3486_);
if (v_isSharedCheck_3511_ == 0)
{
v___x_3490_ = v___x_3486_;
v_isShared_3491_ = v_isSharedCheck_3511_;
goto v_resetjp_3489_;
}
else
{
lean_inc(v_a_3488_);
lean_inc(v_a_3487_);
lean_dec(v___x_3486_);
v___x_3490_ = lean_box(0);
v_isShared_3491_ = v_isSharedCheck_3511_;
goto v_resetjp_3489_;
}
v_resetjp_3489_:
{
lean_object* v_task_3492_; lean_object* v_kind_3493_; lean_object* v___x_3495_; uint8_t v_isShared_3496_; uint8_t v_isSharedCheck_3509_; 
v_task_3492_ = lean_ctor_get(v_a_3487_, 0);
v_kind_3493_ = lean_ctor_get(v_a_3487_, 1);
v_isSharedCheck_3509_ = !lean_is_exclusive(v_a_3487_);
if (v_isSharedCheck_3509_ == 0)
{
lean_object* v_unused_3510_; 
v_unused_3510_ = lean_ctor_get(v_a_3487_, 2);
lean_dec(v_unused_3510_);
v___x_3495_ = v_a_3487_;
v_isShared_3496_ = v_isSharedCheck_3509_;
goto v_resetjp_3494_;
}
else
{
lean_inc(v_kind_3493_);
lean_inc(v_task_3492_);
lean_dec(v_a_3487_);
v___x_3495_ = lean_box(0);
v_isShared_3496_ = v_isSharedCheck_3509_;
goto v_resetjp_3494_;
}
v_resetjp_3494_:
{
lean_object* v_registeredJobs_3497_; lean_object* v_job_3499_; 
v_registeredJobs_3497_ = lean_ctor_get(v___y_3468_, 4);
if (v_isShared_3496_ == 0)
{
lean_ctor_set(v___x_3495_, 2, v___x_3480_);
v_job_3499_ = v___x_3495_;
goto v_reusejp_3498_;
}
else
{
lean_object* v_reuseFailAlloc_3508_; 
v_reuseFailAlloc_3508_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3508_, 0, v_task_3492_);
lean_ctor_set(v_reuseFailAlloc_3508_, 1, v_kind_3493_);
lean_ctor_set(v_reuseFailAlloc_3508_, 2, v___x_3480_);
v_job_3499_ = v_reuseFailAlloc_3508_;
goto v_reusejp_3498_;
}
v_reusejp_3498_:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; lean_object* v___x_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3506_; 
lean_ctor_set_uint8(v_job_3499_, sizeof(void*)*3, v___x_3485_);
v___x_3500_ = lean_st_ref_take(v_registeredJobs_3497_);
lean_inc_ref(v_job_3499_);
v___x_3501_ = l_Lake_Job_toOpaque___redArg(v_job_3499_);
v___x_3502_ = lean_array_push(v___x_3500_, v___x_3501_);
v___x_3503_ = lean_st_ref_put(v_registeredJobs_3497_, v___x_3502_);
v___x_3504_ = l_Lake_Job_renew___redArg(v_job_3499_);
if (v_isShared_3491_ == 0)
{
lean_ctor_set(v___x_3490_, 0, v___x_3504_);
v___x_3506_ = v___x_3490_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3507_; 
v_reuseFailAlloc_3507_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3507_, 0, v___x_3504_);
lean_ctor_set(v_reuseFailAlloc_3507_, 1, v_a_3488_);
v___x_3506_ = v_reuseFailAlloc_3507_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
return v___x_3506_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3480_);
return v___x_3486_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed(lean_object* v_what_3512_, lean_object* v_optFacet_3513_, lean_object* v_facet_3514_, lean_object* v___x_3515_, lean_object* v_pkg_3516_, lean_object* v___y_3517_, lean_object* v___y_3518_, lean_object* v___y_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
lean_object* v_res_3524_; 
v_res_3524_ = l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2(v_what_3512_, v_optFacet_3513_, v_facet_3514_, v___x_3515_, v_pkg_3516_, v___y_3517_, v___y_3518_, v___y_3519_, v___y_3520_, v___y_3521_, v___y_3522_);
lean_dec_ref(v___y_3521_);
lean_dec_ref(v___y_3520_);
lean_dec(v___y_3519_);
lean_dec(v___y_3518_);
return v_res_3524_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg(lean_object* v_facet_3532_, lean_object* v_optFacet_3533_, lean_object* v_what_3534_){
_start:
{
lean_object* v___x_3535_; lean_object* v___f_3536_; lean_object* v___x_3537_; uint8_t v___x_3538_; lean_object* v___x_3539_; lean_object* v___x_3540_; 
v___x_3535_ = l_Lake_instDataKindUnit;
v___f_3536_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed), 12, 4);
lean_closure_set(v___f_3536_, 0, v_what_3534_);
lean_closure_set(v___f_3536_, 1, v_optFacet_3533_);
lean_closure_set(v___f_3536_, 2, v_facet_3532_);
lean_closure_set(v___f_3536_, 3, v___x_3535_);
v___x_3537_ = l_Lake_Package_keyword;
v___x_3538_ = 1;
v___x_3539_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3));
v___x_3540_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3540_, 0, v___x_3537_);
lean_ctor_set(v___x_3540_, 1, v___f_3536_);
lean_ctor_set(v___x_3540_, 2, v___x_3535_);
lean_ctor_set(v___x_3540_, 3, v___x_3539_);
lean_ctor_set_uint8(v___x_3540_, sizeof(void*)*4, v___x_3538_);
lean_ctor_set_uint8(v___x_3540_, sizeof(void*)*4 + 1, v___x_3538_);
return v___x_3540_;
}
}
LEAN_EXPORT lean_object* l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig(lean_object* v_facet_3541_, lean_object* v_optFacet_3542_, lean_object* v_what_3543_, lean_object* v_inst_3544_, lean_object* v_inst_3545_){
_start:
{
lean_object* v___x_3546_; lean_object* v___f_3547_; lean_object* v___x_3548_; uint8_t v___x_3549_; lean_object* v___x_3550_; lean_object* v___x_3551_; 
v___x_3546_ = l_Lake_instDataKindUnit;
v___f_3547_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__2___boxed), 12, 4);
lean_closure_set(v___f_3547_, 0, v_what_3543_);
lean_closure_set(v___f_3547_, 1, v_optFacet_3542_);
lean_closure_set(v___f_3547_, 2, v_facet_3541_);
lean_closure_set(v___f_3547_, 3, v___x_3546_);
v___x_3548_ = l_Lake_Package_keyword;
v___x_3549_ = 1;
v___x_3550_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___closed__3));
v___x_3551_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3551_, 0, v___x_3548_);
lean_ctor_set(v___x_3551_, 1, v___f_3547_);
lean_ctor_set(v___x_3551_, 2, v___x_3546_);
lean_ctor_set(v___x_3551_, 3, v___x_3550_);
lean_ctor_set_uint8(v___x_3551_, sizeof(void*)*4, v___x_3549_);
lean_ctor_set_uint8(v___x_3551_, sizeof(void*)*4 + 1, v___x_3549_);
return v___x_3551_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1(lean_object* v_baseName_3553_, lean_object* v___x_3554_, uint8_t v_success_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_){
_start:
{
lean_object* v_a_3564_; lean_object* v_a_3565_; 
if (v_success_3555_ == 0)
{
lean_object* v_toBuildConfig_3586_; uint8_t v_verbosity_3587_; lean_object* v___x_3588_; lean_object* v___x_3589_; lean_object* v___x_3590_; uint8_t v___x_3591_; 
v_toBuildConfig_3586_ = lean_ctor_get(v___y_3560_, 0);
v_verbosity_3587_ = lean_ctor_get_uint8(v_toBuildConfig_3586_, sizeof(void*)*6 + 4);
v___x_3588_ = lean_box(v_verbosity_3587_);
v___x_3589_ = lean_obj_tag_nat(v___x_3588_);
lean_dec(v___x_3588_);
v___x_3590_ = lean_unsigned_to_nat(2u);
v___x_3591_ = lean_nat_dec_eq(v___x_3589_, v___x_3590_);
if (v___x_3591_ == 0)
{
lean_object* v___x_3592_; 
lean_dec(v___x_3554_);
lean_dec(v_baseName_3553_);
v___x_3592_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3564_ = v___x_3592_;
v_a_3565_ = v___y_3561_;
goto v___jp_3563_;
}
else
{
lean_object* v___x_3593_; lean_object* v___x_3594_; lean_object* v___x_3595_; lean_object* v___x_3596_; lean_object* v___x_3597_; lean_object* v___x_3598_; lean_object* v___x_3599_; lean_object* v___x_3600_; lean_object* v___x_3601_; lean_object* v___x_3602_; 
v___x_3593_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3594_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3553_, v___x_3591_);
v___x_3595_ = lean_string_append(v___x_3593_, v___x_3594_);
lean_dec_ref(v___x_3594_);
v___x_3596_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3597_ = lean_string_append(v___x_3595_, v___x_3596_);
v___x_3598_ = l_Lake_Name_eraseHead(v___x_3554_);
v___x_3599_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3598_, v___x_3591_);
v___x_3600_ = lean_string_append(v___x_3597_, v___x_3599_);
lean_dec_ref(v___x_3599_);
v___x_3601_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3602_ = lean_string_append(v___x_3600_, v___x_3601_);
v_a_3564_ = v___x_3602_;
v_a_3565_ = v___y_3561_;
goto v___jp_3563_;
}
}
else
{
lean_object* v___x_3603_; lean_object* v___x_3604_; 
lean_dec(v___x_3554_);
lean_dec(v_baseName_3553_);
v___x_3603_ = lean_box(0);
v___x_3604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3604_, 0, v___x_3603_);
lean_ctor_set(v___x_3604_, 1, v___y_3561_);
return v___x_3604_;
}
v___jp_3563_:
{
lean_object* v_log_3566_; uint8_t v_action_3567_; uint8_t v_wantsRebuild_3568_; uint8_t v_canceled_3569_; lean_object* v_trace_3570_; lean_object* v_buildTime_3571_; lean_object* v___x_3573_; uint8_t v_isShared_3574_; uint8_t v_isSharedCheck_3585_; 
v_log_3566_ = lean_ctor_get(v_a_3565_, 0);
v_action_3567_ = lean_ctor_get_uint8(v_a_3565_, sizeof(void*)*3);
v_wantsRebuild_3568_ = lean_ctor_get_uint8(v_a_3565_, sizeof(void*)*3 + 1);
v_canceled_3569_ = lean_ctor_get_uint8(v_a_3565_, sizeof(void*)*3 + 2);
v_trace_3570_ = lean_ctor_get(v_a_3565_, 1);
v_buildTime_3571_ = lean_ctor_get(v_a_3565_, 2);
v_isSharedCheck_3585_ = !lean_is_exclusive(v_a_3565_);
if (v_isSharedCheck_3585_ == 0)
{
v___x_3573_ = v_a_3565_;
v_isShared_3574_ = v_isSharedCheck_3585_;
goto v_resetjp_3572_;
}
else
{
lean_inc(v_buildTime_3571_);
lean_inc(v_trace_3570_);
lean_inc(v_log_3566_);
lean_dec(v_a_3565_);
v___x_3573_ = lean_box(0);
v_isShared_3574_ = v_isSharedCheck_3585_;
goto v_resetjp_3572_;
}
v_resetjp_3572_:
{
lean_object* v___x_3575_; lean_object* v___x_3576_; uint8_t v___x_3577_; lean_object* v___x_3578_; lean_object* v___x_3579_; lean_object* v___x_3580_; lean_object* v___x_3582_; 
v___x_3575_ = ((lean_object*)(l_Lake_Package_buildCacheFacetConfig___lam__1___closed__0));
v___x_3576_ = lean_string_append(v___x_3575_, v_a_3564_);
lean_dec_ref(v_a_3564_);
v___x_3577_ = 3;
v___x_3578_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3578_, 0, v___x_3576_);
lean_ctor_set_uint8(v___x_3578_, sizeof(void*)*1, v___x_3577_);
v___x_3579_ = lean_array_get_size(v_log_3566_);
v___x_3580_ = lean_array_push(v_log_3566_, v___x_3578_);
if (v_isShared_3574_ == 0)
{
lean_ctor_set(v___x_3573_, 0, v___x_3580_);
v___x_3582_ = v___x_3573_;
goto v_reusejp_3581_;
}
else
{
lean_object* v_reuseFailAlloc_3584_; 
v_reuseFailAlloc_3584_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3584_, 0, v___x_3580_);
lean_ctor_set(v_reuseFailAlloc_3584_, 1, v_trace_3570_);
lean_ctor_set(v_reuseFailAlloc_3584_, 2, v_buildTime_3571_);
lean_ctor_set_uint8(v_reuseFailAlloc_3584_, sizeof(void*)*3, v_action_3567_);
lean_ctor_set_uint8(v_reuseFailAlloc_3584_, sizeof(void*)*3 + 1, v_wantsRebuild_3568_);
lean_ctor_set_uint8(v_reuseFailAlloc_3584_, sizeof(void*)*3 + 2, v_canceled_3569_);
v___x_3582_ = v_reuseFailAlloc_3584_;
goto v_reusejp_3581_;
}
v_reusejp_3581_:
{
lean_object* v___x_3583_; 
v___x_3583_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3583_, 0, v___x_3579_);
lean_ctor_set(v___x_3583_, 1, v___x_3582_);
return v___x_3583_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__1___boxed(lean_object* v_baseName_3605_, lean_object* v___x_3606_, lean_object* v_success_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_){
_start:
{
uint8_t v_success_boxed_3615_; lean_object* v_res_3616_; 
v_success_boxed_3615_ = lean_unbox(v_success_3607_);
v_res_3616_ = l_Lake_Package_buildCacheFacetConfig___lam__1(v_baseName_3605_, v___x_3606_, v_success_boxed_3615_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_);
lean_dec_ref(v___y_3612_);
lean_dec_ref(v___y_3611_);
lean_dec(v___y_3610_);
lean_dec(v___y_3609_);
lean_dec_ref(v___y_3608_);
return v_res_3616_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__2(lean_object* v___x_3617_, lean_object* v___x_3618_, lean_object* v___x_3619_, lean_object* v_pkg_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_){
_start:
{
lean_object* v_baseName_3628_; lean_object* v_keyName_3629_; lean_object* v___f_3630_; uint8_t v___x_3631_; lean_object* v___x_3632_; lean_object* v___x_3633_; lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3636_; lean_object* v___x_3637_; lean_object* v___x_3638_; lean_object* v___x_3639_; lean_object* v___x_3640_; lean_object* v___f_3641_; uint8_t v___x_3642_; lean_object* v___x_3643_; 
v_baseName_3628_ = lean_ctor_get(v_pkg_3620_, 1);
v_keyName_3629_ = lean_ctor_get(v_pkg_3620_, 2);
lean_inc(v___x_3617_);
lean_inc_n(v_baseName_3628_, 2);
v___f_3630_ = lean_alloc_closure((void*)(l_Lake_Package_buildCacheFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_3630_, 0, v_baseName_3628_);
lean_closure_set(v___f_3630_, 1, v___x_3617_);
v___x_3631_ = 1;
v___x_3632_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3628_, v___x_3631_);
v___x_3633_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3634_ = lean_string_append(v___x_3632_, v___x_3633_);
v___x_3635_ = l_Lake_Name_eraseHead(v___x_3618_);
v___x_3636_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3635_, v___x_3631_);
v___x_3637_ = lean_string_append(v___x_3634_, v___x_3636_);
lean_dec_ref(v___x_3636_);
lean_inc(v_keyName_3629_);
v___x_3638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3638_, 0, v_keyName_3629_);
v___x_3639_ = l_Lake_Package_keyword;
v___x_3640_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3640_, 0, v___x_3638_);
lean_ctor_set(v___x_3640_, 1, v___x_3639_);
lean_ctor_set(v___x_3640_, 2, v_pkg_3620_);
lean_ctor_set(v___x_3640_, 3, v___x_3617_);
lean_inc(v___x_3619_);
v___f_3641_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3641_, 0, v___x_3640_);
lean_closure_set(v___f_3641_, 1, v___x_3619_);
lean_closure_set(v___f_3641_, 2, v___f_3630_);
v___x_3642_ = 0;
v___x_3643_ = l_Lake_ensureJob___redArg(v___x_3619_, v___f_3641_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_);
if (lean_obj_tag(v___x_3643_) == 0)
{
lean_object* v_a_3644_; lean_object* v_a_3645_; lean_object* v___x_3647_; uint8_t v_isShared_3648_; uint8_t v_isSharedCheck_3668_; 
v_a_3644_ = lean_ctor_get(v___x_3643_, 0);
v_a_3645_ = lean_ctor_get(v___x_3643_, 1);
v_isSharedCheck_3668_ = !lean_is_exclusive(v___x_3643_);
if (v_isSharedCheck_3668_ == 0)
{
v___x_3647_ = v___x_3643_;
v_isShared_3648_ = v_isSharedCheck_3668_;
goto v_resetjp_3646_;
}
else
{
lean_inc(v_a_3645_);
lean_inc(v_a_3644_);
lean_dec(v___x_3643_);
v___x_3647_ = lean_box(0);
v_isShared_3648_ = v_isSharedCheck_3668_;
goto v_resetjp_3646_;
}
v_resetjp_3646_:
{
lean_object* v_task_3649_; lean_object* v_kind_3650_; lean_object* v___x_3652_; uint8_t v_isShared_3653_; uint8_t v_isSharedCheck_3666_; 
v_task_3649_ = lean_ctor_get(v_a_3644_, 0);
v_kind_3650_ = lean_ctor_get(v_a_3644_, 1);
v_isSharedCheck_3666_ = !lean_is_exclusive(v_a_3644_);
if (v_isSharedCheck_3666_ == 0)
{
lean_object* v_unused_3667_; 
v_unused_3667_ = lean_ctor_get(v_a_3644_, 2);
lean_dec(v_unused_3667_);
v___x_3652_ = v_a_3644_;
v_isShared_3653_ = v_isSharedCheck_3666_;
goto v_resetjp_3651_;
}
else
{
lean_inc(v_kind_3650_);
lean_inc(v_task_3649_);
lean_dec(v_a_3644_);
v___x_3652_ = lean_box(0);
v_isShared_3653_ = v_isSharedCheck_3666_;
goto v_resetjp_3651_;
}
v_resetjp_3651_:
{
lean_object* v_registeredJobs_3654_; lean_object* v_job_3656_; 
v_registeredJobs_3654_ = lean_ctor_get(v___y_3625_, 4);
if (v_isShared_3653_ == 0)
{
lean_ctor_set(v___x_3652_, 2, v___x_3637_);
v_job_3656_ = v___x_3652_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3665_; 
v_reuseFailAlloc_3665_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3665_, 0, v_task_3649_);
lean_ctor_set(v_reuseFailAlloc_3665_, 1, v_kind_3650_);
lean_ctor_set(v_reuseFailAlloc_3665_, 2, v___x_3637_);
v_job_3656_ = v_reuseFailAlloc_3665_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
lean_object* v___x_3657_; lean_object* v___x_3658_; lean_object* v___x_3659_; lean_object* v___x_3660_; lean_object* v___x_3661_; lean_object* v___x_3663_; 
lean_ctor_set_uint8(v_job_3656_, sizeof(void*)*3, v___x_3642_);
v___x_3657_ = lean_st_ref_take(v_registeredJobs_3654_);
lean_inc_ref(v_job_3656_);
v___x_3658_ = l_Lake_Job_toOpaque___redArg(v_job_3656_);
v___x_3659_ = lean_array_push(v___x_3657_, v___x_3658_);
v___x_3660_ = lean_st_ref_put(v_registeredJobs_3654_, v___x_3659_);
v___x_3661_ = l_Lake_Job_renew___redArg(v_job_3656_);
if (v_isShared_3648_ == 0)
{
lean_ctor_set(v___x_3647_, 0, v___x_3661_);
v___x_3663_ = v___x_3647_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v___x_3661_);
lean_ctor_set(v_reuseFailAlloc_3664_, 1, v_a_3645_);
v___x_3663_ = v_reuseFailAlloc_3664_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
return v___x_3663_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3637_);
return v___x_3643_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_buildCacheFacetConfig___lam__2___boxed(lean_object* v___x_3669_, lean_object* v___x_3670_, lean_object* v___x_3671_, lean_object* v_pkg_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_, lean_object* v___y_3677_, lean_object* v___y_3678_, lean_object* v___y_3679_){
_start:
{
lean_object* v_res_3680_; 
v_res_3680_ = l_Lake_Package_buildCacheFacetConfig___lam__2(v___x_3669_, v___x_3670_, v___x_3671_, v_pkg_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_);
lean_dec_ref(v___y_3677_);
lean_dec_ref(v___y_3676_);
lean_dec(v___y_3675_);
lean_dec(v___y_3674_);
return v_res_3680_;
}
}
static lean_object* _init_l_Lake_Package_buildCacheFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; lean_object* v___f_3684_; 
v___x_3681_ = l_Lake_instDataKindUnit;
v___x_3682_ = l_Lake_Package_buildCacheFacet;
v___x_3683_ = l_Lake_Package_optBuildCacheFacet;
v___f_3684_ = lean_alloc_closure((void*)(l_Lake_Package_buildCacheFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_3684_, 0, v___x_3683_);
lean_closure_set(v___f_3684_, 1, v___x_3682_);
lean_closure_set(v___f_3684_, 2, v___x_3681_);
return v___f_3684_;
}
}
static lean_object* _init_l_Lake_Package_buildCacheFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3685_; uint8_t v___x_3686_; lean_object* v___x_3687_; lean_object* v___f_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
v___f_3685_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_3686_ = 1;
v___x_3687_ = l_Lake_instDataKindUnit;
v___f_3688_ = lean_obj_once(&l_Lake_Package_buildCacheFacetConfig___closed__0, &l_Lake_Package_buildCacheFacetConfig___closed__0_once, _init_l_Lake_Package_buildCacheFacetConfig___closed__0);
v___x_3689_ = l_Lake_Package_keyword;
v___x_3690_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3690_, 0, v___x_3689_);
lean_ctor_set(v___x_3690_, 1, v___f_3688_);
lean_ctor_set(v___x_3690_, 2, v___x_3687_);
lean_ctor_set(v___x_3690_, 3, v___f_3685_);
lean_ctor_set_uint8(v___x_3690_, sizeof(void*)*4, v___x_3686_);
lean_ctor_set_uint8(v___x_3690_, sizeof(void*)*4 + 1, v___x_3686_);
return v___x_3690_;
}
}
static lean_object* _init_l_Lake_Package_buildCacheFacetConfig(void){
_start:
{
lean_object* v___x_3691_; 
v___x_3691_ = lean_obj_once(&l_Lake_Package_buildCacheFacetConfig___closed__1, &l_Lake_Package_buildCacheFacetConfig___closed__1_once, _init_l_Lake_Package_buildCacheFacetConfig___closed__1);
return v___x_3691_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1(lean_object* v_baseName_3693_, lean_object* v___x_3694_, uint8_t v_success_3695_, lean_object* v___y_3696_, lean_object* v___y_3697_, lean_object* v___y_3698_, lean_object* v___y_3699_, lean_object* v___y_3700_, lean_object* v___y_3701_){
_start:
{
lean_object* v_a_3704_; lean_object* v_a_3705_; 
if (v_success_3695_ == 0)
{
lean_object* v_toBuildConfig_3726_; uint8_t v_verbosity_3727_; lean_object* v___x_3728_; lean_object* v___x_3729_; lean_object* v___x_3730_; uint8_t v___x_3731_; 
v_toBuildConfig_3726_ = lean_ctor_get(v___y_3700_, 0);
v_verbosity_3727_ = lean_ctor_get_uint8(v_toBuildConfig_3726_, sizeof(void*)*6 + 4);
v___x_3728_ = lean_box(v_verbosity_3727_);
v___x_3729_ = lean_obj_tag_nat(v___x_3728_);
lean_dec(v___x_3728_);
v___x_3730_ = lean_unsigned_to_nat(2u);
v___x_3731_ = lean_nat_dec_eq(v___x_3729_, v___x_3730_);
if (v___x_3731_ == 0)
{
lean_object* v___x_3732_; 
lean_dec(v___x_3694_);
lean_dec(v_baseName_3693_);
v___x_3732_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3704_ = v___x_3732_;
v_a_3705_ = v___y_3701_;
goto v___jp_3703_;
}
else
{
lean_object* v___x_3733_; lean_object* v___x_3734_; lean_object* v___x_3735_; lean_object* v___x_3736_; lean_object* v___x_3737_; lean_object* v___x_3738_; lean_object* v___x_3739_; lean_object* v___x_3740_; lean_object* v___x_3741_; lean_object* v___x_3742_; 
v___x_3733_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_3734_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3693_, v___x_3731_);
v___x_3735_ = lean_string_append(v___x_3733_, v___x_3734_);
lean_dec_ref(v___x_3734_);
v___x_3736_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3737_ = lean_string_append(v___x_3735_, v___x_3736_);
v___x_3738_ = l_Lake_Name_eraseHead(v___x_3694_);
v___x_3739_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3738_, v___x_3731_);
v___x_3740_ = lean_string_append(v___x_3737_, v___x_3739_);
lean_dec_ref(v___x_3739_);
v___x_3741_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_3742_ = lean_string_append(v___x_3740_, v___x_3741_);
v_a_3704_ = v___x_3742_;
v_a_3705_ = v___y_3701_;
goto v___jp_3703_;
}
}
else
{
lean_object* v___x_3743_; lean_object* v___x_3744_; 
lean_dec(v___x_3694_);
lean_dec(v_baseName_3693_);
v___x_3743_ = lean_box(0);
v___x_3744_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3744_, 0, v___x_3743_);
lean_ctor_set(v___x_3744_, 1, v___y_3701_);
return v___x_3744_;
}
v___jp_3703_:
{
lean_object* v_log_3706_; uint8_t v_action_3707_; uint8_t v_wantsRebuild_3708_; uint8_t v_canceled_3709_; lean_object* v_trace_3710_; lean_object* v_buildTime_3711_; lean_object* v___x_3713_; uint8_t v_isShared_3714_; uint8_t v_isSharedCheck_3725_; 
v_log_3706_ = lean_ctor_get(v_a_3705_, 0);
v_action_3707_ = lean_ctor_get_uint8(v_a_3705_, sizeof(void*)*3);
v_wantsRebuild_3708_ = lean_ctor_get_uint8(v_a_3705_, sizeof(void*)*3 + 1);
v_canceled_3709_ = lean_ctor_get_uint8(v_a_3705_, sizeof(void*)*3 + 2);
v_trace_3710_ = lean_ctor_get(v_a_3705_, 1);
v_buildTime_3711_ = lean_ctor_get(v_a_3705_, 2);
v_isSharedCheck_3725_ = !lean_is_exclusive(v_a_3705_);
if (v_isSharedCheck_3725_ == 0)
{
v___x_3713_ = v_a_3705_;
v_isShared_3714_ = v_isSharedCheck_3725_;
goto v_resetjp_3712_;
}
else
{
lean_inc(v_buildTime_3711_);
lean_inc(v_trace_3710_);
lean_inc(v_log_3706_);
lean_dec(v_a_3705_);
v___x_3713_ = lean_box(0);
v_isShared_3714_ = v_isSharedCheck_3725_;
goto v_resetjp_3712_;
}
v_resetjp_3712_:
{
lean_object* v___x_3715_; lean_object* v___x_3716_; uint8_t v___x_3717_; lean_object* v___x_3718_; lean_object* v___x_3719_; lean_object* v___x_3720_; lean_object* v___x_3722_; 
v___x_3715_ = ((lean_object*)(l_Lake_Package_artifactCacheFacetConfig___lam__1___closed__0));
v___x_3716_ = lean_string_append(v___x_3715_, v_a_3704_);
lean_dec_ref(v_a_3704_);
v___x_3717_ = 3;
v___x_3718_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3718_, 0, v___x_3716_);
lean_ctor_set_uint8(v___x_3718_, sizeof(void*)*1, v___x_3717_);
v___x_3719_ = lean_array_get_size(v_log_3706_);
v___x_3720_ = lean_array_push(v_log_3706_, v___x_3718_);
if (v_isShared_3714_ == 0)
{
lean_ctor_set(v___x_3713_, 0, v___x_3720_);
v___x_3722_ = v___x_3713_;
goto v_reusejp_3721_;
}
else
{
lean_object* v_reuseFailAlloc_3724_; 
v_reuseFailAlloc_3724_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3724_, 0, v___x_3720_);
lean_ctor_set(v_reuseFailAlloc_3724_, 1, v_trace_3710_);
lean_ctor_set(v_reuseFailAlloc_3724_, 2, v_buildTime_3711_);
lean_ctor_set_uint8(v_reuseFailAlloc_3724_, sizeof(void*)*3, v_action_3707_);
lean_ctor_set_uint8(v_reuseFailAlloc_3724_, sizeof(void*)*3 + 1, v_wantsRebuild_3708_);
lean_ctor_set_uint8(v_reuseFailAlloc_3724_, sizeof(void*)*3 + 2, v_canceled_3709_);
v___x_3722_ = v_reuseFailAlloc_3724_;
goto v_reusejp_3721_;
}
v_reusejp_3721_:
{
lean_object* v___x_3723_; 
v___x_3723_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3723_, 0, v___x_3719_);
lean_ctor_set(v___x_3723_, 1, v___x_3722_);
return v___x_3723_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__1___boxed(lean_object* v_baseName_3745_, lean_object* v___x_3746_, lean_object* v_success_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_, lean_object* v___y_3752_, lean_object* v___y_3753_, lean_object* v___y_3754_){
_start:
{
uint8_t v_success_boxed_3755_; lean_object* v_res_3756_; 
v_success_boxed_3755_ = lean_unbox(v_success_3747_);
v_res_3756_ = l_Lake_Package_artifactCacheFacetConfig___lam__1(v_baseName_3745_, v___x_3746_, v_success_boxed_3755_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_);
lean_dec_ref(v___y_3752_);
lean_dec_ref(v___y_3751_);
lean_dec(v___y_3750_);
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
return v_res_3756_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__2(lean_object* v___x_3757_, lean_object* v___x_3758_, lean_object* v___x_3759_, lean_object* v_pkg_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_, lean_object* v___y_3763_, lean_object* v___y_3764_, lean_object* v___y_3765_, lean_object* v___y_3766_){
_start:
{
lean_object* v_baseName_3768_; lean_object* v_keyName_3769_; lean_object* v___f_3770_; uint8_t v___x_3771_; lean_object* v___x_3772_; lean_object* v___x_3773_; lean_object* v___x_3774_; lean_object* v___x_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; lean_object* v___x_3778_; lean_object* v___x_3779_; lean_object* v___x_3780_; lean_object* v___f_3781_; uint8_t v___x_3782_; lean_object* v___x_3783_; 
v_baseName_3768_ = lean_ctor_get(v_pkg_3760_, 1);
v_keyName_3769_ = lean_ctor_get(v_pkg_3760_, 2);
lean_inc(v___x_3757_);
lean_inc_n(v_baseName_3768_, 2);
v___f_3770_ = lean_alloc_closure((void*)(l_Lake_Package_artifactCacheFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_3770_, 0, v_baseName_3768_);
lean_closure_set(v___f_3770_, 1, v___x_3757_);
v___x_3771_ = 1;
v___x_3772_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3768_, v___x_3771_);
v___x_3773_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3774_ = lean_string_append(v___x_3772_, v___x_3773_);
v___x_3775_ = l_Lake_Name_eraseHead(v___x_3758_);
v___x_3776_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3775_, v___x_3771_);
v___x_3777_ = lean_string_append(v___x_3774_, v___x_3776_);
lean_dec_ref(v___x_3776_);
lean_inc(v_keyName_3769_);
v___x_3778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3778_, 0, v_keyName_3769_);
v___x_3779_ = l_Lake_Package_keyword;
v___x_3780_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_3780_, 0, v___x_3778_);
lean_ctor_set(v___x_3780_, 1, v___x_3779_);
lean_ctor_set(v___x_3780_, 2, v_pkg_3760_);
lean_ctor_set(v___x_3780_, 3, v___x_3757_);
lean_inc(v___x_3759_);
v___f_3781_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_3781_, 0, v___x_3780_);
lean_closure_set(v___f_3781_, 1, v___x_3759_);
lean_closure_set(v___f_3781_, 2, v___f_3770_);
v___x_3782_ = 0;
v___x_3783_ = l_Lake_ensureJob___redArg(v___x_3759_, v___f_3781_, v___y_3761_, v___y_3762_, v___y_3763_, v___y_3764_, v___y_3765_, v___y_3766_);
if (lean_obj_tag(v___x_3783_) == 0)
{
lean_object* v_a_3784_; lean_object* v_a_3785_; lean_object* v___x_3787_; uint8_t v_isShared_3788_; uint8_t v_isSharedCheck_3808_; 
v_a_3784_ = lean_ctor_get(v___x_3783_, 0);
v_a_3785_ = lean_ctor_get(v___x_3783_, 1);
v_isSharedCheck_3808_ = !lean_is_exclusive(v___x_3783_);
if (v_isSharedCheck_3808_ == 0)
{
v___x_3787_ = v___x_3783_;
v_isShared_3788_ = v_isSharedCheck_3808_;
goto v_resetjp_3786_;
}
else
{
lean_inc(v_a_3785_);
lean_inc(v_a_3784_);
lean_dec(v___x_3783_);
v___x_3787_ = lean_box(0);
v_isShared_3788_ = v_isSharedCheck_3808_;
goto v_resetjp_3786_;
}
v_resetjp_3786_:
{
lean_object* v_task_3789_; lean_object* v_kind_3790_; lean_object* v___x_3792_; uint8_t v_isShared_3793_; uint8_t v_isSharedCheck_3806_; 
v_task_3789_ = lean_ctor_get(v_a_3784_, 0);
v_kind_3790_ = lean_ctor_get(v_a_3784_, 1);
v_isSharedCheck_3806_ = !lean_is_exclusive(v_a_3784_);
if (v_isSharedCheck_3806_ == 0)
{
lean_object* v_unused_3807_; 
v_unused_3807_ = lean_ctor_get(v_a_3784_, 2);
lean_dec(v_unused_3807_);
v___x_3792_ = v_a_3784_;
v_isShared_3793_ = v_isSharedCheck_3806_;
goto v_resetjp_3791_;
}
else
{
lean_inc(v_kind_3790_);
lean_inc(v_task_3789_);
lean_dec(v_a_3784_);
v___x_3792_ = lean_box(0);
v_isShared_3793_ = v_isSharedCheck_3806_;
goto v_resetjp_3791_;
}
v_resetjp_3791_:
{
lean_object* v_registeredJobs_3794_; lean_object* v_job_3796_; 
v_registeredJobs_3794_ = lean_ctor_get(v___y_3765_, 4);
if (v_isShared_3793_ == 0)
{
lean_ctor_set(v___x_3792_, 2, v___x_3777_);
v_job_3796_ = v___x_3792_;
goto v_reusejp_3795_;
}
else
{
lean_object* v_reuseFailAlloc_3805_; 
v_reuseFailAlloc_3805_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3805_, 0, v_task_3789_);
lean_ctor_set(v_reuseFailAlloc_3805_, 1, v_kind_3790_);
lean_ctor_set(v_reuseFailAlloc_3805_, 2, v___x_3777_);
v_job_3796_ = v_reuseFailAlloc_3805_;
goto v_reusejp_3795_;
}
v_reusejp_3795_:
{
lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3803_; 
lean_ctor_set_uint8(v_job_3796_, sizeof(void*)*3, v___x_3782_);
v___x_3797_ = lean_st_ref_take(v_registeredJobs_3794_);
lean_inc_ref(v_job_3796_);
v___x_3798_ = l_Lake_Job_toOpaque___redArg(v_job_3796_);
v___x_3799_ = lean_array_push(v___x_3797_, v___x_3798_);
v___x_3800_ = lean_st_ref_put(v_registeredJobs_3794_, v___x_3799_);
v___x_3801_ = l_Lake_Job_renew___redArg(v_job_3796_);
if (v_isShared_3788_ == 0)
{
lean_ctor_set(v___x_3787_, 0, v___x_3801_);
v___x_3803_ = v___x_3787_;
goto v_reusejp_3802_;
}
else
{
lean_object* v_reuseFailAlloc_3804_; 
v_reuseFailAlloc_3804_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3804_, 0, v___x_3801_);
lean_ctor_set(v_reuseFailAlloc_3804_, 1, v_a_3785_);
v___x_3803_ = v_reuseFailAlloc_3804_;
goto v_reusejp_3802_;
}
v_reusejp_3802_:
{
return v___x_3803_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3777_);
return v___x_3783_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_artifactCacheFacetConfig___lam__2___boxed(lean_object* v___x_3809_, lean_object* v___x_3810_, lean_object* v___x_3811_, lean_object* v_pkg_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_){
_start:
{
lean_object* v_res_3820_; 
v_res_3820_ = l_Lake_Package_artifactCacheFacetConfig___lam__2(v___x_3809_, v___x_3810_, v___x_3811_, v_pkg_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_);
lean_dec_ref(v___y_3817_);
lean_dec_ref(v___y_3816_);
lean_dec(v___y_3815_);
lean_dec(v___y_3814_);
return v_res_3820_;
}
}
static lean_object* _init_l_Lake_Package_artifactCacheFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_3821_; lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___f_3824_; 
v___x_3821_ = l_Lake_instDataKindUnit;
v___x_3822_ = l_Lake_Package_artifactCacheFacet;
v___x_3823_ = l_Lake_Package_optArtifactCacheFacet;
v___f_3824_ = lean_alloc_closure((void*)(l_Lake_Package_artifactCacheFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_3824_, 0, v___x_3823_);
lean_closure_set(v___f_3824_, 1, v___x_3822_);
lean_closure_set(v___f_3824_, 2, v___x_3821_);
return v___f_3824_;
}
}
static lean_object* _init_l_Lake_Package_artifactCacheFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3825_; uint8_t v___x_3826_; lean_object* v___x_3827_; lean_object* v___f_3828_; lean_object* v___x_3829_; lean_object* v___x_3830_; 
v___f_3825_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_3826_ = 1;
v___x_3827_ = l_Lake_instDataKindUnit;
v___f_3828_ = lean_obj_once(&l_Lake_Package_artifactCacheFacetConfig___closed__0, &l_Lake_Package_artifactCacheFacetConfig___closed__0_once, _init_l_Lake_Package_artifactCacheFacetConfig___closed__0);
v___x_3829_ = l_Lake_Package_keyword;
v___x_3830_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3830_, 0, v___x_3829_);
lean_ctor_set(v___x_3830_, 1, v___f_3828_);
lean_ctor_set(v___x_3830_, 2, v___x_3827_);
lean_ctor_set(v___x_3830_, 3, v___f_3825_);
lean_ctor_set_uint8(v___x_3830_, sizeof(void*)*4, v___x_3826_);
lean_ctor_set_uint8(v___x_3830_, sizeof(void*)*4 + 1, v___x_3826_);
return v___x_3830_;
}
}
static lean_object* _init_l_Lake_Package_artifactCacheFacetConfig(void){
_start:
{
lean_object* v___x_3831_; 
v___x_3831_ = lean_obj_once(&l_Lake_Package_artifactCacheFacetConfig___closed__1, &l_Lake_Package_artifactCacheFacetConfig___closed__1_once, _init_l_Lake_Package_artifactCacheFacetConfig___closed__1);
return v___x_3831_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0(lean_object* v_pkg_3833_, lean_object* v_dir_3834_, lean_object* v___x_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_){
_start:
{
uint8_t v_r_3844_; lean_object* v___y_3845_; lean_object* v_a_3849_; lean_object* v___x_3866_; 
lean_inc_ref(v_pkg_3833_);
v___x_3866_ = l___private_Lake_Build_Package_0__Lake_Package_getBarrelUrl___redArg(v_pkg_3833_, v___y_3840_, v___y_3841_);
if (lean_obj_tag(v___x_3866_) == 0)
{
lean_object* v_a_3867_; lean_object* v_a_3868_; lean_object* v___x_3869_; lean_object* v___x_3870_; lean_object* v___x_3871_; lean_object* v___x_3872_; lean_object* v___x_3873_; 
v_a_3867_ = lean_ctor_get(v___x_3866_, 0);
lean_inc(v_a_3867_);
v_a_3868_ = lean_ctor_get(v___x_3866_, 1);
lean_inc(v_a_3868_);
lean_dec_ref_known(v___x_3866_, 2);
v___x_3869_ = l_Lake_defaultLakeDir;
v___x_3870_ = l_Lake_joinRelative(v_dir_3834_, v___x_3869_);
v___x_3871_ = ((lean_object*)(l_Lake_Package_optBarrelFacetConfig___lam__0___closed__0));
v___x_3872_ = l_Lake_joinRelative(v___x_3870_, v___x_3871_);
v___x_3873_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_pkg_3833_, v_a_3867_, v___x_3872_, v___x_3835_, v___y_3836_, v___y_3837_, v___y_3838_, v___y_3839_, v___y_3840_, v_a_3868_);
if (lean_obj_tag(v___x_3873_) == 0)
{
lean_object* v_a_3874_; uint8_t v___x_3875_; 
v_a_3874_ = lean_ctor_get(v___x_3873_, 1);
lean_inc(v_a_3874_);
lean_dec_ref_known(v___x_3873_, 2);
v___x_3875_ = 1;
v_r_3844_ = v___x_3875_;
v___y_3845_ = v_a_3874_;
goto v___jp_3843_;
}
else
{
lean_object* v_a_3876_; 
v_a_3876_ = lean_ctor_get(v___x_3873_, 1);
lean_inc(v_a_3876_);
lean_dec_ref_known(v___x_3873_, 2);
v_a_3849_ = v_a_3876_;
goto v___jp_3848_;
}
}
else
{
lean_object* v_a_3877_; 
lean_dec_ref(v_dir_3834_);
lean_dec_ref(v_pkg_3833_);
v_a_3877_ = lean_ctor_get(v___x_3866_, 1);
lean_inc(v_a_3877_);
lean_dec_ref_known(v___x_3866_, 2);
v_a_3849_ = v_a_3877_;
goto v___jp_3848_;
}
v___jp_3843_:
{
lean_object* v___x_3846_; lean_object* v___x_3847_; 
v___x_3846_ = lean_box(v_r_3844_);
v___x_3847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3847_, 0, v___x_3846_);
lean_ctor_set(v___x_3847_, 1, v___y_3845_);
return v___x_3847_;
}
v___jp_3848_:
{
lean_object* v_log_3850_; uint8_t v_action_3851_; uint8_t v_wantsRebuild_3852_; uint8_t v_canceled_3853_; lean_object* v_trace_3854_; lean_object* v_buildTime_3855_; lean_object* v___x_3857_; uint8_t v_isShared_3858_; uint8_t v_isSharedCheck_3865_; 
v_log_3850_ = lean_ctor_get(v_a_3849_, 0);
v_action_3851_ = lean_ctor_get_uint8(v_a_3849_, sizeof(void*)*3);
v_wantsRebuild_3852_ = lean_ctor_get_uint8(v_a_3849_, sizeof(void*)*3 + 1);
v_canceled_3853_ = lean_ctor_get_uint8(v_a_3849_, sizeof(void*)*3 + 2);
v_trace_3854_ = lean_ctor_get(v_a_3849_, 1);
v_buildTime_3855_ = lean_ctor_get(v_a_3849_, 2);
v_isSharedCheck_3865_ = !lean_is_exclusive(v_a_3849_);
if (v_isSharedCheck_3865_ == 0)
{
v___x_3857_ = v_a_3849_;
v_isShared_3858_ = v_isSharedCheck_3865_;
goto v_resetjp_3856_;
}
else
{
lean_inc(v_buildTime_3855_);
lean_inc(v_trace_3854_);
lean_inc(v_log_3850_);
lean_dec(v_a_3849_);
v___x_3857_ = lean_box(0);
v_isShared_3858_ = v_isSharedCheck_3865_;
goto v_resetjp_3856_;
}
v_resetjp_3856_:
{
uint8_t v___x_3859_; uint8_t v___x_3860_; lean_object* v___x_3862_; 
v___x_3859_ = 4;
v___x_3860_ = l_Lake_JobAction_merge(v_action_3851_, v___x_3859_);
if (v_isShared_3858_ == 0)
{
v___x_3862_ = v___x_3857_;
goto v_reusejp_3861_;
}
else
{
lean_object* v_reuseFailAlloc_3864_; 
v_reuseFailAlloc_3864_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3864_, 0, v_log_3850_);
lean_ctor_set(v_reuseFailAlloc_3864_, 1, v_trace_3854_);
lean_ctor_set(v_reuseFailAlloc_3864_, 2, v_buildTime_3855_);
lean_ctor_set_uint8(v_reuseFailAlloc_3864_, sizeof(void*)*3 + 1, v_wantsRebuild_3852_);
lean_ctor_set_uint8(v_reuseFailAlloc_3864_, sizeof(void*)*3 + 2, v_canceled_3853_);
v___x_3862_ = v_reuseFailAlloc_3864_;
goto v_reusejp_3861_;
}
v_reusejp_3861_:
{
uint8_t v___x_3863_; 
lean_ctor_set_uint8(v___x_3862_, sizeof(void*)*3, v___x_3860_);
v___x_3863_ = 0;
v_r_3844_ = v___x_3863_;
v___y_3845_ = v___x_3862_;
goto v___jp_3843_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__0___boxed(lean_object* v_pkg_3878_, lean_object* v_dir_3879_, lean_object* v___x_3880_, lean_object* v___y_3881_, lean_object* v___y_3882_, lean_object* v___y_3883_, lean_object* v___y_3884_, lean_object* v___y_3885_, lean_object* v___y_3886_, lean_object* v___y_3887_){
_start:
{
lean_object* v_res_3888_; 
v_res_3888_ = l_Lake_Package_optBarrelFacetConfig___lam__0(v_pkg_3878_, v_dir_3879_, v___x_3880_, v___y_3881_, v___y_3882_, v___y_3883_, v___y_3884_, v___y_3885_, v___y_3886_);
lean_dec_ref(v___y_3885_);
lean_dec_ref(v___y_3884_);
lean_dec(v___y_3883_);
lean_dec(v___y_3882_);
lean_dec_ref(v___y_3881_);
lean_dec_ref(v___x_3880_);
return v_res_3888_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__2(lean_object* v___x_3889_, lean_object* v___x_3890_, lean_object* v___x_3891_, lean_object* v_pkg_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_){
_start:
{
lean_object* v_baseName_3900_; lean_object* v_dir_3901_; lean_object* v___f_3902_; uint8_t v___x_3903_; lean_object* v___x_3904_; lean_object* v___x_3905_; lean_object* v___x_3906_; lean_object* v___x_3907_; lean_object* v___x_3908_; lean_object* v___x_3909_; lean_object* v___x_3910_; lean_object* v___x_3911_; lean_object* v___f_3912_; lean_object* v___x_3913_; 
v_baseName_3900_ = lean_ctor_get(v_pkg_3892_, 1);
lean_inc(v_baseName_3900_);
v_dir_3901_ = lean_ctor_get(v_pkg_3892_, 4);
lean_inc_ref(v_dir_3901_);
v___f_3902_ = lean_alloc_closure((void*)(l_Lake_Package_optBarrelFacetConfig___lam__0___boxed), 10, 3);
lean_closure_set(v___f_3902_, 0, v_pkg_3892_);
lean_closure_set(v___f_3902_, 1, v_dir_3901_);
lean_closure_set(v___f_3902_, 2, v___x_3889_);
v___x_3903_ = 1;
v___x_3904_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3900_, v___x_3903_);
v___x_3905_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_3906_ = lean_string_append(v___x_3904_, v___x_3905_);
v___x_3907_ = l_Lake_Name_eraseHead(v___x_3890_);
v___x_3908_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_3907_, v___x_3903_);
v___x_3909_ = lean_string_append(v___x_3906_, v___x_3908_);
lean_dec_ref(v___x_3908_);
v___x_3910_ = lean_unsigned_to_nat(0u);
v___x_3911_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_3891_);
v___f_3912_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed), 11, 4);
lean_closure_set(v___f_3912_, 0, v___x_3891_);
lean_closure_set(v___f_3912_, 1, v___f_3902_);
lean_closure_set(v___f_3912_, 2, v___x_3910_);
lean_closure_set(v___f_3912_, 3, v___x_3911_);
v___x_3913_ = l_Lake_ensureJob___redArg(v___x_3891_, v___f_3912_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_);
if (lean_obj_tag(v___x_3913_) == 0)
{
lean_object* v_a_3914_; lean_object* v_a_3915_; lean_object* v___x_3917_; uint8_t v_isShared_3918_; uint8_t v_isSharedCheck_3938_; 
v_a_3914_ = lean_ctor_get(v___x_3913_, 0);
v_a_3915_ = lean_ctor_get(v___x_3913_, 1);
v_isSharedCheck_3938_ = !lean_is_exclusive(v___x_3913_);
if (v_isSharedCheck_3938_ == 0)
{
v___x_3917_ = v___x_3913_;
v_isShared_3918_ = v_isSharedCheck_3938_;
goto v_resetjp_3916_;
}
else
{
lean_inc(v_a_3915_);
lean_inc(v_a_3914_);
lean_dec(v___x_3913_);
v___x_3917_ = lean_box(0);
v_isShared_3918_ = v_isSharedCheck_3938_;
goto v_resetjp_3916_;
}
v_resetjp_3916_:
{
lean_object* v_task_3919_; lean_object* v_kind_3920_; lean_object* v___x_3922_; uint8_t v_isShared_3923_; uint8_t v_isSharedCheck_3936_; 
v_task_3919_ = lean_ctor_get(v_a_3914_, 0);
v_kind_3920_ = lean_ctor_get(v_a_3914_, 1);
v_isSharedCheck_3936_ = !lean_is_exclusive(v_a_3914_);
if (v_isSharedCheck_3936_ == 0)
{
lean_object* v_unused_3937_; 
v_unused_3937_ = lean_ctor_get(v_a_3914_, 2);
lean_dec(v_unused_3937_);
v___x_3922_ = v_a_3914_;
v_isShared_3923_ = v_isSharedCheck_3936_;
goto v_resetjp_3921_;
}
else
{
lean_inc(v_kind_3920_);
lean_inc(v_task_3919_);
lean_dec(v_a_3914_);
v___x_3922_ = lean_box(0);
v_isShared_3923_ = v_isSharedCheck_3936_;
goto v_resetjp_3921_;
}
v_resetjp_3921_:
{
lean_object* v_registeredJobs_3924_; lean_object* v_job_3926_; 
v_registeredJobs_3924_ = lean_ctor_get(v___y_3897_, 4);
if (v_isShared_3923_ == 0)
{
lean_ctor_set(v___x_3922_, 2, v___x_3909_);
v_job_3926_ = v___x_3922_;
goto v_reusejp_3925_;
}
else
{
lean_object* v_reuseFailAlloc_3935_; 
v_reuseFailAlloc_3935_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_3935_, 0, v_task_3919_);
lean_ctor_set(v_reuseFailAlloc_3935_, 1, v_kind_3920_);
lean_ctor_set(v_reuseFailAlloc_3935_, 2, v___x_3909_);
v_job_3926_ = v_reuseFailAlloc_3935_;
goto v_reusejp_3925_;
}
v_reusejp_3925_:
{
lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; lean_object* v___x_3933_; 
lean_ctor_set_uint8(v_job_3926_, sizeof(void*)*3, v___x_3903_);
v___x_3927_ = lean_st_ref_take(v_registeredJobs_3924_);
lean_inc_ref(v_job_3926_);
v___x_3928_ = l_Lake_Job_toOpaque___redArg(v_job_3926_);
v___x_3929_ = lean_array_push(v___x_3927_, v___x_3928_);
v___x_3930_ = lean_st_ref_put(v_registeredJobs_3924_, v___x_3929_);
v___x_3931_ = l_Lake_Job_renew___redArg(v_job_3926_);
if (v_isShared_3918_ == 0)
{
lean_ctor_set(v___x_3917_, 0, v___x_3931_);
v___x_3933_ = v___x_3917_;
goto v_reusejp_3932_;
}
else
{
lean_object* v_reuseFailAlloc_3934_; 
v_reuseFailAlloc_3934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3934_, 0, v___x_3931_);
lean_ctor_set(v_reuseFailAlloc_3934_, 1, v_a_3915_);
v___x_3933_ = v_reuseFailAlloc_3934_;
goto v_reusejp_3932_;
}
v_reusejp_3932_:
{
return v___x_3933_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_3909_);
return v___x_3913_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optBarrelFacetConfig___lam__2___boxed(lean_object* v___x_3939_, lean_object* v___x_3940_, lean_object* v___x_3941_, lean_object* v_pkg_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_){
_start:
{
lean_object* v_res_3950_; 
v_res_3950_ = l_Lake_Package_optBarrelFacetConfig___lam__2(v___x_3939_, v___x_3940_, v___x_3941_, v_pkg_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_);
lean_dec_ref(v___y_3947_);
lean_dec_ref(v___y_3946_);
lean_dec(v___y_3945_);
lean_dec(v___y_3944_);
return v_res_3950_;
}
}
static lean_object* _init_l_Lake_Package_optBarrelFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; lean_object* v___f_3954_; 
v___x_3951_ = l_Lake_instDataKindBool;
v___x_3952_ = l_Lake_Package_optReservoirBarrelFacet;
v___x_3953_ = l_Lake_Reservoir_lakeHeaders;
v___f_3954_ = lean_alloc_closure((void*)(l_Lake_Package_optBarrelFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_3954_, 0, v___x_3953_);
lean_closure_set(v___f_3954_, 1, v___x_3952_);
lean_closure_set(v___f_3954_, 2, v___x_3951_);
return v___f_3954_;
}
}
static lean_object* _init_l_Lake_Package_optBarrelFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_3955_; uint8_t v___x_3956_; lean_object* v___x_3957_; lean_object* v___f_3958_; lean_object* v___x_3959_; lean_object* v___x_3960_; 
v___f_3955_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_3956_ = 1;
v___x_3957_ = l_Lake_instDataKindBool;
v___f_3958_ = lean_obj_once(&l_Lake_Package_optBarrelFacetConfig___closed__0, &l_Lake_Package_optBarrelFacetConfig___closed__0_once, _init_l_Lake_Package_optBarrelFacetConfig___closed__0);
v___x_3959_ = l_Lake_Package_keyword;
v___x_3960_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_3960_, 0, v___x_3959_);
lean_ctor_set(v___x_3960_, 1, v___f_3958_);
lean_ctor_set(v___x_3960_, 2, v___x_3957_);
lean_ctor_set(v___x_3960_, 3, v___f_3955_);
lean_ctor_set_uint8(v___x_3960_, sizeof(void*)*4, v___x_3956_);
lean_ctor_set_uint8(v___x_3960_, sizeof(void*)*4 + 1, v___x_3956_);
return v___x_3960_;
}
}
static lean_object* _init_l_Lake_Package_optBarrelFacetConfig(void){
_start:
{
lean_object* v___x_3961_; 
v___x_3961_ = lean_obj_once(&l_Lake_Package_optBarrelFacetConfig___closed__1, &l_Lake_Package_optBarrelFacetConfig___closed__1_once, _init_l_Lake_Package_optBarrelFacetConfig___closed__1);
return v___x_3961_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__1(lean_object* v_baseName_3963_, lean_object* v___x_3964_, uint8_t v_success_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_, lean_object* v___y_3969_, lean_object* v___y_3970_, lean_object* v___y_3971_){
_start:
{
lean_object* v_a_3974_; lean_object* v_a_3975_; 
if (v_success_3965_ == 0)
{
lean_object* v_toBuildConfig_3996_; uint8_t v_verbosity_3997_; lean_object* v___x_3998_; lean_object* v___x_3999_; lean_object* v___x_4000_; uint8_t v___x_4001_; 
v_toBuildConfig_3996_ = lean_ctor_get(v___y_3970_, 0);
v_verbosity_3997_ = lean_ctor_get_uint8(v_toBuildConfig_3996_, sizeof(void*)*6 + 4);
v___x_3998_ = lean_box(v_verbosity_3997_);
v___x_3999_ = lean_obj_tag_nat(v___x_3998_);
lean_dec(v___x_3998_);
v___x_4000_ = lean_unsigned_to_nat(2u);
v___x_4001_ = lean_nat_dec_eq(v___x_3999_, v___x_4000_);
if (v___x_4001_ == 0)
{
lean_object* v___x_4002_; 
lean_dec(v___x_3964_);
lean_dec(v_baseName_3963_);
v___x_4002_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_3974_ = v___x_4002_;
v_a_3975_ = v___y_3971_;
goto v___jp_3973_;
}
else
{
lean_object* v___x_4003_; lean_object* v___x_4004_; lean_object* v___x_4005_; lean_object* v___x_4006_; lean_object* v___x_4007_; lean_object* v___x_4008_; lean_object* v___x_4009_; lean_object* v___x_4010_; lean_object* v___x_4011_; lean_object* v___x_4012_; 
v___x_4003_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_4004_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_3963_, v___x_4001_);
v___x_4005_ = lean_string_append(v___x_4003_, v___x_4004_);
lean_dec_ref(v___x_4004_);
v___x_4006_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4007_ = lean_string_append(v___x_4005_, v___x_4006_);
v___x_4008_ = l_Lake_Name_eraseHead(v___x_3964_);
v___x_4009_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4008_, v___x_4001_);
v___x_4010_ = lean_string_append(v___x_4007_, v___x_4009_);
lean_dec_ref(v___x_4009_);
v___x_4011_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_4012_ = lean_string_append(v___x_4010_, v___x_4011_);
v_a_3974_ = v___x_4012_;
v_a_3975_ = v___y_3971_;
goto v___jp_3973_;
}
}
else
{
lean_object* v___x_4013_; lean_object* v___x_4014_; 
lean_dec(v___x_3964_);
lean_dec(v_baseName_3963_);
v___x_4013_ = lean_box(0);
v___x_4014_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4014_, 0, v___x_4013_);
lean_ctor_set(v___x_4014_, 1, v___y_3971_);
return v___x_4014_;
}
v___jp_3973_:
{
lean_object* v_log_3976_; uint8_t v_action_3977_; uint8_t v_wantsRebuild_3978_; uint8_t v_canceled_3979_; lean_object* v_trace_3980_; lean_object* v_buildTime_3981_; lean_object* v___x_3983_; uint8_t v_isShared_3984_; uint8_t v_isSharedCheck_3995_; 
v_log_3976_ = lean_ctor_get(v_a_3975_, 0);
v_action_3977_ = lean_ctor_get_uint8(v_a_3975_, sizeof(void*)*3);
v_wantsRebuild_3978_ = lean_ctor_get_uint8(v_a_3975_, sizeof(void*)*3 + 1);
v_canceled_3979_ = lean_ctor_get_uint8(v_a_3975_, sizeof(void*)*3 + 2);
v_trace_3980_ = lean_ctor_get(v_a_3975_, 1);
v_buildTime_3981_ = lean_ctor_get(v_a_3975_, 2);
v_isSharedCheck_3995_ = !lean_is_exclusive(v_a_3975_);
if (v_isSharedCheck_3995_ == 0)
{
v___x_3983_ = v_a_3975_;
v_isShared_3984_ = v_isSharedCheck_3995_;
goto v_resetjp_3982_;
}
else
{
lean_inc(v_buildTime_3981_);
lean_inc(v_trace_3980_);
lean_inc(v_log_3976_);
lean_dec(v_a_3975_);
v___x_3983_ = lean_box(0);
v_isShared_3984_ = v_isSharedCheck_3995_;
goto v_resetjp_3982_;
}
v_resetjp_3982_:
{
lean_object* v___x_3985_; lean_object* v___x_3986_; uint8_t v___x_3987_; lean_object* v___x_3988_; lean_object* v___x_3989_; lean_object* v___x_3990_; lean_object* v___x_3992_; 
v___x_3985_ = ((lean_object*)(l_Lake_Package_barrelFacetConfig___lam__1___closed__0));
v___x_3986_ = lean_string_append(v___x_3985_, v_a_3974_);
lean_dec_ref(v_a_3974_);
v___x_3987_ = 3;
v___x_3988_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_3988_, 0, v___x_3986_);
lean_ctor_set_uint8(v___x_3988_, sizeof(void*)*1, v___x_3987_);
v___x_3989_ = lean_array_get_size(v_log_3976_);
v___x_3990_ = lean_array_push(v_log_3976_, v___x_3988_);
if (v_isShared_3984_ == 0)
{
lean_ctor_set(v___x_3983_, 0, v___x_3990_);
v___x_3992_ = v___x_3983_;
goto v_reusejp_3991_;
}
else
{
lean_object* v_reuseFailAlloc_3994_; 
v_reuseFailAlloc_3994_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_3994_, 0, v___x_3990_);
lean_ctor_set(v_reuseFailAlloc_3994_, 1, v_trace_3980_);
lean_ctor_set(v_reuseFailAlloc_3994_, 2, v_buildTime_3981_);
lean_ctor_set_uint8(v_reuseFailAlloc_3994_, sizeof(void*)*3, v_action_3977_);
lean_ctor_set_uint8(v_reuseFailAlloc_3994_, sizeof(void*)*3 + 1, v_wantsRebuild_3978_);
lean_ctor_set_uint8(v_reuseFailAlloc_3994_, sizeof(void*)*3 + 2, v_canceled_3979_);
v___x_3992_ = v_reuseFailAlloc_3994_;
goto v_reusejp_3991_;
}
v_reusejp_3991_:
{
lean_object* v___x_3993_; 
v___x_3993_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3993_, 0, v___x_3989_);
lean_ctor_set(v___x_3993_, 1, v___x_3992_);
return v___x_3993_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__1___boxed(lean_object* v_baseName_4015_, lean_object* v___x_4016_, lean_object* v_success_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_, lean_object* v___y_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_){
_start:
{
uint8_t v_success_boxed_4025_; lean_object* v_res_4026_; 
v_success_boxed_4025_ = lean_unbox(v_success_4017_);
v_res_4026_ = l_Lake_Package_barrelFacetConfig___lam__1(v_baseName_4015_, v___x_4016_, v_success_boxed_4025_, v___y_4018_, v___y_4019_, v___y_4020_, v___y_4021_, v___y_4022_, v___y_4023_);
lean_dec_ref(v___y_4022_);
lean_dec_ref(v___y_4021_);
lean_dec(v___y_4020_);
lean_dec(v___y_4019_);
lean_dec_ref(v___y_4018_);
return v_res_4026_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__2(lean_object* v___x_4027_, lean_object* v___x_4028_, lean_object* v___x_4029_, lean_object* v_pkg_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
lean_object* v_baseName_4038_; lean_object* v_keyName_4039_; lean_object* v___f_4040_; uint8_t v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; lean_object* v___x_4045_; lean_object* v___x_4046_; lean_object* v___x_4047_; lean_object* v___x_4048_; lean_object* v___x_4049_; lean_object* v___x_4050_; lean_object* v___f_4051_; uint8_t v___x_4052_; lean_object* v___x_4053_; 
v_baseName_4038_ = lean_ctor_get(v_pkg_4030_, 1);
v_keyName_4039_ = lean_ctor_get(v_pkg_4030_, 2);
lean_inc(v___x_4027_);
lean_inc_n(v_baseName_4038_, 2);
v___f_4040_ = lean_alloc_closure((void*)(l_Lake_Package_barrelFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_4040_, 0, v_baseName_4038_);
lean_closure_set(v___f_4040_, 1, v___x_4027_);
v___x_4041_ = 1;
v___x_4042_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4038_, v___x_4041_);
v___x_4043_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4044_ = lean_string_append(v___x_4042_, v___x_4043_);
v___x_4045_ = l_Lake_Name_eraseHead(v___x_4028_);
v___x_4046_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4045_, v___x_4041_);
v___x_4047_ = lean_string_append(v___x_4044_, v___x_4046_);
lean_dec_ref(v___x_4046_);
lean_inc(v_keyName_4039_);
v___x_4048_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4048_, 0, v_keyName_4039_);
v___x_4049_ = l_Lake_Package_keyword;
v___x_4050_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_4050_, 0, v___x_4048_);
lean_ctor_set(v___x_4050_, 1, v___x_4049_);
lean_ctor_set(v___x_4050_, 2, v_pkg_4030_);
lean_ctor_set(v___x_4050_, 3, v___x_4027_);
lean_inc(v___x_4029_);
v___f_4051_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_4051_, 0, v___x_4050_);
lean_closure_set(v___f_4051_, 1, v___x_4029_);
lean_closure_set(v___f_4051_, 2, v___f_4040_);
v___x_4052_ = 0;
v___x_4053_ = l_Lake_ensureJob___redArg(v___x_4029_, v___f_4051_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_);
if (lean_obj_tag(v___x_4053_) == 0)
{
lean_object* v_a_4054_; lean_object* v_a_4055_; lean_object* v___x_4057_; uint8_t v_isShared_4058_; uint8_t v_isSharedCheck_4078_; 
v_a_4054_ = lean_ctor_get(v___x_4053_, 0);
v_a_4055_ = lean_ctor_get(v___x_4053_, 1);
v_isSharedCheck_4078_ = !lean_is_exclusive(v___x_4053_);
if (v_isSharedCheck_4078_ == 0)
{
v___x_4057_ = v___x_4053_;
v_isShared_4058_ = v_isSharedCheck_4078_;
goto v_resetjp_4056_;
}
else
{
lean_inc(v_a_4055_);
lean_inc(v_a_4054_);
lean_dec(v___x_4053_);
v___x_4057_ = lean_box(0);
v_isShared_4058_ = v_isSharedCheck_4078_;
goto v_resetjp_4056_;
}
v_resetjp_4056_:
{
lean_object* v_task_4059_; lean_object* v_kind_4060_; lean_object* v___x_4062_; uint8_t v_isShared_4063_; uint8_t v_isSharedCheck_4076_; 
v_task_4059_ = lean_ctor_get(v_a_4054_, 0);
v_kind_4060_ = lean_ctor_get(v_a_4054_, 1);
v_isSharedCheck_4076_ = !lean_is_exclusive(v_a_4054_);
if (v_isSharedCheck_4076_ == 0)
{
lean_object* v_unused_4077_; 
v_unused_4077_ = lean_ctor_get(v_a_4054_, 2);
lean_dec(v_unused_4077_);
v___x_4062_ = v_a_4054_;
v_isShared_4063_ = v_isSharedCheck_4076_;
goto v_resetjp_4061_;
}
else
{
lean_inc(v_kind_4060_);
lean_inc(v_task_4059_);
lean_dec(v_a_4054_);
v___x_4062_ = lean_box(0);
v_isShared_4063_ = v_isSharedCheck_4076_;
goto v_resetjp_4061_;
}
v_resetjp_4061_:
{
lean_object* v_registeredJobs_4064_; lean_object* v_job_4066_; 
v_registeredJobs_4064_ = lean_ctor_get(v___y_4035_, 4);
if (v_isShared_4063_ == 0)
{
lean_ctor_set(v___x_4062_, 2, v___x_4047_);
v_job_4066_ = v___x_4062_;
goto v_reusejp_4065_;
}
else
{
lean_object* v_reuseFailAlloc_4075_; 
v_reuseFailAlloc_4075_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4075_, 0, v_task_4059_);
lean_ctor_set(v_reuseFailAlloc_4075_, 1, v_kind_4060_);
lean_ctor_set(v_reuseFailAlloc_4075_, 2, v___x_4047_);
v_job_4066_ = v_reuseFailAlloc_4075_;
goto v_reusejp_4065_;
}
v_reusejp_4065_:
{
lean_object* v___x_4067_; lean_object* v___x_4068_; lean_object* v___x_4069_; lean_object* v___x_4070_; lean_object* v___x_4071_; lean_object* v___x_4073_; 
lean_ctor_set_uint8(v_job_4066_, sizeof(void*)*3, v___x_4052_);
v___x_4067_ = lean_st_ref_take(v_registeredJobs_4064_);
lean_inc_ref(v_job_4066_);
v___x_4068_ = l_Lake_Job_toOpaque___redArg(v_job_4066_);
v___x_4069_ = lean_array_push(v___x_4067_, v___x_4068_);
v___x_4070_ = lean_st_ref_put(v_registeredJobs_4064_, v___x_4069_);
v___x_4071_ = l_Lake_Job_renew___redArg(v_job_4066_);
if (v_isShared_4058_ == 0)
{
lean_ctor_set(v___x_4057_, 0, v___x_4071_);
v___x_4073_ = v___x_4057_;
goto v_reusejp_4072_;
}
else
{
lean_object* v_reuseFailAlloc_4074_; 
v_reuseFailAlloc_4074_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4074_, 0, v___x_4071_);
lean_ctor_set(v_reuseFailAlloc_4074_, 1, v_a_4055_);
v___x_4073_ = v_reuseFailAlloc_4074_;
goto v_reusejp_4072_;
}
v_reusejp_4072_:
{
return v___x_4073_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_4047_);
return v___x_4053_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_barrelFacetConfig___lam__2___boxed(lean_object* v___x_4079_, lean_object* v___x_4080_, lean_object* v___x_4081_, lean_object* v_pkg_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_, lean_object* v___y_4089_){
_start:
{
lean_object* v_res_4090_; 
v_res_4090_ = l_Lake_Package_barrelFacetConfig___lam__2(v___x_4079_, v___x_4080_, v___x_4081_, v_pkg_4082_, v___y_4083_, v___y_4084_, v___y_4085_, v___y_4086_, v___y_4087_, v___y_4088_);
lean_dec_ref(v___y_4087_);
lean_dec_ref(v___y_4086_);
lean_dec(v___y_4085_);
lean_dec(v___y_4084_);
return v_res_4090_;
}
}
static lean_object* _init_l_Lake_Package_barrelFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; lean_object* v___f_4094_; 
v___x_4091_ = l_Lake_instDataKindUnit;
v___x_4092_ = l_Lake_Package_reservoirBarrelFacet;
v___x_4093_ = l_Lake_Package_optReservoirBarrelFacet;
v___f_4094_ = lean_alloc_closure((void*)(l_Lake_Package_barrelFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_4094_, 0, v___x_4093_);
lean_closure_set(v___f_4094_, 1, v___x_4092_);
lean_closure_set(v___f_4094_, 2, v___x_4091_);
return v___f_4094_;
}
}
static lean_object* _init_l_Lake_Package_barrelFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_4095_; uint8_t v___x_4096_; lean_object* v___x_4097_; lean_object* v___f_4098_; lean_object* v___x_4099_; lean_object* v___x_4100_; 
v___f_4095_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_4096_ = 1;
v___x_4097_ = l_Lake_instDataKindUnit;
v___f_4098_ = lean_obj_once(&l_Lake_Package_barrelFacetConfig___closed__0, &l_Lake_Package_barrelFacetConfig___closed__0_once, _init_l_Lake_Package_barrelFacetConfig___closed__0);
v___x_4099_ = l_Lake_Package_keyword;
v___x_4100_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_4100_, 0, v___x_4099_);
lean_ctor_set(v___x_4100_, 1, v___f_4098_);
lean_ctor_set(v___x_4100_, 2, v___x_4097_);
lean_ctor_set(v___x_4100_, 3, v___f_4095_);
lean_ctor_set_uint8(v___x_4100_, sizeof(void*)*4, v___x_4096_);
lean_ctor_set_uint8(v___x_4100_, sizeof(void*)*4 + 1, v___x_4096_);
return v___x_4100_;
}
}
static lean_object* _init_l_Lake_Package_barrelFacetConfig(void){
_start:
{
lean_object* v___x_4101_; 
v___x_4101_ = lean_obj_once(&l_Lake_Package_barrelFacetConfig___closed__1, &l_Lake_Package_barrelFacetConfig___closed__1_once, _init_l_Lake_Package_barrelFacetConfig___closed__1);
return v___x_4101_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__0(lean_object* v_pkg_4102_, lean_object* v_dir_4103_, lean_object* v_buildArchive_4104_, lean_object* v___x_4105_, lean_object* v___y_4106_, lean_object* v___y_4107_, lean_object* v___y_4108_, lean_object* v___y_4109_, lean_object* v___y_4110_, lean_object* v___y_4111_){
_start:
{
uint8_t v_r_4114_; lean_object* v___y_4115_; lean_object* v_a_4119_; lean_object* v___x_4136_; 
lean_inc_ref(v_pkg_4102_);
v___x_4136_ = l___private_Lake_Build_Package_0__Lake_Package_getReleaseUrl___redArg(v_pkg_4102_, v___y_4111_);
if (lean_obj_tag(v___x_4136_) == 0)
{
lean_object* v_a_4137_; lean_object* v_a_4138_; lean_object* v___x_4139_; lean_object* v___x_4140_; lean_object* v___x_4141_; lean_object* v___x_4142_; 
v_a_4137_ = lean_ctor_get(v___x_4136_, 0);
lean_inc(v_a_4137_);
v_a_4138_ = lean_ctor_get(v___x_4136_, 1);
lean_inc(v_a_4138_);
lean_dec_ref_known(v___x_4136_, 2);
v___x_4139_ = l_Lake_defaultLakeDir;
v___x_4140_ = l_Lake_joinRelative(v_dir_4103_, v___x_4139_);
v___x_4141_ = l_Lake_joinRelative(v___x_4140_, v_buildArchive_4104_);
v___x_4142_ = l___private_Lake_Build_Package_0__Lake_Package_fetchBuildArchive(v_pkg_4102_, v_a_4137_, v___x_4141_, v___x_4105_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_, v_a_4138_);
if (lean_obj_tag(v___x_4142_) == 0)
{
lean_object* v_a_4143_; uint8_t v___x_4144_; 
v_a_4143_ = lean_ctor_get(v___x_4142_, 1);
lean_inc(v_a_4143_);
lean_dec_ref_known(v___x_4142_, 2);
v___x_4144_ = 1;
v_r_4114_ = v___x_4144_;
v___y_4115_ = v_a_4143_;
goto v___jp_4113_;
}
else
{
lean_object* v_a_4145_; 
v_a_4145_ = lean_ctor_get(v___x_4142_, 1);
lean_inc(v_a_4145_);
lean_dec_ref_known(v___x_4142_, 2);
v_a_4119_ = v_a_4145_;
goto v___jp_4118_;
}
}
else
{
lean_object* v_a_4146_; 
lean_dec_ref(v_buildArchive_4104_);
lean_dec_ref(v_dir_4103_);
lean_dec_ref(v_pkg_4102_);
v_a_4146_ = lean_ctor_get(v___x_4136_, 1);
lean_inc(v_a_4146_);
lean_dec_ref_known(v___x_4136_, 2);
v_a_4119_ = v_a_4146_;
goto v___jp_4118_;
}
v___jp_4113_:
{
lean_object* v___x_4116_; lean_object* v___x_4117_; 
v___x_4116_ = lean_box(v_r_4114_);
v___x_4117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4117_, 0, v___x_4116_);
lean_ctor_set(v___x_4117_, 1, v___y_4115_);
return v___x_4117_;
}
v___jp_4118_:
{
lean_object* v_log_4120_; uint8_t v_action_4121_; uint8_t v_wantsRebuild_4122_; uint8_t v_canceled_4123_; lean_object* v_trace_4124_; lean_object* v_buildTime_4125_; lean_object* v___x_4127_; uint8_t v_isShared_4128_; uint8_t v_isSharedCheck_4135_; 
v_log_4120_ = lean_ctor_get(v_a_4119_, 0);
v_action_4121_ = lean_ctor_get_uint8(v_a_4119_, sizeof(void*)*3);
v_wantsRebuild_4122_ = lean_ctor_get_uint8(v_a_4119_, sizeof(void*)*3 + 1);
v_canceled_4123_ = lean_ctor_get_uint8(v_a_4119_, sizeof(void*)*3 + 2);
v_trace_4124_ = lean_ctor_get(v_a_4119_, 1);
v_buildTime_4125_ = lean_ctor_get(v_a_4119_, 2);
v_isSharedCheck_4135_ = !lean_is_exclusive(v_a_4119_);
if (v_isSharedCheck_4135_ == 0)
{
v___x_4127_ = v_a_4119_;
v_isShared_4128_ = v_isSharedCheck_4135_;
goto v_resetjp_4126_;
}
else
{
lean_inc(v_buildTime_4125_);
lean_inc(v_trace_4124_);
lean_inc(v_log_4120_);
lean_dec(v_a_4119_);
v___x_4127_ = lean_box(0);
v_isShared_4128_ = v_isSharedCheck_4135_;
goto v_resetjp_4126_;
}
v_resetjp_4126_:
{
uint8_t v___x_4129_; uint8_t v___x_4130_; lean_object* v___x_4132_; 
v___x_4129_ = 4;
v___x_4130_ = l_Lake_JobAction_merge(v_action_4121_, v___x_4129_);
if (v_isShared_4128_ == 0)
{
v___x_4132_ = v___x_4127_;
goto v_reusejp_4131_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_log_4120_);
lean_ctor_set(v_reuseFailAlloc_4134_, 1, v_trace_4124_);
lean_ctor_set(v_reuseFailAlloc_4134_, 2, v_buildTime_4125_);
lean_ctor_set_uint8(v_reuseFailAlloc_4134_, sizeof(void*)*3 + 1, v_wantsRebuild_4122_);
lean_ctor_set_uint8(v_reuseFailAlloc_4134_, sizeof(void*)*3 + 2, v_canceled_4123_);
v___x_4132_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4131_;
}
v_reusejp_4131_:
{
uint8_t v___x_4133_; 
lean_ctor_set_uint8(v___x_4132_, sizeof(void*)*3, v___x_4130_);
v___x_4133_ = 0;
v_r_4114_ = v___x_4133_;
v___y_4115_ = v___x_4132_;
goto v___jp_4113_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__0___boxed(lean_object* v_pkg_4147_, lean_object* v_dir_4148_, lean_object* v_buildArchive_4149_, lean_object* v___x_4150_, lean_object* v___y_4151_, lean_object* v___y_4152_, lean_object* v___y_4153_, lean_object* v___y_4154_, lean_object* v___y_4155_, lean_object* v___y_4156_, lean_object* v___y_4157_){
_start:
{
lean_object* v_res_4158_; 
v_res_4158_ = l_Lake_Package_optGitHubReleaseFacetConfig___lam__0(v_pkg_4147_, v_dir_4148_, v_buildArchive_4149_, v___x_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_);
lean_dec_ref(v___y_4155_);
lean_dec_ref(v___y_4154_);
lean_dec(v___y_4153_);
lean_dec(v___y_4152_);
lean_dec_ref(v___y_4151_);
lean_dec_ref(v___x_4150_);
return v_res_4158_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__2(lean_object* v___x_4159_, lean_object* v___x_4160_, lean_object* v___x_4161_, lean_object* v___x_4162_, lean_object* v_pkg_4163_, lean_object* v___y_4164_, lean_object* v___y_4165_, lean_object* v___y_4166_, lean_object* v___y_4167_, lean_object* v___y_4168_, lean_object* v___y_4169_){
_start:
{
lean_object* v_baseName_4171_; lean_object* v_dir_4172_; lean_object* v_buildArchive_4173_; lean_object* v___f_4174_; uint8_t v___x_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; lean_object* v___x_4180_; lean_object* v___x_4181_; lean_object* v___x_4182_; lean_object* v___f_4183_; lean_object* v___x_4184_; 
v_baseName_4171_ = lean_ctor_get(v_pkg_4163_, 1);
lean_inc(v_baseName_4171_);
v_dir_4172_ = lean_ctor_get(v_pkg_4163_, 4);
lean_inc_ref(v_dir_4172_);
v_buildArchive_4173_ = lean_ctor_get(v_pkg_4163_, 22);
lean_inc_ref(v_buildArchive_4173_);
v___f_4174_ = lean_alloc_closure((void*)(l_Lake_Package_optGitHubReleaseFacetConfig___lam__0___boxed), 11, 4);
lean_closure_set(v___f_4174_, 0, v_pkg_4163_);
lean_closure_set(v___f_4174_, 1, v_dir_4172_);
lean_closure_set(v___f_4174_, 2, v_buildArchive_4173_);
lean_closure_set(v___f_4174_, 3, v___x_4159_);
v___x_4175_ = 1;
v___x_4176_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4171_, v___x_4175_);
v___x_4177_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4178_ = lean_string_append(v___x_4176_, v___x_4177_);
v___x_4179_ = l_Lake_Name_eraseHead(v___x_4160_);
v___x_4180_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4179_, v___x_4175_);
v___x_4181_ = lean_string_append(v___x_4178_, v___x_4180_);
lean_dec_ref(v___x_4180_);
v___x_4182_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
lean_inc(v___x_4161_);
v___f_4183_ = lean_alloc_closure((void*)(l_Lake_Package_optArtifactCacheFacetConfig___lam__1___boxed), 11, 4);
lean_closure_set(v___f_4183_, 0, v___x_4161_);
lean_closure_set(v___f_4183_, 1, v___f_4174_);
lean_closure_set(v___f_4183_, 2, v___x_4162_);
lean_closure_set(v___f_4183_, 3, v___x_4182_);
v___x_4184_ = l_Lake_ensureJob___redArg(v___x_4161_, v___f_4183_, v___y_4164_, v___y_4165_, v___y_4166_, v___y_4167_, v___y_4168_, v___y_4169_);
if (lean_obj_tag(v___x_4184_) == 0)
{
lean_object* v_a_4185_; lean_object* v_a_4186_; lean_object* v___x_4188_; uint8_t v_isShared_4189_; uint8_t v_isSharedCheck_4209_; 
v_a_4185_ = lean_ctor_get(v___x_4184_, 0);
v_a_4186_ = lean_ctor_get(v___x_4184_, 1);
v_isSharedCheck_4209_ = !lean_is_exclusive(v___x_4184_);
if (v_isSharedCheck_4209_ == 0)
{
v___x_4188_ = v___x_4184_;
v_isShared_4189_ = v_isSharedCheck_4209_;
goto v_resetjp_4187_;
}
else
{
lean_inc(v_a_4186_);
lean_inc(v_a_4185_);
lean_dec(v___x_4184_);
v___x_4188_ = lean_box(0);
v_isShared_4189_ = v_isSharedCheck_4209_;
goto v_resetjp_4187_;
}
v_resetjp_4187_:
{
lean_object* v_task_4190_; lean_object* v_kind_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4207_; 
v_task_4190_ = lean_ctor_get(v_a_4185_, 0);
v_kind_4191_ = lean_ctor_get(v_a_4185_, 1);
v_isSharedCheck_4207_ = !lean_is_exclusive(v_a_4185_);
if (v_isSharedCheck_4207_ == 0)
{
lean_object* v_unused_4208_; 
v_unused_4208_ = lean_ctor_get(v_a_4185_, 2);
lean_dec(v_unused_4208_);
v___x_4193_ = v_a_4185_;
v_isShared_4194_ = v_isSharedCheck_4207_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_kind_4191_);
lean_inc(v_task_4190_);
lean_dec(v_a_4185_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4207_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v_registeredJobs_4195_; lean_object* v_job_4197_; 
v_registeredJobs_4195_ = lean_ctor_get(v___y_4168_, 4);
if (v_isShared_4194_ == 0)
{
lean_ctor_set(v___x_4193_, 2, v___x_4181_);
v_job_4197_ = v___x_4193_;
goto v_reusejp_4196_;
}
else
{
lean_object* v_reuseFailAlloc_4206_; 
v_reuseFailAlloc_4206_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4206_, 0, v_task_4190_);
lean_ctor_set(v_reuseFailAlloc_4206_, 1, v_kind_4191_);
lean_ctor_set(v_reuseFailAlloc_4206_, 2, v___x_4181_);
v_job_4197_ = v_reuseFailAlloc_4206_;
goto v_reusejp_4196_;
}
v_reusejp_4196_:
{
lean_object* v___x_4198_; lean_object* v___x_4199_; lean_object* v___x_4200_; lean_object* v___x_4201_; lean_object* v___x_4202_; lean_object* v___x_4204_; 
lean_ctor_set_uint8(v_job_4197_, sizeof(void*)*3, v___x_4175_);
v___x_4198_ = lean_st_ref_take(v_registeredJobs_4195_);
lean_inc_ref(v_job_4197_);
v___x_4199_ = l_Lake_Job_toOpaque___redArg(v_job_4197_);
v___x_4200_ = lean_array_push(v___x_4198_, v___x_4199_);
v___x_4201_ = lean_st_ref_put(v_registeredJobs_4195_, v___x_4200_);
v___x_4202_ = l_Lake_Job_renew___redArg(v_job_4197_);
if (v_isShared_4189_ == 0)
{
lean_ctor_set(v___x_4188_, 0, v___x_4202_);
v___x_4204_ = v___x_4188_;
goto v_reusejp_4203_;
}
else
{
lean_object* v_reuseFailAlloc_4205_; 
v_reuseFailAlloc_4205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4205_, 0, v___x_4202_);
lean_ctor_set(v_reuseFailAlloc_4205_, 1, v_a_4186_);
v___x_4204_ = v_reuseFailAlloc_4205_;
goto v_reusejp_4203_;
}
v_reusejp_4203_:
{
return v___x_4204_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_4181_);
return v___x_4184_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_optGitHubReleaseFacetConfig___lam__2___boxed(lean_object* v___x_4210_, lean_object* v___x_4211_, lean_object* v___x_4212_, lean_object* v___x_4213_, lean_object* v_pkg_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_){
_start:
{
lean_object* v_res_4222_; 
v_res_4222_ = l_Lake_Package_optGitHubReleaseFacetConfig___lam__2(v___x_4210_, v___x_4211_, v___x_4212_, v___x_4213_, v_pkg_4214_, v___y_4215_, v___y_4216_, v___y_4217_, v___y_4218_, v___y_4219_, v___y_4220_);
lean_dec_ref(v___y_4219_);
lean_dec_ref(v___y_4218_);
lean_dec(v___y_4217_);
lean_dec(v___y_4216_);
return v_res_4222_;
}
}
static lean_object* _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__1(void){
_start:
{
lean_object* v___x_4225_; lean_object* v___x_4226_; lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___f_4229_; 
v___x_4225_ = lean_unsigned_to_nat(0u);
v___x_4226_ = l_Lake_instDataKindBool;
v___x_4227_ = l_Lake_Package_optGitHubReleaseFacet;
v___x_4228_ = ((lean_object*)(l_Lake_Package_optGitHubReleaseFacetConfig___closed__0));
v___f_4229_ = lean_alloc_closure((void*)(l_Lake_Package_optGitHubReleaseFacetConfig___lam__2___boxed), 12, 4);
lean_closure_set(v___f_4229_, 0, v___x_4228_);
lean_closure_set(v___f_4229_, 1, v___x_4227_);
lean_closure_set(v___f_4229_, 2, v___x_4226_);
lean_closure_set(v___f_4229_, 3, v___x_4225_);
return v___f_4229_;
}
}
static lean_object* _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__2(void){
_start:
{
lean_object* v___f_4230_; uint8_t v___x_4231_; lean_object* v___x_4232_; lean_object* v___f_4233_; lean_object* v___x_4234_; lean_object* v___x_4235_; 
v___f_4230_ = ((lean_object*)(l_Lake_Package_optBuildCacheFacetConfig___closed__1));
v___x_4231_ = 1;
v___x_4232_ = l_Lake_instDataKindBool;
v___f_4233_ = lean_obj_once(&l_Lake_Package_optGitHubReleaseFacetConfig___closed__1, &l_Lake_Package_optGitHubReleaseFacetConfig___closed__1_once, _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__1);
v___x_4234_ = l_Lake_Package_keyword;
v___x_4235_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_4235_, 0, v___x_4234_);
lean_ctor_set(v___x_4235_, 1, v___f_4233_);
lean_ctor_set(v___x_4235_, 2, v___x_4232_);
lean_ctor_set(v___x_4235_, 3, v___f_4230_);
lean_ctor_set_uint8(v___x_4235_, sizeof(void*)*4, v___x_4231_);
lean_ctor_set_uint8(v___x_4235_, sizeof(void*)*4 + 1, v___x_4231_);
return v___x_4235_;
}
}
static lean_object* _init_l_Lake_Package_optGitHubReleaseFacetConfig(void){
_start:
{
lean_object* v___x_4236_; 
v___x_4236_ = lean_obj_once(&l_Lake_Package_optGitHubReleaseFacetConfig___closed__2, &l_Lake_Package_optGitHubReleaseFacetConfig___closed__2_once, _init_l_Lake_Package_optGitHubReleaseFacetConfig___closed__2);
return v___x_4236_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1(lean_object* v_baseName_4238_, lean_object* v___x_4239_, uint8_t v_success_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_){
_start:
{
lean_object* v_a_4249_; lean_object* v_a_4250_; 
if (v_success_4240_ == 0)
{
lean_object* v_toBuildConfig_4271_; uint8_t v_verbosity_4272_; lean_object* v___x_4273_; lean_object* v___x_4274_; lean_object* v___x_4275_; uint8_t v___x_4276_; 
v_toBuildConfig_4271_ = lean_ctor_get(v___y_4245_, 0);
v_verbosity_4272_ = lean_ctor_get_uint8(v_toBuildConfig_4271_, sizeof(void*)*6 + 4);
v___x_4273_ = lean_box(v_verbosity_4272_);
v___x_4274_ = lean_obj_tag_nat(v___x_4273_);
lean_dec(v___x_4273_);
v___x_4275_ = lean_unsigned_to_nat(2u);
v___x_4276_ = lean_nat_dec_eq(v___x_4274_, v___x_4275_);
if (v___x_4276_ == 0)
{
lean_object* v___x_4277_; 
lean_dec(v___x_4239_);
lean_dec(v_baseName_4238_);
v___x_4277_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__0));
v_a_4249_ = v___x_4277_;
v_a_4250_ = v___y_4246_;
goto v___jp_4248_;
}
else
{
lean_object* v___x_4278_; lean_object* v___x_4279_; lean_object* v___x_4280_; lean_object* v___x_4281_; lean_object* v___x_4282_; lean_object* v___x_4283_; lean_object* v___x_4284_; lean_object* v___x_4285_; lean_object* v___x_4286_; lean_object* v___x_4287_; 
v___x_4278_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__1));
v___x_4279_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4238_, v___x_4276_);
v___x_4280_ = lean_string_append(v___x_4278_, v___x_4279_);
lean_dec_ref(v___x_4279_);
v___x_4281_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4282_ = lean_string_append(v___x_4280_, v___x_4281_);
v___x_4283_ = l_Lake_Name_eraseHead(v___x_4239_);
v___x_4284_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4283_, v___x_4276_);
v___x_4285_ = lean_string_append(v___x_4282_, v___x_4284_);
lean_dec_ref(v___x_4284_);
v___x_4286_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__3));
v___x_4287_ = lean_string_append(v___x_4285_, v___x_4286_);
v_a_4249_ = v___x_4287_;
v_a_4250_ = v___y_4246_;
goto v___jp_4248_;
}
}
else
{
lean_object* v___x_4288_; lean_object* v___x_4289_; 
lean_dec(v___x_4239_);
lean_dec(v_baseName_4238_);
v___x_4288_ = lean_box(0);
v___x_4289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4289_, 0, v___x_4288_);
lean_ctor_set(v___x_4289_, 1, v___y_4246_);
return v___x_4289_;
}
v___jp_4248_:
{
lean_object* v_log_4251_; uint8_t v_action_4252_; uint8_t v_wantsRebuild_4253_; uint8_t v_canceled_4254_; lean_object* v_trace_4255_; lean_object* v_buildTime_4256_; lean_object* v___x_4258_; uint8_t v_isShared_4259_; uint8_t v_isSharedCheck_4270_; 
v_log_4251_ = lean_ctor_get(v_a_4250_, 0);
v_action_4252_ = lean_ctor_get_uint8(v_a_4250_, sizeof(void*)*3);
v_wantsRebuild_4253_ = lean_ctor_get_uint8(v_a_4250_, sizeof(void*)*3 + 1);
v_canceled_4254_ = lean_ctor_get_uint8(v_a_4250_, sizeof(void*)*3 + 2);
v_trace_4255_ = lean_ctor_get(v_a_4250_, 1);
v_buildTime_4256_ = lean_ctor_get(v_a_4250_, 2);
v_isSharedCheck_4270_ = !lean_is_exclusive(v_a_4250_);
if (v_isSharedCheck_4270_ == 0)
{
v___x_4258_ = v_a_4250_;
v_isShared_4259_ = v_isSharedCheck_4270_;
goto v_resetjp_4257_;
}
else
{
lean_inc(v_buildTime_4256_);
lean_inc(v_trace_4255_);
lean_inc(v_log_4251_);
lean_dec(v_a_4250_);
v___x_4258_ = lean_box(0);
v_isShared_4259_ = v_isSharedCheck_4270_;
goto v_resetjp_4257_;
}
v_resetjp_4257_:
{
lean_object* v___x_4260_; lean_object* v___x_4261_; uint8_t v___x_4262_; lean_object* v___x_4263_; lean_object* v___x_4264_; lean_object* v___x_4265_; lean_object* v___x_4267_; 
v___x_4260_ = ((lean_object*)(l_Lake_Package_gitHubReleaseFacetConfig___lam__1___closed__0));
v___x_4261_ = lean_string_append(v___x_4260_, v_a_4249_);
lean_dec_ref(v_a_4249_);
v___x_4262_ = 3;
v___x_4263_ = lean_alloc_ctor(0, 1, 1);
lean_ctor_set(v___x_4263_, 0, v___x_4261_);
lean_ctor_set_uint8(v___x_4263_, sizeof(void*)*1, v___x_4262_);
v___x_4264_ = lean_array_get_size(v_log_4251_);
v___x_4265_ = lean_array_push(v_log_4251_, v___x_4263_);
if (v_isShared_4259_ == 0)
{
lean_ctor_set(v___x_4258_, 0, v___x_4265_);
v___x_4267_ = v___x_4258_;
goto v_reusejp_4266_;
}
else
{
lean_object* v_reuseFailAlloc_4269_; 
v_reuseFailAlloc_4269_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4269_, 0, v___x_4265_);
lean_ctor_set(v_reuseFailAlloc_4269_, 1, v_trace_4255_);
lean_ctor_set(v_reuseFailAlloc_4269_, 2, v_buildTime_4256_);
lean_ctor_set_uint8(v_reuseFailAlloc_4269_, sizeof(void*)*3, v_action_4252_);
lean_ctor_set_uint8(v_reuseFailAlloc_4269_, sizeof(void*)*3 + 1, v_wantsRebuild_4253_);
lean_ctor_set_uint8(v_reuseFailAlloc_4269_, sizeof(void*)*3 + 2, v_canceled_4254_);
v___x_4267_ = v_reuseFailAlloc_4269_;
goto v_reusejp_4266_;
}
v_reusejp_4266_:
{
lean_object* v___x_4268_; 
v___x_4268_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4268_, 0, v___x_4264_);
lean_ctor_set(v___x_4268_, 1, v___x_4267_);
return v___x_4268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__1___boxed(lean_object* v_baseName_4290_, lean_object* v___x_4291_, lean_object* v_success_4292_, lean_object* v___y_4293_, lean_object* v___y_4294_, lean_object* v___y_4295_, lean_object* v___y_4296_, lean_object* v___y_4297_, lean_object* v___y_4298_, lean_object* v___y_4299_){
_start:
{
uint8_t v_success_boxed_4300_; lean_object* v_res_4301_; 
v_success_boxed_4300_ = lean_unbox(v_success_4292_);
v_res_4301_ = l_Lake_Package_gitHubReleaseFacetConfig___lam__1(v_baseName_4290_, v___x_4291_, v_success_boxed_4300_, v___y_4293_, v___y_4294_, v___y_4295_, v___y_4296_, v___y_4297_, v___y_4298_);
lean_dec_ref(v___y_4297_);
lean_dec_ref(v___y_4296_);
lean_dec(v___y_4295_);
lean_dec(v___y_4294_);
lean_dec_ref(v___y_4293_);
return v_res_4301_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__2(lean_object* v___x_4302_, lean_object* v___x_4303_, lean_object* v___x_4304_, lean_object* v_pkg_4305_, lean_object* v___y_4306_, lean_object* v___y_4307_, lean_object* v___y_4308_, lean_object* v___y_4309_, lean_object* v___y_4310_, lean_object* v___y_4311_){
_start:
{
lean_object* v_baseName_4313_; lean_object* v_keyName_4314_; lean_object* v___f_4315_; uint8_t v___x_4316_; lean_object* v___x_4317_; lean_object* v___x_4318_; lean_object* v___x_4319_; lean_object* v___x_4320_; lean_object* v___x_4321_; lean_object* v___x_4322_; lean_object* v___x_4323_; lean_object* v___x_4324_; lean_object* v___x_4325_; lean_object* v___f_4326_; uint8_t v___x_4327_; lean_object* v___x_4328_; 
v_baseName_4313_ = lean_ctor_get(v_pkg_4305_, 1);
v_keyName_4314_ = lean_ctor_get(v_pkg_4305_, 2);
lean_inc(v___x_4302_);
lean_inc_n(v_baseName_4313_, 2);
v___f_4315_ = lean_alloc_closure((void*)(l_Lake_Package_gitHubReleaseFacetConfig___lam__1___boxed), 10, 2);
lean_closure_set(v___f_4315_, 0, v_baseName_4313_);
lean_closure_set(v___f_4315_, 1, v___x_4302_);
v___x_4316_ = 1;
v___x_4317_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_baseName_4313_, v___x_4316_);
v___x_4318_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_optFacetDetails___redArg___closed__2));
v___x_4319_ = lean_string_append(v___x_4317_, v___x_4318_);
v___x_4320_ = l_Lake_Name_eraseHead(v___x_4303_);
v___x_4321_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_4320_, v___x_4316_);
v___x_4322_ = lean_string_append(v___x_4319_, v___x_4321_);
lean_dec_ref(v___x_4321_);
lean_inc(v_keyName_4314_);
v___x_4323_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4323_, 0, v_keyName_4314_);
v___x_4324_ = l_Lake_Package_keyword;
v___x_4325_ = lean_alloc_ctor(1, 4, 0);
lean_ctor_set(v___x_4325_, 0, v___x_4323_);
lean_ctor_set(v___x_4325_, 1, v___x_4324_);
lean_ctor_set(v___x_4325_, 2, v_pkg_4305_);
lean_ctor_set(v___x_4325_, 3, v___x_4302_);
lean_inc(v___x_4304_);
v___f_4326_ = lean_alloc_closure((void*)(l___private_Lake_Build_Package_0__Lake_mkBuildCacheFacetConfig___redArg___lam__1___boxed), 10, 3);
lean_closure_set(v___f_4326_, 0, v___x_4325_);
lean_closure_set(v___f_4326_, 1, v___x_4304_);
lean_closure_set(v___f_4326_, 2, v___f_4315_);
v___x_4327_ = 0;
v___x_4328_ = l_Lake_ensureJob___redArg(v___x_4304_, v___f_4326_, v___y_4306_, v___y_4307_, v___y_4308_, v___y_4309_, v___y_4310_, v___y_4311_);
if (lean_obj_tag(v___x_4328_) == 0)
{
lean_object* v_a_4329_; lean_object* v_a_4330_; lean_object* v___x_4332_; uint8_t v_isShared_4333_; uint8_t v_isSharedCheck_4353_; 
v_a_4329_ = lean_ctor_get(v___x_4328_, 0);
v_a_4330_ = lean_ctor_get(v___x_4328_, 1);
v_isSharedCheck_4353_ = !lean_is_exclusive(v___x_4328_);
if (v_isSharedCheck_4353_ == 0)
{
v___x_4332_ = v___x_4328_;
v_isShared_4333_ = v_isSharedCheck_4353_;
goto v_resetjp_4331_;
}
else
{
lean_inc(v_a_4330_);
lean_inc(v_a_4329_);
lean_dec(v___x_4328_);
v___x_4332_ = lean_box(0);
v_isShared_4333_ = v_isSharedCheck_4353_;
goto v_resetjp_4331_;
}
v_resetjp_4331_:
{
lean_object* v_task_4334_; lean_object* v_kind_4335_; lean_object* v___x_4337_; uint8_t v_isShared_4338_; uint8_t v_isSharedCheck_4351_; 
v_task_4334_ = lean_ctor_get(v_a_4329_, 0);
v_kind_4335_ = lean_ctor_get(v_a_4329_, 1);
v_isSharedCheck_4351_ = !lean_is_exclusive(v_a_4329_);
if (v_isSharedCheck_4351_ == 0)
{
lean_object* v_unused_4352_; 
v_unused_4352_ = lean_ctor_get(v_a_4329_, 2);
lean_dec(v_unused_4352_);
v___x_4337_ = v_a_4329_;
v_isShared_4338_ = v_isSharedCheck_4351_;
goto v_resetjp_4336_;
}
else
{
lean_inc(v_kind_4335_);
lean_inc(v_task_4334_);
lean_dec(v_a_4329_);
v___x_4337_ = lean_box(0);
v_isShared_4338_ = v_isSharedCheck_4351_;
goto v_resetjp_4336_;
}
v_resetjp_4336_:
{
lean_object* v_registeredJobs_4339_; lean_object* v_job_4341_; 
v_registeredJobs_4339_ = lean_ctor_get(v___y_4310_, 4);
if (v_isShared_4338_ == 0)
{
lean_ctor_set(v___x_4337_, 2, v___x_4322_);
v_job_4341_ = v___x_4337_;
goto v_reusejp_4340_;
}
else
{
lean_object* v_reuseFailAlloc_4350_; 
v_reuseFailAlloc_4350_ = lean_alloc_ctor(0, 3, 1);
lean_ctor_set(v_reuseFailAlloc_4350_, 0, v_task_4334_);
lean_ctor_set(v_reuseFailAlloc_4350_, 1, v_kind_4335_);
lean_ctor_set(v_reuseFailAlloc_4350_, 2, v___x_4322_);
v_job_4341_ = v_reuseFailAlloc_4350_;
goto v_reusejp_4340_;
}
v_reusejp_4340_:
{
lean_object* v___x_4342_; lean_object* v___x_4343_; lean_object* v___x_4344_; lean_object* v___x_4345_; lean_object* v___x_4346_; lean_object* v___x_4348_; 
lean_ctor_set_uint8(v_job_4341_, sizeof(void*)*3, v___x_4327_);
v___x_4342_ = lean_st_ref_take(v_registeredJobs_4339_);
lean_inc_ref(v_job_4341_);
v___x_4343_ = l_Lake_Job_toOpaque___redArg(v_job_4341_);
v___x_4344_ = lean_array_push(v___x_4342_, v___x_4343_);
v___x_4345_ = lean_st_ref_put(v_registeredJobs_4339_, v___x_4344_);
v___x_4346_ = l_Lake_Job_renew___redArg(v_job_4341_);
if (v_isShared_4333_ == 0)
{
lean_ctor_set(v___x_4332_, 0, v___x_4346_);
v___x_4348_ = v___x_4332_;
goto v_reusejp_4347_;
}
else
{
lean_object* v_reuseFailAlloc_4349_; 
v_reuseFailAlloc_4349_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4349_, 0, v___x_4346_);
lean_ctor_set(v_reuseFailAlloc_4349_, 1, v_a_4330_);
v___x_4348_ = v_reuseFailAlloc_4349_;
goto v_reusejp_4347_;
}
v_reusejp_4347_:
{
return v___x_4348_;
}
}
}
}
}
else
{
lean_dec_ref(v___x_4322_);
return v___x_4328_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_gitHubReleaseFacetConfig___lam__2___boxed(lean_object* v___x_4354_, lean_object* v___x_4355_, lean_object* v___x_4356_, lean_object* v_pkg_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_, lean_object* v___y_4364_){
_start:
{
lean_object* v_res_4365_; 
v_res_4365_ = l_Lake_Package_gitHubReleaseFacetConfig___lam__2(v___x_4354_, v___x_4355_, v___x_4356_, v_pkg_4357_, v___y_4358_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_, v___y_4363_);
lean_dec_ref(v___y_4362_);
lean_dec_ref(v___y_4361_);
lean_dec(v___y_4360_);
lean_dec(v___y_4359_);
return v_res_4365_;
}
}
static lean_object* _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__0(void){
_start:
{
lean_object* v___x_4366_; lean_object* v___x_4367_; lean_object* v___x_4368_; lean_object* v___f_4369_; 
v___x_4366_ = l_Lake_instDataKindUnit;
v___x_4367_ = l_Lake_Package_gitHubReleaseFacet;
v___x_4368_ = l_Lake_Package_optGitHubReleaseFacet;
v___f_4369_ = lean_alloc_closure((void*)(l_Lake_Package_gitHubReleaseFacetConfig___lam__2___boxed), 11, 3);
lean_closure_set(v___f_4369_, 0, v___x_4368_);
lean_closure_set(v___f_4369_, 1, v___x_4367_);
lean_closure_set(v___f_4369_, 2, v___x_4366_);
return v___f_4369_;
}
}
static lean_object* _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__1(void){
_start:
{
lean_object* v___f_4370_; uint8_t v___x_4371_; lean_object* v___x_4372_; lean_object* v___f_4373_; lean_object* v___x_4374_; lean_object* v___x_4375_; 
v___f_4370_ = ((lean_object*)(l_Lake_Package_extraDepFacetConfig___closed__0));
v___x_4371_ = 1;
v___x_4372_ = l_Lake_instDataKindUnit;
v___f_4373_ = lean_obj_once(&l_Lake_Package_gitHubReleaseFacetConfig___closed__0, &l_Lake_Package_gitHubReleaseFacetConfig___closed__0_once, _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__0);
v___x_4374_ = l_Lake_Package_keyword;
v___x_4375_ = lean_alloc_ctor(0, 4, 2);
lean_ctor_set(v___x_4375_, 0, v___x_4374_);
lean_ctor_set(v___x_4375_, 1, v___f_4373_);
lean_ctor_set(v___x_4375_, 2, v___x_4372_);
lean_ctor_set(v___x_4375_, 3, v___f_4370_);
lean_ctor_set_uint8(v___x_4375_, sizeof(void*)*4, v___x_4371_);
lean_ctor_set_uint8(v___x_4375_, sizeof(void*)*4 + 1, v___x_4371_);
return v___x_4375_;
}
}
static lean_object* _init_l_Lake_Package_gitHubReleaseFacetConfig(void){
_start:
{
lean_object* v___x_4376_; 
v___x_4376_ = lean_obj_once(&l_Lake_Package_gitHubReleaseFacetConfig___closed__1, &l_Lake_Package_gitHubReleaseFacetConfig___closed__1_once, _init_l_Lake_Package_gitHubReleaseFacetConfig___closed__1);
return v___x_4376_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___lam__0(lean_object* v_build_4377_, uint8_t v_x_4378_, lean_object* v___y_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_){
_start:
{
lean_object* v_log_4386_; uint8_t v_action_4387_; uint8_t v_wantsRebuild_4388_; uint8_t v_canceled_4389_; lean_object* v_buildTime_4390_; lean_object* v___x_4392_; uint8_t v_isShared_4393_; uint8_t v_isSharedCheck_4399_; 
v_log_4386_ = lean_ctor_get(v___y_4384_, 0);
v_action_4387_ = lean_ctor_get_uint8(v___y_4384_, sizeof(void*)*3);
v_wantsRebuild_4388_ = lean_ctor_get_uint8(v___y_4384_, sizeof(void*)*3 + 1);
v_canceled_4389_ = lean_ctor_get_uint8(v___y_4384_, sizeof(void*)*3 + 2);
v_buildTime_4390_ = lean_ctor_get(v___y_4384_, 2);
v_isSharedCheck_4399_ = !lean_is_exclusive(v___y_4384_);
if (v_isSharedCheck_4399_ == 0)
{
lean_object* v_unused_4400_; 
v_unused_4400_ = lean_ctor_get(v___y_4384_, 1);
lean_dec(v_unused_4400_);
v___x_4392_ = v___y_4384_;
v_isShared_4393_ = v_isSharedCheck_4399_;
goto v_resetjp_4391_;
}
else
{
lean_inc(v_buildTime_4390_);
lean_inc(v_log_4386_);
lean_dec(v___y_4384_);
v___x_4392_ = lean_box(0);
v_isShared_4393_ = v_isSharedCheck_4399_;
goto v_resetjp_4391_;
}
v_resetjp_4391_:
{
lean_object* v___x_4394_; lean_object* v___x_4396_; 
v___x_4394_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
if (v_isShared_4393_ == 0)
{
lean_ctor_set(v___x_4392_, 1, v___x_4394_);
v___x_4396_ = v___x_4392_;
goto v_reusejp_4395_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v_log_4386_);
lean_ctor_set(v_reuseFailAlloc_4398_, 1, v___x_4394_);
lean_ctor_set(v_reuseFailAlloc_4398_, 2, v_buildTime_4390_);
lean_ctor_set_uint8(v_reuseFailAlloc_4398_, sizeof(void*)*3, v_action_4387_);
lean_ctor_set_uint8(v_reuseFailAlloc_4398_, sizeof(void*)*3 + 1, v_wantsRebuild_4388_);
lean_ctor_set_uint8(v_reuseFailAlloc_4398_, sizeof(void*)*3 + 2, v_canceled_4389_);
v___x_4396_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4395_;
}
v_reusejp_4395_:
{
lean_object* v___x_4397_; 
lean_inc_ref(v___y_4383_);
lean_inc_ref(v___y_4382_);
lean_inc(v___y_4381_);
lean_inc(v___y_4380_);
v___x_4397_ = lean_apply_7(v_build_4377_, v___y_4379_, v___y_4380_, v___y_4381_, v___y_4382_, v___y_4383_, v___x_4396_, lean_box(0));
return v___x_4397_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___lam__0___boxed(lean_object* v_build_4401_, lean_object* v_x_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_, lean_object* v___y_4406_, lean_object* v___y_4407_, lean_object* v___y_4408_, lean_object* v___y_4409_){
_start:
{
uint8_t v_x_1605__boxed_4410_; lean_object* v_res_4411_; 
v_x_1605__boxed_4410_ = lean_unbox(v_x_4402_);
v_res_4411_ = l_Lake_Package_afterBuildCacheAsync___redArg___lam__0(v_build_4401_, v_x_1605__boxed_4410_, v___y_4403_, v___y_4404_, v___y_4405_, v___y_4406_, v___y_4407_, v___y_4408_);
lean_dec_ref(v___y_4407_);
lean_dec_ref(v___y_4406_);
lean_dec(v___y_4405_);
lean_dec(v___y_4404_);
return v_res_4411_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg(lean_object* v_self_4412_, lean_object* v_build_4413_, lean_object* v_a_4414_, lean_object* v_a_4415_, lean_object* v_a_4416_, lean_object* v_a_4417_, lean_object* v_a_4418_, lean_object* v_a_4419_){
_start:
{
lean_object* v_wsIdx_4421_; lean_object* v___x_4422_; uint8_t v___x_4423_; 
v_wsIdx_4421_ = lean_ctor_get(v_self_4412_, 0);
v___x_4422_ = lean_unsigned_to_nat(0u);
v___x_4423_ = lean_nat_dec_eq(v_wsIdx_4421_, v___x_4422_);
if (v___x_4423_ == 0)
{
lean_object* v___f_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; 
v___f_4424_ = lean_alloc_closure((void*)(l_Lake_Package_afterBuildCacheAsync___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4424_, 0, v_build_4413_);
v___x_4425_ = lean_box(0);
lean_inc_ref(v_a_4414_);
v___x_4426_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_4412_, v_a_4414_, v_a_4415_, v_a_4416_, v_a_4417_, v_a_4418_, v_a_4419_);
if (lean_obj_tag(v___x_4426_) == 0)
{
lean_object* v_a_4427_; lean_object* v_a_4428_; lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4437_; 
v_a_4427_ = lean_ctor_get(v___x_4426_, 0);
v_a_4428_ = lean_ctor_get(v___x_4426_, 1);
v_isSharedCheck_4437_ = !lean_is_exclusive(v___x_4426_);
if (v_isSharedCheck_4437_ == 0)
{
v___x_4430_ = v___x_4426_;
v_isShared_4431_ = v_isSharedCheck_4437_;
goto v_resetjp_4429_;
}
else
{
lean_inc(v_a_4428_);
lean_inc(v_a_4427_);
lean_dec(v___x_4426_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4437_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
lean_object* v___x_4432_; lean_object* v___x_4433_; lean_object* v___x_4435_; 
v___x_4432_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_4433_ = l_Lake_Job_bindM___redArg(v___x_4425_, v_a_4427_, v___f_4424_, v___x_4422_, v___x_4423_, v_a_4414_, v_a_4415_, v_a_4416_, v_a_4417_, v_a_4418_, v___x_4432_);
if (v_isShared_4431_ == 0)
{
lean_ctor_set(v___x_4430_, 0, v___x_4433_);
v___x_4435_ = v___x_4430_;
goto v_reusejp_4434_;
}
else
{
lean_object* v_reuseFailAlloc_4436_; 
v_reuseFailAlloc_4436_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4436_, 0, v___x_4433_);
lean_ctor_set(v_reuseFailAlloc_4436_, 1, v_a_4428_);
v___x_4435_ = v_reuseFailAlloc_4436_;
goto v_reusejp_4434_;
}
v_reusejp_4434_:
{
return v___x_4435_;
}
}
}
else
{
lean_object* v_a_4438_; lean_object* v_a_4439_; lean_object* v___x_4441_; uint8_t v_isShared_4442_; uint8_t v_isSharedCheck_4446_; 
lean_dec_ref(v___f_4424_);
lean_dec_ref(v_a_4414_);
v_a_4438_ = lean_ctor_get(v___x_4426_, 0);
v_a_4439_ = lean_ctor_get(v___x_4426_, 1);
v_isSharedCheck_4446_ = !lean_is_exclusive(v___x_4426_);
if (v_isSharedCheck_4446_ == 0)
{
v___x_4441_ = v___x_4426_;
v_isShared_4442_ = v_isSharedCheck_4446_;
goto v_resetjp_4440_;
}
else
{
lean_inc(v_a_4439_);
lean_inc(v_a_4438_);
lean_dec(v___x_4426_);
v___x_4441_ = lean_box(0);
v_isShared_4442_ = v_isSharedCheck_4446_;
goto v_resetjp_4440_;
}
v_resetjp_4440_:
{
lean_object* v___x_4444_; 
if (v_isShared_4442_ == 0)
{
v___x_4444_ = v___x_4441_;
goto v_reusejp_4443_;
}
else
{
lean_object* v_reuseFailAlloc_4445_; 
v_reuseFailAlloc_4445_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4445_, 0, v_a_4438_);
lean_ctor_set(v_reuseFailAlloc_4445_, 1, v_a_4439_);
v___x_4444_ = v_reuseFailAlloc_4445_;
goto v_reusejp_4443_;
}
v_reusejp_4443_:
{
return v___x_4444_;
}
}
}
}
else
{
uint8_t v___x_4447_; uint8_t v___x_4448_; lean_object* v___x_4449_; lean_object* v___x_4450_; lean_object* v___x_4451_; 
lean_dec_ref(v_self_4412_);
v___x_4447_ = 0;
v___x_4448_ = 0;
v___x_4449_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_4450_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v___x_4450_, 0, v_a_4419_);
lean_ctor_set(v___x_4450_, 1, v___x_4449_);
lean_ctor_set(v___x_4450_, 2, v___x_4422_);
lean_ctor_set_uint8(v___x_4450_, sizeof(void*)*3, v___x_4447_);
lean_ctor_set_uint8(v___x_4450_, sizeof(void*)*3 + 1, v___x_4448_);
lean_ctor_set_uint8(v___x_4450_, sizeof(void*)*3 + 2, v___x_4448_);
lean_inc_ref(v_a_4418_);
lean_inc_ref(v_a_4417_);
lean_inc(v_a_4416_);
lean_inc(v_a_4415_);
v___x_4451_ = lean_apply_7(v_build_4413_, v_a_4414_, v_a_4415_, v_a_4416_, v_a_4417_, v_a_4418_, v___x_4450_, lean_box(0));
if (lean_obj_tag(v___x_4451_) == 0)
{
lean_object* v_a_4452_; lean_object* v_a_4453_; lean_object* v___x_4455_; uint8_t v_isShared_4456_; uint8_t v_isSharedCheck_4461_; 
v_a_4452_ = lean_ctor_get(v___x_4451_, 1);
v_a_4453_ = lean_ctor_get(v___x_4451_, 0);
v_isSharedCheck_4461_ = !lean_is_exclusive(v___x_4451_);
if (v_isSharedCheck_4461_ == 0)
{
v___x_4455_ = v___x_4451_;
v_isShared_4456_ = v_isSharedCheck_4461_;
goto v_resetjp_4454_;
}
else
{
lean_inc(v_a_4452_);
lean_inc(v_a_4453_);
lean_dec(v___x_4451_);
v___x_4455_ = lean_box(0);
v_isShared_4456_ = v_isSharedCheck_4461_;
goto v_resetjp_4454_;
}
v_resetjp_4454_:
{
lean_object* v_log_4457_; lean_object* v___x_4459_; 
v_log_4457_ = lean_ctor_get(v_a_4452_, 0);
lean_inc_ref(v_log_4457_);
lean_dec(v_a_4452_);
if (v_isShared_4456_ == 0)
{
lean_ctor_set(v___x_4455_, 1, v_log_4457_);
v___x_4459_ = v___x_4455_;
goto v_reusejp_4458_;
}
else
{
lean_object* v_reuseFailAlloc_4460_; 
v_reuseFailAlloc_4460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4460_, 0, v_a_4453_);
lean_ctor_set(v_reuseFailAlloc_4460_, 1, v_log_4457_);
v___x_4459_ = v_reuseFailAlloc_4460_;
goto v_reusejp_4458_;
}
v_reusejp_4458_:
{
return v___x_4459_;
}
}
}
else
{
lean_object* v_a_4462_; lean_object* v_a_4463_; lean_object* v___x_4465_; uint8_t v_isShared_4466_; uint8_t v_isSharedCheck_4471_; 
v_a_4462_ = lean_ctor_get(v___x_4451_, 1);
v_a_4463_ = lean_ctor_get(v___x_4451_, 0);
v_isSharedCheck_4471_ = !lean_is_exclusive(v___x_4451_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4465_ = v___x_4451_;
v_isShared_4466_ = v_isSharedCheck_4471_;
goto v_resetjp_4464_;
}
else
{
lean_inc(v_a_4462_);
lean_inc(v_a_4463_);
lean_dec(v___x_4451_);
v___x_4465_ = lean_box(0);
v_isShared_4466_ = v_isSharedCheck_4471_;
goto v_resetjp_4464_;
}
v_resetjp_4464_:
{
lean_object* v_log_4467_; lean_object* v___x_4469_; 
v_log_4467_ = lean_ctor_get(v_a_4462_, 0);
lean_inc_ref(v_log_4467_);
lean_dec(v_a_4462_);
if (v_isShared_4466_ == 0)
{
lean_ctor_set(v___x_4465_, 1, v_log_4467_);
v___x_4469_ = v___x_4465_;
goto v_reusejp_4468_;
}
else
{
lean_object* v_reuseFailAlloc_4470_; 
v_reuseFailAlloc_4470_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4470_, 0, v_a_4463_);
lean_ctor_set(v_reuseFailAlloc_4470_, 1, v_log_4467_);
v___x_4469_ = v_reuseFailAlloc_4470_;
goto v_reusejp_4468_;
}
v_reusejp_4468_:
{
return v___x_4469_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___redArg___boxed(lean_object* v_self_4472_, lean_object* v_build_4473_, lean_object* v_a_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_){
_start:
{
lean_object* v_res_4481_; 
v_res_4481_ = l_Lake_Package_afterBuildCacheAsync___redArg(v_self_4472_, v_build_4473_, v_a_4474_, v_a_4475_, v_a_4476_, v_a_4477_, v_a_4478_, v_a_4479_);
lean_dec_ref(v_a_4478_);
lean_dec_ref(v_a_4477_);
lean_dec(v_a_4476_);
lean_dec(v_a_4475_);
return v_res_4481_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync(lean_object* v_00_u03b1_4482_, lean_object* v_self_4483_, lean_object* v_build_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_){
_start:
{
lean_object* v___x_4492_; 
v___x_4492_ = l_Lake_Package_afterBuildCacheAsync___redArg(v_self_4483_, v_build_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_);
return v___x_4492_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheAsync___boxed(lean_object* v_00_u03b1_4493_, lean_object* v_self_4494_, lean_object* v_build_4495_, lean_object* v_a_4496_, lean_object* v_a_4497_, lean_object* v_a_4498_, lean_object* v_a_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_){
_start:
{
lean_object* v_res_4503_; 
v_res_4503_ = l_Lake_Package_afterBuildCacheAsync(v_00_u03b1_4493_, v_self_4494_, v_build_4495_, v_a_4496_, v_a_4497_, v_a_4498_, v_a_4499_, v_a_4500_, v_a_4501_);
lean_dec_ref(v_a_4500_);
lean_dec_ref(v_a_4499_);
lean_dec(v_a_4498_);
lean_dec(v_a_4497_);
return v_res_4503_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___lam__0(lean_object* v_build_4504_, uint8_t v_x_4505_, lean_object* v___y_4506_, lean_object* v___y_4507_, lean_object* v___y_4508_, lean_object* v___y_4509_, lean_object* v___y_4510_, lean_object* v___y_4511_){
_start:
{
lean_object* v_log_4513_; uint8_t v_action_4514_; uint8_t v_wantsRebuild_4515_; uint8_t v_canceled_4516_; lean_object* v_buildTime_4517_; lean_object* v___x_4519_; uint8_t v_isShared_4520_; uint8_t v_isSharedCheck_4526_; 
v_log_4513_ = lean_ctor_get(v___y_4511_, 0);
v_action_4514_ = lean_ctor_get_uint8(v___y_4511_, sizeof(void*)*3);
v_wantsRebuild_4515_ = lean_ctor_get_uint8(v___y_4511_, sizeof(void*)*3 + 1);
v_canceled_4516_ = lean_ctor_get_uint8(v___y_4511_, sizeof(void*)*3 + 2);
v_buildTime_4517_ = lean_ctor_get(v___y_4511_, 2);
v_isSharedCheck_4526_ = !lean_is_exclusive(v___y_4511_);
if (v_isSharedCheck_4526_ == 0)
{
lean_object* v_unused_4527_; 
v_unused_4527_ = lean_ctor_get(v___y_4511_, 1);
lean_dec(v_unused_4527_);
v___x_4519_ = v___y_4511_;
v_isShared_4520_ = v_isSharedCheck_4526_;
goto v_resetjp_4518_;
}
else
{
lean_inc(v_buildTime_4517_);
lean_inc(v_log_4513_);
lean_dec(v___y_4511_);
v___x_4519_ = lean_box(0);
v_isShared_4520_ = v_isSharedCheck_4526_;
goto v_resetjp_4518_;
}
v_resetjp_4518_:
{
lean_object* v___x_4521_; lean_object* v___x_4523_; 
v___x_4521_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
if (v_isShared_4520_ == 0)
{
lean_ctor_set(v___x_4519_, 1, v___x_4521_);
v___x_4523_ = v___x_4519_;
goto v_reusejp_4522_;
}
else
{
lean_object* v_reuseFailAlloc_4525_; 
v_reuseFailAlloc_4525_ = lean_alloc_ctor(0, 3, 3);
lean_ctor_set(v_reuseFailAlloc_4525_, 0, v_log_4513_);
lean_ctor_set(v_reuseFailAlloc_4525_, 1, v___x_4521_);
lean_ctor_set(v_reuseFailAlloc_4525_, 2, v_buildTime_4517_);
lean_ctor_set_uint8(v_reuseFailAlloc_4525_, sizeof(void*)*3, v_action_4514_);
lean_ctor_set_uint8(v_reuseFailAlloc_4525_, sizeof(void*)*3 + 1, v_wantsRebuild_4515_);
lean_ctor_set_uint8(v_reuseFailAlloc_4525_, sizeof(void*)*3 + 2, v_canceled_4516_);
v___x_4523_ = v_reuseFailAlloc_4525_;
goto v_reusejp_4522_;
}
v_reusejp_4522_:
{
lean_object* v___x_4524_; 
lean_inc_ref(v___y_4510_);
lean_inc_ref(v___y_4509_);
lean_inc(v___y_4508_);
lean_inc(v___y_4507_);
v___x_4524_ = lean_apply_7(v_build_4504_, v___y_4506_, v___y_4507_, v___y_4508_, v___y_4509_, v___y_4510_, v___x_4523_, lean_box(0));
return v___x_4524_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___lam__0___boxed(lean_object* v_build_4528_, lean_object* v_x_4529_, lean_object* v___y_4530_, lean_object* v___y_4531_, lean_object* v___y_4532_, lean_object* v___y_4533_, lean_object* v___y_4534_, lean_object* v___y_4535_, lean_object* v___y_4536_){
_start:
{
uint8_t v_x_1635__boxed_4537_; lean_object* v_res_4538_; 
v_x_1635__boxed_4537_ = lean_unbox(v_x_4529_);
v_res_4538_ = l_Lake_Package_afterBuildCacheSync___redArg___lam__0(v_build_4528_, v_x_1635__boxed_4537_, v___y_4530_, v___y_4531_, v___y_4532_, v___y_4533_, v___y_4534_, v___y_4535_);
lean_dec_ref(v___y_4534_);
lean_dec_ref(v___y_4533_);
lean_dec(v___y_4532_);
lean_dec(v___y_4531_);
return v_res_4538_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg(lean_object* v_self_4539_, lean_object* v_build_4540_, lean_object* v_a_4541_, lean_object* v_a_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_){
_start:
{
lean_object* v_wsIdx_4548_; lean_object* v___x_4549_; uint8_t v___x_4550_; lean_object* v___x_4551_; 
v_wsIdx_4548_ = lean_ctor_get(v_self_4539_, 0);
v___x_4549_ = lean_unsigned_to_nat(0u);
v___x_4550_ = lean_nat_dec_eq(v_wsIdx_4548_, v___x_4549_);
v___x_4551_ = lean_box(0);
if (v___x_4550_ == 0)
{
lean_object* v___f_4552_; lean_object* v___x_4553_; 
v___f_4552_ = lean_alloc_closure((void*)(l_Lake_Package_afterBuildCacheSync___redArg___lam__0___boxed), 9, 1);
lean_closure_set(v___f_4552_, 0, v_build_4540_);
lean_inc_ref(v_a_4541_);
v___x_4553_ = l___private_Lake_Build_Package_0__Lake_Package_maybeFetchBuildCache(v_self_4539_, v_a_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_, v_a_4546_);
if (lean_obj_tag(v___x_4553_) == 0)
{
lean_object* v_a_4554_; lean_object* v_a_4555_; lean_object* v___x_4557_; uint8_t v_isShared_4558_; uint8_t v_isSharedCheck_4564_; 
v_a_4554_ = lean_ctor_get(v___x_4553_, 0);
v_a_4555_ = lean_ctor_get(v___x_4553_, 1);
v_isSharedCheck_4564_ = !lean_is_exclusive(v___x_4553_);
if (v_isSharedCheck_4564_ == 0)
{
v___x_4557_ = v___x_4553_;
v_isShared_4558_ = v_isSharedCheck_4564_;
goto v_resetjp_4556_;
}
else
{
lean_inc(v_a_4555_);
lean_inc(v_a_4554_);
lean_dec(v___x_4553_);
v___x_4557_ = lean_box(0);
v_isShared_4558_ = v_isSharedCheck_4564_;
goto v_resetjp_4556_;
}
v_resetjp_4556_:
{
lean_object* v___x_4559_; lean_object* v___x_4560_; lean_object* v___x_4562_; 
v___x_4559_ = lean_obj_once(&l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3, &l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3_once, _init_l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__3);
v___x_4560_ = l_Lake_Job_mapM___redArg(v___x_4551_, v_a_4554_, v___f_4552_, v___x_4549_, v___x_4550_, v_a_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_, v___x_4559_);
if (v_isShared_4558_ == 0)
{
lean_ctor_set(v___x_4557_, 0, v___x_4560_);
v___x_4562_ = v___x_4557_;
goto v_reusejp_4561_;
}
else
{
lean_object* v_reuseFailAlloc_4563_; 
v_reuseFailAlloc_4563_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4563_, 0, v___x_4560_);
lean_ctor_set(v_reuseFailAlloc_4563_, 1, v_a_4555_);
v___x_4562_ = v_reuseFailAlloc_4563_;
goto v_reusejp_4561_;
}
v_reusejp_4561_:
{
return v___x_4562_;
}
}
}
else
{
lean_object* v_a_4565_; lean_object* v_a_4566_; lean_object* v___x_4568_; uint8_t v_isShared_4569_; uint8_t v_isSharedCheck_4573_; 
lean_dec_ref(v___f_4552_);
lean_dec_ref(v_a_4541_);
v_a_4565_ = lean_ctor_get(v___x_4553_, 0);
v_a_4566_ = lean_ctor_get(v___x_4553_, 1);
v_isSharedCheck_4573_ = !lean_is_exclusive(v___x_4553_);
if (v_isSharedCheck_4573_ == 0)
{
v___x_4568_ = v___x_4553_;
v_isShared_4569_ = v_isSharedCheck_4573_;
goto v_resetjp_4567_;
}
else
{
lean_inc(v_a_4566_);
lean_inc(v_a_4565_);
lean_dec(v___x_4553_);
v___x_4568_ = lean_box(0);
v_isShared_4569_ = v_isSharedCheck_4573_;
goto v_resetjp_4567_;
}
v_resetjp_4567_:
{
lean_object* v___x_4571_; 
if (v_isShared_4569_ == 0)
{
v___x_4571_ = v___x_4568_;
goto v_reusejp_4570_;
}
else
{
lean_object* v_reuseFailAlloc_4572_; 
v_reuseFailAlloc_4572_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4572_, 0, v_a_4565_);
lean_ctor_set(v_reuseFailAlloc_4572_, 1, v_a_4566_);
v___x_4571_ = v_reuseFailAlloc_4572_;
goto v_reusejp_4570_;
}
v_reusejp_4570_:
{
return v___x_4571_;
}
}
}
}
else
{
lean_object* v___x_4574_; lean_object* v___x_4575_; lean_object* v___x_4576_; 
lean_dec_ref(v_self_4539_);
v___x_4574_ = ((lean_object*)(l___private_Lake_Build_Package_0__Lake_Package_recFetchDeps___redArg___closed__1));
v___x_4575_ = l_Lake_Job_async___redArg(v___x_4551_, v_build_4540_, v___x_4549_, v___x_4574_, v_a_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_);
v___x_4576_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4576_, 0, v___x_4575_);
lean_ctor_set(v___x_4576_, 1, v_a_4546_);
return v___x_4576_;
}
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___redArg___boxed(lean_object* v_self_4577_, lean_object* v_build_4578_, lean_object* v_a_4579_, lean_object* v_a_4580_, lean_object* v_a_4581_, lean_object* v_a_4582_, lean_object* v_a_4583_, lean_object* v_a_4584_, lean_object* v_a_4585_){
_start:
{
lean_object* v_res_4586_; 
v_res_4586_ = l_Lake_Package_afterBuildCacheSync___redArg(v_self_4577_, v_build_4578_, v_a_4579_, v_a_4580_, v_a_4581_, v_a_4582_, v_a_4583_, v_a_4584_);
lean_dec_ref(v_a_4583_);
lean_dec_ref(v_a_4582_);
lean_dec(v_a_4581_);
lean_dec(v_a_4580_);
return v_res_4586_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync(lean_object* v_00_u03b1_4587_, lean_object* v_self_4588_, lean_object* v_build_4589_, lean_object* v_a_4590_, lean_object* v_a_4591_, lean_object* v_a_4592_, lean_object* v_a_4593_, lean_object* v_a_4594_, lean_object* v_a_4595_){
_start:
{
lean_object* v___x_4597_; 
v___x_4597_ = l_Lake_Package_afterBuildCacheSync___redArg(v_self_4588_, v_build_4589_, v_a_4590_, v_a_4591_, v_a_4592_, v_a_4593_, v_a_4594_, v_a_4595_);
return v___x_4597_;
}
}
LEAN_EXPORT lean_object* l_Lake_Package_afterBuildCacheSync___boxed(lean_object* v_00_u03b1_4598_, lean_object* v_self_4599_, lean_object* v_build_4600_, lean_object* v_a_4601_, lean_object* v_a_4602_, lean_object* v_a_4603_, lean_object* v_a_4604_, lean_object* v_a_4605_, lean_object* v_a_4606_, lean_object* v_a_4607_){
_start:
{
lean_object* v_res_4608_; 
v_res_4608_ = l_Lake_Package_afterBuildCacheSync(v_00_u03b1_4598_, v_self_4599_, v_build_4600_, v_a_4601_, v_a_4602_, v_a_4603_, v_a_4604_, v_a_4605_, v_a_4606_);
lean_dec_ref(v_a_4605_);
lean_dec_ref(v_a_4604_);
lean_dec(v_a_4603_);
lean_dec(v_a_4602_);
return v_res_4608_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(lean_object* v_k_4609_, lean_object* v_v_4610_, lean_object* v_t_4611_){
_start:
{
if (lean_obj_tag(v_t_4611_) == 0)
{
lean_object* v_size_4612_; lean_object* v_k_4613_; lean_object* v_v_4614_; lean_object* v_l_4615_; lean_object* v_r_4616_; lean_object* v___x_4618_; uint8_t v_isShared_4619_; uint8_t v_isSharedCheck_4896_; 
v_size_4612_ = lean_ctor_get(v_t_4611_, 0);
v_k_4613_ = lean_ctor_get(v_t_4611_, 1);
v_v_4614_ = lean_ctor_get(v_t_4611_, 2);
v_l_4615_ = lean_ctor_get(v_t_4611_, 3);
v_r_4616_ = lean_ctor_get(v_t_4611_, 4);
v_isSharedCheck_4896_ = !lean_is_exclusive(v_t_4611_);
if (v_isSharedCheck_4896_ == 0)
{
v___x_4618_ = v_t_4611_;
v_isShared_4619_ = v_isSharedCheck_4896_;
goto v_resetjp_4617_;
}
else
{
lean_inc(v_r_4616_);
lean_inc(v_l_4615_);
lean_inc(v_v_4614_);
lean_inc(v_k_4613_);
lean_inc(v_size_4612_);
lean_dec(v_t_4611_);
v___x_4618_ = lean_box(0);
v_isShared_4619_ = v_isSharedCheck_4896_;
goto v_resetjp_4617_;
}
v_resetjp_4617_:
{
uint8_t v___x_4620_; 
v___x_4620_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4609_, v_k_4613_);
switch(v___x_4620_)
{
case 0:
{
lean_object* v_impl_4621_; lean_object* v___x_4622_; 
lean_dec(v_size_4612_);
v_impl_4621_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v_k_4609_, v_v_4610_, v_l_4615_);
v___x_4622_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_r_4616_) == 0)
{
lean_object* v_size_4623_; lean_object* v_size_4624_; lean_object* v_k_4625_; lean_object* v_v_4626_; lean_object* v_l_4627_; lean_object* v_r_4628_; lean_object* v___x_4629_; lean_object* v___x_4630_; uint8_t v___x_4631_; 
v_size_4623_ = lean_ctor_get(v_r_4616_, 0);
v_size_4624_ = lean_ctor_get(v_impl_4621_, 0);
v_k_4625_ = lean_ctor_get(v_impl_4621_, 1);
v_v_4626_ = lean_ctor_get(v_impl_4621_, 2);
v_l_4627_ = lean_ctor_get(v_impl_4621_, 3);
v_r_4628_ = lean_ctor_get(v_impl_4621_, 4);
lean_inc(v_r_4628_);
v___x_4629_ = lean_unsigned_to_nat(3u);
v___x_4630_ = lean_nat_mul(v___x_4629_, v_size_4623_);
v___x_4631_ = lean_nat_dec_lt(v___x_4630_, v_size_4624_);
lean_dec(v___x_4630_);
if (v___x_4631_ == 0)
{
lean_object* v___x_4632_; lean_object* v___x_4633_; lean_object* v___x_4635_; 
lean_dec(v_r_4628_);
v___x_4632_ = lean_nat_add(v___x_4622_, v_size_4624_);
v___x_4633_ = lean_nat_add(v___x_4632_, v_size_4623_);
lean_dec(v___x_4632_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 3, v_impl_4621_);
lean_ctor_set(v___x_4618_, 0, v___x_4633_);
v___x_4635_ = v___x_4618_;
goto v_reusejp_4634_;
}
else
{
lean_object* v_reuseFailAlloc_4636_; 
v_reuseFailAlloc_4636_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4636_, 0, v___x_4633_);
lean_ctor_set(v_reuseFailAlloc_4636_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4636_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4636_, 3, v_impl_4621_);
lean_ctor_set(v_reuseFailAlloc_4636_, 4, v_r_4616_);
v___x_4635_ = v_reuseFailAlloc_4636_;
goto v_reusejp_4634_;
}
v_reusejp_4634_:
{
return v___x_4635_;
}
}
else
{
lean_object* v___x_4638_; uint8_t v_isShared_4639_; uint8_t v_isSharedCheck_4702_; 
lean_inc(v_l_4627_);
lean_inc(v_v_4626_);
lean_inc(v_k_4625_);
lean_inc(v_size_4624_);
v_isSharedCheck_4702_ = !lean_is_exclusive(v_impl_4621_);
if (v_isSharedCheck_4702_ == 0)
{
lean_object* v_unused_4703_; lean_object* v_unused_4704_; lean_object* v_unused_4705_; lean_object* v_unused_4706_; lean_object* v_unused_4707_; 
v_unused_4703_ = lean_ctor_get(v_impl_4621_, 4);
lean_dec(v_unused_4703_);
v_unused_4704_ = lean_ctor_get(v_impl_4621_, 3);
lean_dec(v_unused_4704_);
v_unused_4705_ = lean_ctor_get(v_impl_4621_, 2);
lean_dec(v_unused_4705_);
v_unused_4706_ = lean_ctor_get(v_impl_4621_, 1);
lean_dec(v_unused_4706_);
v_unused_4707_ = lean_ctor_get(v_impl_4621_, 0);
lean_dec(v_unused_4707_);
v___x_4638_ = v_impl_4621_;
v_isShared_4639_ = v_isSharedCheck_4702_;
goto v_resetjp_4637_;
}
else
{
lean_dec(v_impl_4621_);
v___x_4638_ = lean_box(0);
v_isShared_4639_ = v_isSharedCheck_4702_;
goto v_resetjp_4637_;
}
v_resetjp_4637_:
{
lean_object* v_size_4640_; lean_object* v_size_4641_; lean_object* v_k_4642_; lean_object* v_v_4643_; lean_object* v_l_4644_; lean_object* v_r_4645_; lean_object* v___x_4646_; lean_object* v___x_4647_; uint8_t v___x_4648_; 
v_size_4640_ = lean_ctor_get(v_l_4627_, 0);
v_size_4641_ = lean_ctor_get(v_r_4628_, 0);
v_k_4642_ = lean_ctor_get(v_r_4628_, 1);
v_v_4643_ = lean_ctor_get(v_r_4628_, 2);
v_l_4644_ = lean_ctor_get(v_r_4628_, 3);
v_r_4645_ = lean_ctor_get(v_r_4628_, 4);
v___x_4646_ = lean_unsigned_to_nat(2u);
v___x_4647_ = lean_nat_mul(v___x_4646_, v_size_4640_);
v___x_4648_ = lean_nat_dec_lt(v_size_4641_, v___x_4647_);
lean_dec(v___x_4647_);
if (v___x_4648_ == 0)
{
lean_object* v___x_4650_; uint8_t v_isShared_4651_; uint8_t v_isSharedCheck_4677_; 
lean_inc(v_r_4645_);
lean_inc(v_l_4644_);
lean_inc(v_v_4643_);
lean_inc(v_k_4642_);
v_isSharedCheck_4677_ = !lean_is_exclusive(v_r_4628_);
if (v_isSharedCheck_4677_ == 0)
{
lean_object* v_unused_4678_; lean_object* v_unused_4679_; lean_object* v_unused_4680_; lean_object* v_unused_4681_; lean_object* v_unused_4682_; 
v_unused_4678_ = lean_ctor_get(v_r_4628_, 4);
lean_dec(v_unused_4678_);
v_unused_4679_ = lean_ctor_get(v_r_4628_, 3);
lean_dec(v_unused_4679_);
v_unused_4680_ = lean_ctor_get(v_r_4628_, 2);
lean_dec(v_unused_4680_);
v_unused_4681_ = lean_ctor_get(v_r_4628_, 1);
lean_dec(v_unused_4681_);
v_unused_4682_ = lean_ctor_get(v_r_4628_, 0);
lean_dec(v_unused_4682_);
v___x_4650_ = v_r_4628_;
v_isShared_4651_ = v_isSharedCheck_4677_;
goto v_resetjp_4649_;
}
else
{
lean_dec(v_r_4628_);
v___x_4650_ = lean_box(0);
v_isShared_4651_ = v_isSharedCheck_4677_;
goto v_resetjp_4649_;
}
v_resetjp_4649_:
{
lean_object* v___x_4652_; lean_object* v___x_4653_; lean_object* v___y_4655_; lean_object* v___y_4656_; lean_object* v___y_4657_; lean_object* v___x_4665_; lean_object* v___y_4667_; 
v___x_4652_ = lean_nat_add(v___x_4622_, v_size_4624_);
lean_dec(v_size_4624_);
v___x_4653_ = lean_nat_add(v___x_4652_, v_size_4623_);
lean_dec(v___x_4652_);
v___x_4665_ = lean_nat_add(v___x_4622_, v_size_4640_);
if (lean_obj_tag(v_l_4644_) == 0)
{
lean_object* v_size_4675_; 
v_size_4675_ = lean_ctor_get(v_l_4644_, 0);
lean_inc(v_size_4675_);
v___y_4667_ = v_size_4675_;
goto v___jp_4666_;
}
else
{
lean_object* v___x_4676_; 
v___x_4676_ = lean_unsigned_to_nat(0u);
v___y_4667_ = v___x_4676_;
goto v___jp_4666_;
}
v___jp_4654_:
{
lean_object* v___x_4658_; lean_object* v___x_4660_; 
v___x_4658_ = lean_nat_add(v___y_4655_, v___y_4657_);
lean_dec(v___y_4657_);
lean_dec(v___y_4655_);
if (v_isShared_4651_ == 0)
{
lean_ctor_set(v___x_4650_, 4, v_r_4616_);
lean_ctor_set(v___x_4650_, 3, v_r_4645_);
lean_ctor_set(v___x_4650_, 2, v_v_4614_);
lean_ctor_set(v___x_4650_, 1, v_k_4613_);
lean_ctor_set(v___x_4650_, 0, v___x_4658_);
v___x_4660_ = v___x_4650_;
goto v_reusejp_4659_;
}
else
{
lean_object* v_reuseFailAlloc_4664_; 
v_reuseFailAlloc_4664_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4664_, 0, v___x_4658_);
lean_ctor_set(v_reuseFailAlloc_4664_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4664_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4664_, 3, v_r_4645_);
lean_ctor_set(v_reuseFailAlloc_4664_, 4, v_r_4616_);
v___x_4660_ = v_reuseFailAlloc_4664_;
goto v_reusejp_4659_;
}
v_reusejp_4659_:
{
lean_object* v___x_4662_; 
if (v_isShared_4639_ == 0)
{
lean_ctor_set(v___x_4638_, 4, v___x_4660_);
lean_ctor_set(v___x_4638_, 3, v___y_4656_);
lean_ctor_set(v___x_4638_, 2, v_v_4643_);
lean_ctor_set(v___x_4638_, 1, v_k_4642_);
lean_ctor_set(v___x_4638_, 0, v___x_4653_);
v___x_4662_ = v___x_4638_;
goto v_reusejp_4661_;
}
else
{
lean_object* v_reuseFailAlloc_4663_; 
v_reuseFailAlloc_4663_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4663_, 0, v___x_4653_);
lean_ctor_set(v_reuseFailAlloc_4663_, 1, v_k_4642_);
lean_ctor_set(v_reuseFailAlloc_4663_, 2, v_v_4643_);
lean_ctor_set(v_reuseFailAlloc_4663_, 3, v___y_4656_);
lean_ctor_set(v_reuseFailAlloc_4663_, 4, v___x_4660_);
v___x_4662_ = v_reuseFailAlloc_4663_;
goto v_reusejp_4661_;
}
v_reusejp_4661_:
{
return v___x_4662_;
}
}
}
v___jp_4666_:
{
lean_object* v___x_4668_; lean_object* v___x_4670_; 
v___x_4668_ = lean_nat_add(v___x_4665_, v___y_4667_);
lean_dec(v___y_4667_);
lean_dec(v___x_4665_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_l_4644_);
lean_ctor_set(v___x_4618_, 3, v_l_4627_);
lean_ctor_set(v___x_4618_, 2, v_v_4626_);
lean_ctor_set(v___x_4618_, 1, v_k_4625_);
lean_ctor_set(v___x_4618_, 0, v___x_4668_);
v___x_4670_ = v___x_4618_;
goto v_reusejp_4669_;
}
else
{
lean_object* v_reuseFailAlloc_4674_; 
v_reuseFailAlloc_4674_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4674_, 0, v___x_4668_);
lean_ctor_set(v_reuseFailAlloc_4674_, 1, v_k_4625_);
lean_ctor_set(v_reuseFailAlloc_4674_, 2, v_v_4626_);
lean_ctor_set(v_reuseFailAlloc_4674_, 3, v_l_4627_);
lean_ctor_set(v_reuseFailAlloc_4674_, 4, v_l_4644_);
v___x_4670_ = v_reuseFailAlloc_4674_;
goto v_reusejp_4669_;
}
v_reusejp_4669_:
{
lean_object* v___x_4671_; 
v___x_4671_ = lean_nat_add(v___x_4622_, v_size_4623_);
if (lean_obj_tag(v_r_4645_) == 0)
{
lean_object* v_size_4672_; 
v_size_4672_ = lean_ctor_get(v_r_4645_, 0);
lean_inc(v_size_4672_);
v___y_4655_ = v___x_4671_;
v___y_4656_ = v___x_4670_;
v___y_4657_ = v_size_4672_;
goto v___jp_4654_;
}
else
{
lean_object* v___x_4673_; 
v___x_4673_ = lean_unsigned_to_nat(0u);
v___y_4655_ = v___x_4671_;
v___y_4656_ = v___x_4670_;
v___y_4657_ = v___x_4673_;
goto v___jp_4654_;
}
}
}
}
}
else
{
lean_object* v___x_4683_; lean_object* v___x_4684_; lean_object* v___x_4685_; lean_object* v___x_4686_; lean_object* v___x_4688_; 
lean_del_object(v___x_4618_);
v___x_4683_ = lean_nat_add(v___x_4622_, v_size_4624_);
lean_dec(v_size_4624_);
v___x_4684_ = lean_nat_add(v___x_4683_, v_size_4623_);
lean_dec(v___x_4683_);
v___x_4685_ = lean_nat_add(v___x_4622_, v_size_4623_);
v___x_4686_ = lean_nat_add(v___x_4685_, v_size_4641_);
lean_dec(v___x_4685_);
lean_inc_ref(v_r_4616_);
if (v_isShared_4639_ == 0)
{
lean_ctor_set(v___x_4638_, 4, v_r_4616_);
lean_ctor_set(v___x_4638_, 3, v_r_4628_);
lean_ctor_set(v___x_4638_, 2, v_v_4614_);
lean_ctor_set(v___x_4638_, 1, v_k_4613_);
lean_ctor_set(v___x_4638_, 0, v___x_4686_);
v___x_4688_ = v___x_4638_;
goto v_reusejp_4687_;
}
else
{
lean_object* v_reuseFailAlloc_4701_; 
v_reuseFailAlloc_4701_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4701_, 0, v___x_4686_);
lean_ctor_set(v_reuseFailAlloc_4701_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4701_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4701_, 3, v_r_4628_);
lean_ctor_set(v_reuseFailAlloc_4701_, 4, v_r_4616_);
v___x_4688_ = v_reuseFailAlloc_4701_;
goto v_reusejp_4687_;
}
v_reusejp_4687_:
{
lean_object* v___x_4690_; uint8_t v_isShared_4691_; uint8_t v_isSharedCheck_4695_; 
v_isSharedCheck_4695_ = !lean_is_exclusive(v_r_4616_);
if (v_isSharedCheck_4695_ == 0)
{
lean_object* v_unused_4696_; lean_object* v_unused_4697_; lean_object* v_unused_4698_; lean_object* v_unused_4699_; lean_object* v_unused_4700_; 
v_unused_4696_ = lean_ctor_get(v_r_4616_, 4);
lean_dec(v_unused_4696_);
v_unused_4697_ = lean_ctor_get(v_r_4616_, 3);
lean_dec(v_unused_4697_);
v_unused_4698_ = lean_ctor_get(v_r_4616_, 2);
lean_dec(v_unused_4698_);
v_unused_4699_ = lean_ctor_get(v_r_4616_, 1);
lean_dec(v_unused_4699_);
v_unused_4700_ = lean_ctor_get(v_r_4616_, 0);
lean_dec(v_unused_4700_);
v___x_4690_ = v_r_4616_;
v_isShared_4691_ = v_isSharedCheck_4695_;
goto v_resetjp_4689_;
}
else
{
lean_dec(v_r_4616_);
v___x_4690_ = lean_box(0);
v_isShared_4691_ = v_isSharedCheck_4695_;
goto v_resetjp_4689_;
}
v_resetjp_4689_:
{
lean_object* v___x_4693_; 
if (v_isShared_4691_ == 0)
{
lean_ctor_set(v___x_4690_, 4, v___x_4688_);
lean_ctor_set(v___x_4690_, 3, v_l_4627_);
lean_ctor_set(v___x_4690_, 2, v_v_4626_);
lean_ctor_set(v___x_4690_, 1, v_k_4625_);
lean_ctor_set(v___x_4690_, 0, v___x_4684_);
v___x_4693_ = v___x_4690_;
goto v_reusejp_4692_;
}
else
{
lean_object* v_reuseFailAlloc_4694_; 
v_reuseFailAlloc_4694_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4694_, 0, v___x_4684_);
lean_ctor_set(v_reuseFailAlloc_4694_, 1, v_k_4625_);
lean_ctor_set(v_reuseFailAlloc_4694_, 2, v_v_4626_);
lean_ctor_set(v_reuseFailAlloc_4694_, 3, v_l_4627_);
lean_ctor_set(v_reuseFailAlloc_4694_, 4, v___x_4688_);
v___x_4693_ = v_reuseFailAlloc_4694_;
goto v_reusejp_4692_;
}
v_reusejp_4692_:
{
return v___x_4693_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4708_; 
v_l_4708_ = lean_ctor_get(v_impl_4621_, 3);
if (lean_obj_tag(v_l_4708_) == 0)
{
lean_object* v_r_4709_; lean_object* v_k_4710_; lean_object* v_v_4711_; lean_object* v___x_4713_; uint8_t v_isShared_4714_; uint8_t v_isSharedCheck_4722_; 
lean_inc_ref(v_l_4708_);
v_r_4709_ = lean_ctor_get(v_impl_4621_, 4);
v_k_4710_ = lean_ctor_get(v_impl_4621_, 1);
v_v_4711_ = lean_ctor_get(v_impl_4621_, 2);
v_isSharedCheck_4722_ = !lean_is_exclusive(v_impl_4621_);
if (v_isSharedCheck_4722_ == 0)
{
lean_object* v_unused_4723_; lean_object* v_unused_4724_; 
v_unused_4723_ = lean_ctor_get(v_impl_4621_, 3);
lean_dec(v_unused_4723_);
v_unused_4724_ = lean_ctor_get(v_impl_4621_, 0);
lean_dec(v_unused_4724_);
v___x_4713_ = v_impl_4621_;
v_isShared_4714_ = v_isSharedCheck_4722_;
goto v_resetjp_4712_;
}
else
{
lean_inc(v_r_4709_);
lean_inc(v_v_4711_);
lean_inc(v_k_4710_);
lean_dec(v_impl_4621_);
v___x_4713_ = lean_box(0);
v_isShared_4714_ = v_isSharedCheck_4722_;
goto v_resetjp_4712_;
}
v_resetjp_4712_:
{
lean_object* v___x_4715_; lean_object* v___x_4717_; 
v___x_4715_ = lean_unsigned_to_nat(3u);
lean_inc(v_r_4709_);
if (v_isShared_4714_ == 0)
{
lean_ctor_set(v___x_4713_, 3, v_r_4709_);
lean_ctor_set(v___x_4713_, 2, v_v_4614_);
lean_ctor_set(v___x_4713_, 1, v_k_4613_);
lean_ctor_set(v___x_4713_, 0, v___x_4622_);
v___x_4717_ = v___x_4713_;
goto v_reusejp_4716_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4622_);
lean_ctor_set(v_reuseFailAlloc_4721_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4721_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4721_, 3, v_r_4709_);
lean_ctor_set(v_reuseFailAlloc_4721_, 4, v_r_4709_);
v___x_4717_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4716_;
}
v_reusejp_4716_:
{
lean_object* v___x_4719_; 
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v___x_4717_);
lean_ctor_set(v___x_4618_, 3, v_l_4708_);
lean_ctor_set(v___x_4618_, 2, v_v_4711_);
lean_ctor_set(v___x_4618_, 1, v_k_4710_);
lean_ctor_set(v___x_4618_, 0, v___x_4715_);
v___x_4719_ = v___x_4618_;
goto v_reusejp_4718_;
}
else
{
lean_object* v_reuseFailAlloc_4720_; 
v_reuseFailAlloc_4720_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4720_, 0, v___x_4715_);
lean_ctor_set(v_reuseFailAlloc_4720_, 1, v_k_4710_);
lean_ctor_set(v_reuseFailAlloc_4720_, 2, v_v_4711_);
lean_ctor_set(v_reuseFailAlloc_4720_, 3, v_l_4708_);
lean_ctor_set(v_reuseFailAlloc_4720_, 4, v___x_4717_);
v___x_4719_ = v_reuseFailAlloc_4720_;
goto v_reusejp_4718_;
}
v_reusejp_4718_:
{
return v___x_4719_;
}
}
}
}
else
{
lean_object* v_r_4725_; 
v_r_4725_ = lean_ctor_get(v_impl_4621_, 4);
lean_inc(v_r_4725_);
if (lean_obj_tag(v_r_4725_) == 0)
{
lean_object* v_k_4726_; lean_object* v_v_4727_; lean_object* v___x_4729_; uint8_t v_isShared_4730_; uint8_t v_isSharedCheck_4750_; 
lean_inc(v_l_4708_);
v_k_4726_ = lean_ctor_get(v_impl_4621_, 1);
v_v_4727_ = lean_ctor_get(v_impl_4621_, 2);
v_isSharedCheck_4750_ = !lean_is_exclusive(v_impl_4621_);
if (v_isSharedCheck_4750_ == 0)
{
lean_object* v_unused_4751_; lean_object* v_unused_4752_; lean_object* v_unused_4753_; 
v_unused_4751_ = lean_ctor_get(v_impl_4621_, 4);
lean_dec(v_unused_4751_);
v_unused_4752_ = lean_ctor_get(v_impl_4621_, 3);
lean_dec(v_unused_4752_);
v_unused_4753_ = lean_ctor_get(v_impl_4621_, 0);
lean_dec(v_unused_4753_);
v___x_4729_ = v_impl_4621_;
v_isShared_4730_ = v_isSharedCheck_4750_;
goto v_resetjp_4728_;
}
else
{
lean_inc(v_v_4727_);
lean_inc(v_k_4726_);
lean_dec(v_impl_4621_);
v___x_4729_ = lean_box(0);
v_isShared_4730_ = v_isSharedCheck_4750_;
goto v_resetjp_4728_;
}
v_resetjp_4728_:
{
lean_object* v_k_4731_; lean_object* v_v_4732_; lean_object* v___x_4734_; uint8_t v_isShared_4735_; uint8_t v_isSharedCheck_4746_; 
v_k_4731_ = lean_ctor_get(v_r_4725_, 1);
v_v_4732_ = lean_ctor_get(v_r_4725_, 2);
v_isSharedCheck_4746_ = !lean_is_exclusive(v_r_4725_);
if (v_isSharedCheck_4746_ == 0)
{
lean_object* v_unused_4747_; lean_object* v_unused_4748_; lean_object* v_unused_4749_; 
v_unused_4747_ = lean_ctor_get(v_r_4725_, 4);
lean_dec(v_unused_4747_);
v_unused_4748_ = lean_ctor_get(v_r_4725_, 3);
lean_dec(v_unused_4748_);
v_unused_4749_ = lean_ctor_get(v_r_4725_, 0);
lean_dec(v_unused_4749_);
v___x_4734_ = v_r_4725_;
v_isShared_4735_ = v_isSharedCheck_4746_;
goto v_resetjp_4733_;
}
else
{
lean_inc(v_v_4732_);
lean_inc(v_k_4731_);
lean_dec(v_r_4725_);
v___x_4734_ = lean_box(0);
v_isShared_4735_ = v_isSharedCheck_4746_;
goto v_resetjp_4733_;
}
v_resetjp_4733_:
{
lean_object* v___x_4736_; lean_object* v___x_4738_; 
v___x_4736_ = lean_unsigned_to_nat(3u);
if (v_isShared_4735_ == 0)
{
lean_ctor_set(v___x_4734_, 4, v_l_4708_);
lean_ctor_set(v___x_4734_, 3, v_l_4708_);
lean_ctor_set(v___x_4734_, 2, v_v_4727_);
lean_ctor_set(v___x_4734_, 1, v_k_4726_);
lean_ctor_set(v___x_4734_, 0, v___x_4622_);
v___x_4738_ = v___x_4734_;
goto v_reusejp_4737_;
}
else
{
lean_object* v_reuseFailAlloc_4745_; 
v_reuseFailAlloc_4745_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4745_, 0, v___x_4622_);
lean_ctor_set(v_reuseFailAlloc_4745_, 1, v_k_4726_);
lean_ctor_set(v_reuseFailAlloc_4745_, 2, v_v_4727_);
lean_ctor_set(v_reuseFailAlloc_4745_, 3, v_l_4708_);
lean_ctor_set(v_reuseFailAlloc_4745_, 4, v_l_4708_);
v___x_4738_ = v_reuseFailAlloc_4745_;
goto v_reusejp_4737_;
}
v_reusejp_4737_:
{
lean_object* v___x_4740_; 
if (v_isShared_4730_ == 0)
{
lean_ctor_set(v___x_4729_, 4, v_l_4708_);
lean_ctor_set(v___x_4729_, 2, v_v_4614_);
lean_ctor_set(v___x_4729_, 1, v_k_4613_);
lean_ctor_set(v___x_4729_, 0, v___x_4622_);
v___x_4740_ = v___x_4729_;
goto v_reusejp_4739_;
}
else
{
lean_object* v_reuseFailAlloc_4744_; 
v_reuseFailAlloc_4744_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4744_, 0, v___x_4622_);
lean_ctor_set(v_reuseFailAlloc_4744_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4744_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4744_, 3, v_l_4708_);
lean_ctor_set(v_reuseFailAlloc_4744_, 4, v_l_4708_);
v___x_4740_ = v_reuseFailAlloc_4744_;
goto v_reusejp_4739_;
}
v_reusejp_4739_:
{
lean_object* v___x_4742_; 
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v___x_4740_);
lean_ctor_set(v___x_4618_, 3, v___x_4738_);
lean_ctor_set(v___x_4618_, 2, v_v_4732_);
lean_ctor_set(v___x_4618_, 1, v_k_4731_);
lean_ctor_set(v___x_4618_, 0, v___x_4736_);
v___x_4742_ = v___x_4618_;
goto v_reusejp_4741_;
}
else
{
lean_object* v_reuseFailAlloc_4743_; 
v_reuseFailAlloc_4743_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4743_, 0, v___x_4736_);
lean_ctor_set(v_reuseFailAlloc_4743_, 1, v_k_4731_);
lean_ctor_set(v_reuseFailAlloc_4743_, 2, v_v_4732_);
lean_ctor_set(v_reuseFailAlloc_4743_, 3, v___x_4738_);
lean_ctor_set(v_reuseFailAlloc_4743_, 4, v___x_4740_);
v___x_4742_ = v_reuseFailAlloc_4743_;
goto v_reusejp_4741_;
}
v_reusejp_4741_:
{
return v___x_4742_;
}
}
}
}
}
}
else
{
lean_object* v___x_4754_; lean_object* v___x_4756_; 
v___x_4754_ = lean_unsigned_to_nat(2u);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_r_4725_);
lean_ctor_set(v___x_4618_, 3, v_impl_4621_);
lean_ctor_set(v___x_4618_, 0, v___x_4754_);
v___x_4756_ = v___x_4618_;
goto v_reusejp_4755_;
}
else
{
lean_object* v_reuseFailAlloc_4757_; 
v_reuseFailAlloc_4757_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4757_, 0, v___x_4754_);
lean_ctor_set(v_reuseFailAlloc_4757_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4757_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4757_, 3, v_impl_4621_);
lean_ctor_set(v_reuseFailAlloc_4757_, 4, v_r_4725_);
v___x_4756_ = v_reuseFailAlloc_4757_;
goto v_reusejp_4755_;
}
v_reusejp_4755_:
{
return v___x_4756_;
}
}
}
}
}
case 1:
{
lean_object* v___x_4759_; 
lean_dec(v_v_4614_);
lean_dec(v_k_4613_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 2, v_v_4610_);
lean_ctor_set(v___x_4618_, 1, v_k_4609_);
v___x_4759_ = v___x_4618_;
goto v_reusejp_4758_;
}
else
{
lean_object* v_reuseFailAlloc_4760_; 
v_reuseFailAlloc_4760_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4760_, 0, v_size_4612_);
lean_ctor_set(v_reuseFailAlloc_4760_, 1, v_k_4609_);
lean_ctor_set(v_reuseFailAlloc_4760_, 2, v_v_4610_);
lean_ctor_set(v_reuseFailAlloc_4760_, 3, v_l_4615_);
lean_ctor_set(v_reuseFailAlloc_4760_, 4, v_r_4616_);
v___x_4759_ = v_reuseFailAlloc_4760_;
goto v_reusejp_4758_;
}
v_reusejp_4758_:
{
return v___x_4759_;
}
}
default: 
{
lean_object* v_impl_4761_; lean_object* v___x_4762_; 
lean_dec(v_size_4612_);
v_impl_4761_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v_k_4609_, v_v_4610_, v_r_4616_);
v___x_4762_ = lean_unsigned_to_nat(1u);
if (lean_obj_tag(v_l_4615_) == 0)
{
lean_object* v_size_4763_; lean_object* v_size_4764_; lean_object* v_k_4765_; lean_object* v_v_4766_; lean_object* v_l_4767_; lean_object* v_r_4768_; lean_object* v___x_4769_; lean_object* v___x_4770_; uint8_t v___x_4771_; 
v_size_4763_ = lean_ctor_get(v_l_4615_, 0);
v_size_4764_ = lean_ctor_get(v_impl_4761_, 0);
v_k_4765_ = lean_ctor_get(v_impl_4761_, 1);
v_v_4766_ = lean_ctor_get(v_impl_4761_, 2);
v_l_4767_ = lean_ctor_get(v_impl_4761_, 3);
lean_inc(v_l_4767_);
v_r_4768_ = lean_ctor_get(v_impl_4761_, 4);
v___x_4769_ = lean_unsigned_to_nat(3u);
v___x_4770_ = lean_nat_mul(v___x_4769_, v_size_4763_);
v___x_4771_ = lean_nat_dec_lt(v___x_4770_, v_size_4764_);
lean_dec(v___x_4770_);
if (v___x_4771_ == 0)
{
lean_object* v___x_4772_; lean_object* v___x_4773_; lean_object* v___x_4775_; 
lean_dec(v_l_4767_);
v___x_4772_ = lean_nat_add(v___x_4762_, v_size_4763_);
v___x_4773_ = lean_nat_add(v___x_4772_, v_size_4764_);
lean_dec(v___x_4772_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_impl_4761_);
lean_ctor_set(v___x_4618_, 0, v___x_4773_);
v___x_4775_ = v___x_4618_;
goto v_reusejp_4774_;
}
else
{
lean_object* v_reuseFailAlloc_4776_; 
v_reuseFailAlloc_4776_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4776_, 0, v___x_4773_);
lean_ctor_set(v_reuseFailAlloc_4776_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4776_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4776_, 3, v_l_4615_);
lean_ctor_set(v_reuseFailAlloc_4776_, 4, v_impl_4761_);
v___x_4775_ = v_reuseFailAlloc_4776_;
goto v_reusejp_4774_;
}
v_reusejp_4774_:
{
return v___x_4775_;
}
}
else
{
lean_object* v___x_4778_; uint8_t v_isShared_4779_; uint8_t v_isSharedCheck_4840_; 
lean_inc(v_r_4768_);
lean_inc(v_v_4766_);
lean_inc(v_k_4765_);
lean_inc(v_size_4764_);
v_isSharedCheck_4840_ = !lean_is_exclusive(v_impl_4761_);
if (v_isSharedCheck_4840_ == 0)
{
lean_object* v_unused_4841_; lean_object* v_unused_4842_; lean_object* v_unused_4843_; lean_object* v_unused_4844_; lean_object* v_unused_4845_; 
v_unused_4841_ = lean_ctor_get(v_impl_4761_, 4);
lean_dec(v_unused_4841_);
v_unused_4842_ = lean_ctor_get(v_impl_4761_, 3);
lean_dec(v_unused_4842_);
v_unused_4843_ = lean_ctor_get(v_impl_4761_, 2);
lean_dec(v_unused_4843_);
v_unused_4844_ = lean_ctor_get(v_impl_4761_, 1);
lean_dec(v_unused_4844_);
v_unused_4845_ = lean_ctor_get(v_impl_4761_, 0);
lean_dec(v_unused_4845_);
v___x_4778_ = v_impl_4761_;
v_isShared_4779_ = v_isSharedCheck_4840_;
goto v_resetjp_4777_;
}
else
{
lean_dec(v_impl_4761_);
v___x_4778_ = lean_box(0);
v_isShared_4779_ = v_isSharedCheck_4840_;
goto v_resetjp_4777_;
}
v_resetjp_4777_:
{
lean_object* v_size_4780_; lean_object* v_k_4781_; lean_object* v_v_4782_; lean_object* v_l_4783_; lean_object* v_r_4784_; lean_object* v_size_4785_; lean_object* v___x_4786_; lean_object* v___x_4787_; uint8_t v___x_4788_; 
v_size_4780_ = lean_ctor_get(v_l_4767_, 0);
v_k_4781_ = lean_ctor_get(v_l_4767_, 1);
v_v_4782_ = lean_ctor_get(v_l_4767_, 2);
v_l_4783_ = lean_ctor_get(v_l_4767_, 3);
v_r_4784_ = lean_ctor_get(v_l_4767_, 4);
v_size_4785_ = lean_ctor_get(v_r_4768_, 0);
v___x_4786_ = lean_unsigned_to_nat(2u);
v___x_4787_ = lean_nat_mul(v___x_4786_, v_size_4785_);
v___x_4788_ = lean_nat_dec_lt(v_size_4780_, v___x_4787_);
lean_dec(v___x_4787_);
if (v___x_4788_ == 0)
{
lean_object* v___x_4790_; uint8_t v_isShared_4791_; uint8_t v_isSharedCheck_4816_; 
lean_inc(v_r_4784_);
lean_inc(v_l_4783_);
lean_inc(v_v_4782_);
lean_inc(v_k_4781_);
v_isSharedCheck_4816_ = !lean_is_exclusive(v_l_4767_);
if (v_isSharedCheck_4816_ == 0)
{
lean_object* v_unused_4817_; lean_object* v_unused_4818_; lean_object* v_unused_4819_; lean_object* v_unused_4820_; lean_object* v_unused_4821_; 
v_unused_4817_ = lean_ctor_get(v_l_4767_, 4);
lean_dec(v_unused_4817_);
v_unused_4818_ = lean_ctor_get(v_l_4767_, 3);
lean_dec(v_unused_4818_);
v_unused_4819_ = lean_ctor_get(v_l_4767_, 2);
lean_dec(v_unused_4819_);
v_unused_4820_ = lean_ctor_get(v_l_4767_, 1);
lean_dec(v_unused_4820_);
v_unused_4821_ = lean_ctor_get(v_l_4767_, 0);
lean_dec(v_unused_4821_);
v___x_4790_ = v_l_4767_;
v_isShared_4791_ = v_isSharedCheck_4816_;
goto v_resetjp_4789_;
}
else
{
lean_dec(v_l_4767_);
v___x_4790_ = lean_box(0);
v_isShared_4791_ = v_isSharedCheck_4816_;
goto v_resetjp_4789_;
}
v_resetjp_4789_:
{
lean_object* v___x_4792_; lean_object* v___x_4793_; lean_object* v___y_4795_; lean_object* v___y_4796_; lean_object* v___y_4797_; lean_object* v___y_4806_; 
v___x_4792_ = lean_nat_add(v___x_4762_, v_size_4763_);
v___x_4793_ = lean_nat_add(v___x_4792_, v_size_4764_);
lean_dec(v_size_4764_);
if (lean_obj_tag(v_l_4783_) == 0)
{
lean_object* v_size_4814_; 
v_size_4814_ = lean_ctor_get(v_l_4783_, 0);
lean_inc(v_size_4814_);
v___y_4806_ = v_size_4814_;
goto v___jp_4805_;
}
else
{
lean_object* v___x_4815_; 
v___x_4815_ = lean_unsigned_to_nat(0u);
v___y_4806_ = v___x_4815_;
goto v___jp_4805_;
}
v___jp_4794_:
{
lean_object* v___x_4798_; lean_object* v___x_4800_; 
v___x_4798_ = lean_nat_add(v___y_4795_, v___y_4797_);
lean_dec(v___y_4797_);
lean_dec(v___y_4795_);
if (v_isShared_4791_ == 0)
{
lean_ctor_set(v___x_4790_, 4, v_r_4768_);
lean_ctor_set(v___x_4790_, 3, v_r_4784_);
lean_ctor_set(v___x_4790_, 2, v_v_4766_);
lean_ctor_set(v___x_4790_, 1, v_k_4765_);
lean_ctor_set(v___x_4790_, 0, v___x_4798_);
v___x_4800_ = v___x_4790_;
goto v_reusejp_4799_;
}
else
{
lean_object* v_reuseFailAlloc_4804_; 
v_reuseFailAlloc_4804_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4804_, 0, v___x_4798_);
lean_ctor_set(v_reuseFailAlloc_4804_, 1, v_k_4765_);
lean_ctor_set(v_reuseFailAlloc_4804_, 2, v_v_4766_);
lean_ctor_set(v_reuseFailAlloc_4804_, 3, v_r_4784_);
lean_ctor_set(v_reuseFailAlloc_4804_, 4, v_r_4768_);
v___x_4800_ = v_reuseFailAlloc_4804_;
goto v_reusejp_4799_;
}
v_reusejp_4799_:
{
lean_object* v___x_4802_; 
if (v_isShared_4779_ == 0)
{
lean_ctor_set(v___x_4778_, 4, v___x_4800_);
lean_ctor_set(v___x_4778_, 3, v___y_4796_);
lean_ctor_set(v___x_4778_, 2, v_v_4782_);
lean_ctor_set(v___x_4778_, 1, v_k_4781_);
lean_ctor_set(v___x_4778_, 0, v___x_4793_);
v___x_4802_ = v___x_4778_;
goto v_reusejp_4801_;
}
else
{
lean_object* v_reuseFailAlloc_4803_; 
v_reuseFailAlloc_4803_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4803_, 0, v___x_4793_);
lean_ctor_set(v_reuseFailAlloc_4803_, 1, v_k_4781_);
lean_ctor_set(v_reuseFailAlloc_4803_, 2, v_v_4782_);
lean_ctor_set(v_reuseFailAlloc_4803_, 3, v___y_4796_);
lean_ctor_set(v_reuseFailAlloc_4803_, 4, v___x_4800_);
v___x_4802_ = v_reuseFailAlloc_4803_;
goto v_reusejp_4801_;
}
v_reusejp_4801_:
{
return v___x_4802_;
}
}
}
v___jp_4805_:
{
lean_object* v___x_4807_; lean_object* v___x_4809_; 
v___x_4807_ = lean_nat_add(v___x_4792_, v___y_4806_);
lean_dec(v___y_4806_);
lean_dec(v___x_4792_);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_l_4783_);
lean_ctor_set(v___x_4618_, 0, v___x_4807_);
v___x_4809_ = v___x_4618_;
goto v_reusejp_4808_;
}
else
{
lean_object* v_reuseFailAlloc_4813_; 
v_reuseFailAlloc_4813_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4813_, 0, v___x_4807_);
lean_ctor_set(v_reuseFailAlloc_4813_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4813_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4813_, 3, v_l_4615_);
lean_ctor_set(v_reuseFailAlloc_4813_, 4, v_l_4783_);
v___x_4809_ = v_reuseFailAlloc_4813_;
goto v_reusejp_4808_;
}
v_reusejp_4808_:
{
lean_object* v___x_4810_; 
v___x_4810_ = lean_nat_add(v___x_4762_, v_size_4785_);
if (lean_obj_tag(v_r_4784_) == 0)
{
lean_object* v_size_4811_; 
v_size_4811_ = lean_ctor_get(v_r_4784_, 0);
lean_inc(v_size_4811_);
v___y_4795_ = v___x_4810_;
v___y_4796_ = v___x_4809_;
v___y_4797_ = v_size_4811_;
goto v___jp_4794_;
}
else
{
lean_object* v___x_4812_; 
v___x_4812_ = lean_unsigned_to_nat(0u);
v___y_4795_ = v___x_4810_;
v___y_4796_ = v___x_4809_;
v___y_4797_ = v___x_4812_;
goto v___jp_4794_;
}
}
}
}
}
else
{
lean_object* v___x_4822_; lean_object* v___x_4823_; lean_object* v___x_4824_; lean_object* v___x_4826_; 
lean_del_object(v___x_4618_);
v___x_4822_ = lean_nat_add(v___x_4762_, v_size_4763_);
v___x_4823_ = lean_nat_add(v___x_4822_, v_size_4764_);
lean_dec(v_size_4764_);
v___x_4824_ = lean_nat_add(v___x_4822_, v_size_4780_);
lean_dec(v___x_4822_);
lean_inc_ref(v_l_4615_);
if (v_isShared_4779_ == 0)
{
lean_ctor_set(v___x_4778_, 4, v_l_4767_);
lean_ctor_set(v___x_4778_, 3, v_l_4615_);
lean_ctor_set(v___x_4778_, 2, v_v_4614_);
lean_ctor_set(v___x_4778_, 1, v_k_4613_);
lean_ctor_set(v___x_4778_, 0, v___x_4824_);
v___x_4826_ = v___x_4778_;
goto v_reusejp_4825_;
}
else
{
lean_object* v_reuseFailAlloc_4839_; 
v_reuseFailAlloc_4839_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4839_, 0, v___x_4824_);
lean_ctor_set(v_reuseFailAlloc_4839_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4839_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4839_, 3, v_l_4615_);
lean_ctor_set(v_reuseFailAlloc_4839_, 4, v_l_4767_);
v___x_4826_ = v_reuseFailAlloc_4839_;
goto v_reusejp_4825_;
}
v_reusejp_4825_:
{
lean_object* v___x_4828_; uint8_t v_isShared_4829_; uint8_t v_isSharedCheck_4833_; 
v_isSharedCheck_4833_ = !lean_is_exclusive(v_l_4615_);
if (v_isSharedCheck_4833_ == 0)
{
lean_object* v_unused_4834_; lean_object* v_unused_4835_; lean_object* v_unused_4836_; lean_object* v_unused_4837_; lean_object* v_unused_4838_; 
v_unused_4834_ = lean_ctor_get(v_l_4615_, 4);
lean_dec(v_unused_4834_);
v_unused_4835_ = lean_ctor_get(v_l_4615_, 3);
lean_dec(v_unused_4835_);
v_unused_4836_ = lean_ctor_get(v_l_4615_, 2);
lean_dec(v_unused_4836_);
v_unused_4837_ = lean_ctor_get(v_l_4615_, 1);
lean_dec(v_unused_4837_);
v_unused_4838_ = lean_ctor_get(v_l_4615_, 0);
lean_dec(v_unused_4838_);
v___x_4828_ = v_l_4615_;
v_isShared_4829_ = v_isSharedCheck_4833_;
goto v_resetjp_4827_;
}
else
{
lean_dec(v_l_4615_);
v___x_4828_ = lean_box(0);
v_isShared_4829_ = v_isSharedCheck_4833_;
goto v_resetjp_4827_;
}
v_resetjp_4827_:
{
lean_object* v___x_4831_; 
if (v_isShared_4829_ == 0)
{
lean_ctor_set(v___x_4828_, 4, v_r_4768_);
lean_ctor_set(v___x_4828_, 3, v___x_4826_);
lean_ctor_set(v___x_4828_, 2, v_v_4766_);
lean_ctor_set(v___x_4828_, 1, v_k_4765_);
lean_ctor_set(v___x_4828_, 0, v___x_4823_);
v___x_4831_ = v___x_4828_;
goto v_reusejp_4830_;
}
else
{
lean_object* v_reuseFailAlloc_4832_; 
v_reuseFailAlloc_4832_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4832_, 0, v___x_4823_);
lean_ctor_set(v_reuseFailAlloc_4832_, 1, v_k_4765_);
lean_ctor_set(v_reuseFailAlloc_4832_, 2, v_v_4766_);
lean_ctor_set(v_reuseFailAlloc_4832_, 3, v___x_4826_);
lean_ctor_set(v_reuseFailAlloc_4832_, 4, v_r_4768_);
v___x_4831_ = v_reuseFailAlloc_4832_;
goto v_reusejp_4830_;
}
v_reusejp_4830_:
{
return v___x_4831_;
}
}
}
}
}
}
}
else
{
lean_object* v_l_4846_; 
v_l_4846_ = lean_ctor_get(v_impl_4761_, 3);
lean_inc(v_l_4846_);
if (lean_obj_tag(v_l_4846_) == 0)
{
lean_object* v_r_4847_; lean_object* v_k_4848_; lean_object* v_v_4849_; lean_object* v___x_4851_; uint8_t v_isShared_4852_; uint8_t v_isSharedCheck_4872_; 
v_r_4847_ = lean_ctor_get(v_impl_4761_, 4);
v_k_4848_ = lean_ctor_get(v_impl_4761_, 1);
v_v_4849_ = lean_ctor_get(v_impl_4761_, 2);
v_isSharedCheck_4872_ = !lean_is_exclusive(v_impl_4761_);
if (v_isSharedCheck_4872_ == 0)
{
lean_object* v_unused_4873_; lean_object* v_unused_4874_; 
v_unused_4873_ = lean_ctor_get(v_impl_4761_, 3);
lean_dec(v_unused_4873_);
v_unused_4874_ = lean_ctor_get(v_impl_4761_, 0);
lean_dec(v_unused_4874_);
v___x_4851_ = v_impl_4761_;
v_isShared_4852_ = v_isSharedCheck_4872_;
goto v_resetjp_4850_;
}
else
{
lean_inc(v_r_4847_);
lean_inc(v_v_4849_);
lean_inc(v_k_4848_);
lean_dec(v_impl_4761_);
v___x_4851_ = lean_box(0);
v_isShared_4852_ = v_isSharedCheck_4872_;
goto v_resetjp_4850_;
}
v_resetjp_4850_:
{
lean_object* v_k_4853_; lean_object* v_v_4854_; lean_object* v___x_4856_; uint8_t v_isShared_4857_; uint8_t v_isSharedCheck_4868_; 
v_k_4853_ = lean_ctor_get(v_l_4846_, 1);
v_v_4854_ = lean_ctor_get(v_l_4846_, 2);
v_isSharedCheck_4868_ = !lean_is_exclusive(v_l_4846_);
if (v_isSharedCheck_4868_ == 0)
{
lean_object* v_unused_4869_; lean_object* v_unused_4870_; lean_object* v_unused_4871_; 
v_unused_4869_ = lean_ctor_get(v_l_4846_, 4);
lean_dec(v_unused_4869_);
v_unused_4870_ = lean_ctor_get(v_l_4846_, 3);
lean_dec(v_unused_4870_);
v_unused_4871_ = lean_ctor_get(v_l_4846_, 0);
lean_dec(v_unused_4871_);
v___x_4856_ = v_l_4846_;
v_isShared_4857_ = v_isSharedCheck_4868_;
goto v_resetjp_4855_;
}
else
{
lean_inc(v_v_4854_);
lean_inc(v_k_4853_);
lean_dec(v_l_4846_);
v___x_4856_ = lean_box(0);
v_isShared_4857_ = v_isSharedCheck_4868_;
goto v_resetjp_4855_;
}
v_resetjp_4855_:
{
lean_object* v___x_4858_; lean_object* v___x_4860_; 
v___x_4858_ = lean_unsigned_to_nat(3u);
lean_inc_n(v_r_4847_, 2);
if (v_isShared_4857_ == 0)
{
lean_ctor_set(v___x_4856_, 4, v_r_4847_);
lean_ctor_set(v___x_4856_, 3, v_r_4847_);
lean_ctor_set(v___x_4856_, 2, v_v_4614_);
lean_ctor_set(v___x_4856_, 1, v_k_4613_);
lean_ctor_set(v___x_4856_, 0, v___x_4762_);
v___x_4860_ = v___x_4856_;
goto v_reusejp_4859_;
}
else
{
lean_object* v_reuseFailAlloc_4867_; 
v_reuseFailAlloc_4867_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4867_, 0, v___x_4762_);
lean_ctor_set(v_reuseFailAlloc_4867_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4867_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4867_, 3, v_r_4847_);
lean_ctor_set(v_reuseFailAlloc_4867_, 4, v_r_4847_);
v___x_4860_ = v_reuseFailAlloc_4867_;
goto v_reusejp_4859_;
}
v_reusejp_4859_:
{
lean_object* v___x_4862_; 
lean_inc(v_r_4847_);
if (v_isShared_4852_ == 0)
{
lean_ctor_set(v___x_4851_, 3, v_r_4847_);
lean_ctor_set(v___x_4851_, 0, v___x_4762_);
v___x_4862_ = v___x_4851_;
goto v_reusejp_4861_;
}
else
{
lean_object* v_reuseFailAlloc_4866_; 
v_reuseFailAlloc_4866_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4866_, 0, v___x_4762_);
lean_ctor_set(v_reuseFailAlloc_4866_, 1, v_k_4848_);
lean_ctor_set(v_reuseFailAlloc_4866_, 2, v_v_4849_);
lean_ctor_set(v_reuseFailAlloc_4866_, 3, v_r_4847_);
lean_ctor_set(v_reuseFailAlloc_4866_, 4, v_r_4847_);
v___x_4862_ = v_reuseFailAlloc_4866_;
goto v_reusejp_4861_;
}
v_reusejp_4861_:
{
lean_object* v___x_4864_; 
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v___x_4862_);
lean_ctor_set(v___x_4618_, 3, v___x_4860_);
lean_ctor_set(v___x_4618_, 2, v_v_4854_);
lean_ctor_set(v___x_4618_, 1, v_k_4853_);
lean_ctor_set(v___x_4618_, 0, v___x_4858_);
v___x_4864_ = v___x_4618_;
goto v_reusejp_4863_;
}
else
{
lean_object* v_reuseFailAlloc_4865_; 
v_reuseFailAlloc_4865_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4865_, 0, v___x_4858_);
lean_ctor_set(v_reuseFailAlloc_4865_, 1, v_k_4853_);
lean_ctor_set(v_reuseFailAlloc_4865_, 2, v_v_4854_);
lean_ctor_set(v_reuseFailAlloc_4865_, 3, v___x_4860_);
lean_ctor_set(v_reuseFailAlloc_4865_, 4, v___x_4862_);
v___x_4864_ = v_reuseFailAlloc_4865_;
goto v_reusejp_4863_;
}
v_reusejp_4863_:
{
return v___x_4864_;
}
}
}
}
}
}
else
{
lean_object* v_r_4875_; 
v_r_4875_ = lean_ctor_get(v_impl_4761_, 4);
lean_inc(v_r_4875_);
if (lean_obj_tag(v_r_4875_) == 0)
{
lean_object* v_k_4876_; lean_object* v_v_4877_; lean_object* v___x_4879_; uint8_t v_isShared_4880_; uint8_t v_isSharedCheck_4888_; 
v_k_4876_ = lean_ctor_get(v_impl_4761_, 1);
v_v_4877_ = lean_ctor_get(v_impl_4761_, 2);
v_isSharedCheck_4888_ = !lean_is_exclusive(v_impl_4761_);
if (v_isSharedCheck_4888_ == 0)
{
lean_object* v_unused_4889_; lean_object* v_unused_4890_; lean_object* v_unused_4891_; 
v_unused_4889_ = lean_ctor_get(v_impl_4761_, 4);
lean_dec(v_unused_4889_);
v_unused_4890_ = lean_ctor_get(v_impl_4761_, 3);
lean_dec(v_unused_4890_);
v_unused_4891_ = lean_ctor_get(v_impl_4761_, 0);
lean_dec(v_unused_4891_);
v___x_4879_ = v_impl_4761_;
v_isShared_4880_ = v_isSharedCheck_4888_;
goto v_resetjp_4878_;
}
else
{
lean_inc(v_v_4877_);
lean_inc(v_k_4876_);
lean_dec(v_impl_4761_);
v___x_4879_ = lean_box(0);
v_isShared_4880_ = v_isSharedCheck_4888_;
goto v_resetjp_4878_;
}
v_resetjp_4878_:
{
lean_object* v___x_4881_; lean_object* v___x_4883_; 
v___x_4881_ = lean_unsigned_to_nat(3u);
if (v_isShared_4880_ == 0)
{
lean_ctor_set(v___x_4879_, 4, v_l_4846_);
lean_ctor_set(v___x_4879_, 2, v_v_4614_);
lean_ctor_set(v___x_4879_, 1, v_k_4613_);
lean_ctor_set(v___x_4879_, 0, v___x_4762_);
v___x_4883_ = v___x_4879_;
goto v_reusejp_4882_;
}
else
{
lean_object* v_reuseFailAlloc_4887_; 
v_reuseFailAlloc_4887_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4887_, 0, v___x_4762_);
lean_ctor_set(v_reuseFailAlloc_4887_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4887_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4887_, 3, v_l_4846_);
lean_ctor_set(v_reuseFailAlloc_4887_, 4, v_l_4846_);
v___x_4883_ = v_reuseFailAlloc_4887_;
goto v_reusejp_4882_;
}
v_reusejp_4882_:
{
lean_object* v___x_4885_; 
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_r_4875_);
lean_ctor_set(v___x_4618_, 3, v___x_4883_);
lean_ctor_set(v___x_4618_, 2, v_v_4877_);
lean_ctor_set(v___x_4618_, 1, v_k_4876_);
lean_ctor_set(v___x_4618_, 0, v___x_4881_);
v___x_4885_ = v___x_4618_;
goto v_reusejp_4884_;
}
else
{
lean_object* v_reuseFailAlloc_4886_; 
v_reuseFailAlloc_4886_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4886_, 0, v___x_4881_);
lean_ctor_set(v_reuseFailAlloc_4886_, 1, v_k_4876_);
lean_ctor_set(v_reuseFailAlloc_4886_, 2, v_v_4877_);
lean_ctor_set(v_reuseFailAlloc_4886_, 3, v___x_4883_);
lean_ctor_set(v_reuseFailAlloc_4886_, 4, v_r_4875_);
v___x_4885_ = v_reuseFailAlloc_4886_;
goto v_reusejp_4884_;
}
v_reusejp_4884_:
{
return v___x_4885_;
}
}
}
}
else
{
lean_object* v___x_4892_; lean_object* v___x_4894_; 
v___x_4892_ = lean_unsigned_to_nat(2u);
if (v_isShared_4619_ == 0)
{
lean_ctor_set(v___x_4618_, 4, v_impl_4761_);
lean_ctor_set(v___x_4618_, 3, v_r_4875_);
lean_ctor_set(v___x_4618_, 0, v___x_4892_);
v___x_4894_ = v___x_4618_;
goto v_reusejp_4893_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v___x_4892_);
lean_ctor_set(v_reuseFailAlloc_4895_, 1, v_k_4613_);
lean_ctor_set(v_reuseFailAlloc_4895_, 2, v_v_4614_);
lean_ctor_set(v_reuseFailAlloc_4895_, 3, v_r_4875_);
lean_ctor_set(v_reuseFailAlloc_4895_, 4, v_impl_4761_);
v___x_4894_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4893_;
}
v_reusejp_4893_:
{
return v___x_4894_;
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
lean_object* v___x_4897_; lean_object* v___x_4898_; 
v___x_4897_ = lean_unsigned_to_nat(1u);
v___x_4898_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v___x_4898_, 0, v___x_4897_);
lean_ctor_set(v___x_4898_, 1, v_k_4609_);
lean_ctor_set(v___x_4898_, 2, v_v_4610_);
lean_ctor_set(v___x_4898_, 3, v_t_4611_);
lean_ctor_set(v___x_4898_, 4, v_t_4611_);
return v___x_4898_;
}
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__0(void){
_start:
{
lean_object* v___x_4899_; lean_object* v___x_4900_; lean_object* v___x_4901_; lean_object* v___x_4902_; 
v___x_4899_ = lean_box(1);
v___x_4900_ = l_Lake_Package_depsFacetConfig;
v___x_4901_ = l_Lake_Package_depsFacet;
v___x_4902_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4901_, v___x_4900_, v___x_4899_);
return v___x_4902_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__1(void){
_start:
{
lean_object* v___x_4903_; lean_object* v___x_4904_; lean_object* v___x_4905_; lean_object* v___x_4906_; 
v___x_4903_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__0, &l_Lake_Package_initFacetConfigs___closed__0_once, _init_l_Lake_Package_initFacetConfigs___closed__0);
v___x_4904_ = l_Lake_Package_transDepsFacetConfig;
v___x_4905_ = l_Lake_Package_transDepsFacet;
v___x_4906_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4905_, v___x_4904_, v___x_4903_);
return v___x_4906_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__2(void){
_start:
{
lean_object* v___x_4907_; lean_object* v___x_4908_; lean_object* v___x_4909_; lean_object* v___x_4910_; 
v___x_4907_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__1, &l_Lake_Package_initFacetConfigs___closed__1_once, _init_l_Lake_Package_initFacetConfigs___closed__1);
v___x_4908_ = l_Lake_Package_defaultModulesFacetConfig;
v___x_4909_ = l_Lake_Package_defaultModulesFacet;
v___x_4910_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4909_, v___x_4908_, v___x_4907_);
return v___x_4910_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__3(void){
_start:
{
lean_object* v___x_4911_; lean_object* v___x_4912_; lean_object* v___x_4913_; lean_object* v___x_4914_; 
v___x_4911_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__2, &l_Lake_Package_initFacetConfigs___closed__2_once, _init_l_Lake_Package_initFacetConfigs___closed__2);
v___x_4912_ = l_Lake_Package_extraDepFacetConfig;
v___x_4913_ = l_Lake_Package_extraDepFacet;
v___x_4914_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4913_, v___x_4912_, v___x_4911_);
return v___x_4914_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__4(void){
_start:
{
lean_object* v___x_4915_; lean_object* v___x_4916_; lean_object* v___x_4917_; lean_object* v___x_4918_; 
v___x_4915_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__3, &l_Lake_Package_initFacetConfigs___closed__3_once, _init_l_Lake_Package_initFacetConfigs___closed__3);
v___x_4916_ = l_Lake_Package_optBuildCacheFacetConfig;
v___x_4917_ = l_Lake_Package_optBuildCacheFacet;
v___x_4918_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4917_, v___x_4916_, v___x_4915_);
return v___x_4918_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__5(void){
_start:
{
lean_object* v___x_4919_; lean_object* v___x_4920_; lean_object* v___x_4921_; lean_object* v___x_4922_; 
v___x_4919_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__4, &l_Lake_Package_initFacetConfigs___closed__4_once, _init_l_Lake_Package_initFacetConfigs___closed__4);
v___x_4920_ = l_Lake_Package_buildCacheFacetConfig;
v___x_4921_ = l_Lake_Package_buildCacheFacet;
v___x_4922_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4921_, v___x_4920_, v___x_4919_);
return v___x_4922_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__6(void){
_start:
{
lean_object* v___x_4923_; lean_object* v___x_4924_; lean_object* v___x_4925_; lean_object* v___x_4926_; 
v___x_4923_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__5, &l_Lake_Package_initFacetConfigs___closed__5_once, _init_l_Lake_Package_initFacetConfigs___closed__5);
v___x_4924_ = l_Lake_Package_optArtifactCacheFacetConfig;
v___x_4925_ = l_Lake_Package_optArtifactCacheFacet;
v___x_4926_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4925_, v___x_4924_, v___x_4923_);
return v___x_4926_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__7(void){
_start:
{
lean_object* v___x_4927_; lean_object* v___x_4928_; lean_object* v___x_4929_; lean_object* v___x_4930_; 
v___x_4927_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__6, &l_Lake_Package_initFacetConfigs___closed__6_once, _init_l_Lake_Package_initFacetConfigs___closed__6);
v___x_4928_ = l_Lake_Package_artifactCacheFacetConfig;
v___x_4929_ = l_Lake_Package_artifactCacheFacet;
v___x_4930_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4929_, v___x_4928_, v___x_4927_);
return v___x_4930_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__8(void){
_start:
{
lean_object* v___x_4931_; lean_object* v___x_4932_; lean_object* v___x_4933_; lean_object* v___x_4934_; 
v___x_4931_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__7, &l_Lake_Package_initFacetConfigs___closed__7_once, _init_l_Lake_Package_initFacetConfigs___closed__7);
v___x_4932_ = l_Lake_Package_optBarrelFacetConfig;
v___x_4933_ = l_Lake_Package_optReservoirBarrelFacet;
v___x_4934_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4933_, v___x_4932_, v___x_4931_);
return v___x_4934_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__9(void){
_start:
{
lean_object* v___x_4935_; lean_object* v___x_4936_; lean_object* v___x_4937_; lean_object* v___x_4938_; 
v___x_4935_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__8, &l_Lake_Package_initFacetConfigs___closed__8_once, _init_l_Lake_Package_initFacetConfigs___closed__8);
v___x_4936_ = l_Lake_Package_barrelFacetConfig;
v___x_4937_ = l_Lake_Package_reservoirBarrelFacet;
v___x_4938_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4937_, v___x_4936_, v___x_4935_);
return v___x_4938_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__10(void){
_start:
{
lean_object* v___x_4939_; lean_object* v___x_4940_; lean_object* v___x_4941_; lean_object* v___x_4942_; 
v___x_4939_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__9, &l_Lake_Package_initFacetConfigs___closed__9_once, _init_l_Lake_Package_initFacetConfigs___closed__9);
v___x_4940_ = l_Lake_Package_optGitHubReleaseFacetConfig;
v___x_4941_ = l_Lake_Package_optGitHubReleaseFacet;
v___x_4942_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4941_, v___x_4940_, v___x_4939_);
return v___x_4942_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs___closed__11(void){
_start:
{
lean_object* v___x_4943_; lean_object* v___x_4944_; lean_object* v___x_4945_; lean_object* v___x_4946_; 
v___x_4943_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__10, &l_Lake_Package_initFacetConfigs___closed__10_once, _init_l_Lake_Package_initFacetConfigs___closed__10);
v___x_4944_ = l_Lake_Package_gitHubReleaseFacetConfig;
v___x_4945_ = l_Lake_Package_gitHubReleaseFacet;
v___x_4946_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v___x_4945_, v___x_4944_, v___x_4943_);
return v___x_4946_;
}
}
static lean_object* _init_l_Lake_Package_initFacetConfigs(void){
_start:
{
lean_object* v___x_4947_; 
v___x_4947_ = lean_obj_once(&l_Lake_Package_initFacetConfigs___closed__11, &l_Lake_Package_initFacetConfigs___closed__11_once, _init_l_Lake_Package_initFacetConfigs___closed__11);
return v___x_4947_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0(lean_object* v_00_u03b2_4948_, lean_object* v_k_4949_, lean_object* v_v_4950_, lean_object* v_t_4951_, lean_object* v_hl_4952_){
_start:
{
lean_object* v___x_4953_; 
v___x_4953_ = l_Std_DTreeMap_Internal_Impl_insert___at___00Lake_Package_initFacetConfigs_spec__0___redArg(v_k_4949_, v_v_4950_, v_t_4951_);
return v___x_4953_;
}
}
static lean_object* _init_l_Lake_initPackageFacetConfigs(void){
_start:
{
lean_object* v___x_4954_; 
v___x_4954_ = l_Lake_Package_initFacetConfigs;
return v___x_4954_;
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
